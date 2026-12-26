//! Unit tests for ACME M2 DAG tactics (`dag/codec_tactics.rs`).

use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{AbsFlag, AbsFlagPub, Constraint, FlagId, SymNode};

use uws_ct_dag::dag::{ProofCtx, SymDag};

#[test]
fn test_pow2_and_w32_to_w64_eq_0x1ff8_and_0xf8() {
    // 1) `x <= 6144 <= 0x1fff` ==> `And(W32, x, 0x1ff8) == And(W64, x, !7)`
    let mut dag = SymDag::new(1);
    let x = dag.var(0);
    let c6144 = dag.const_u64(6144);
    let m1ff8 = dag.const_u64(0x1ff8);
    let and_w32 = dag.alu_val(Width::W32, AluOp::And, x, m1ff8);
    let mut ctx = ProofCtx::new(vec![Constraint::Ule { a: x, b: c6144 }]);
    ctx.import_premises_and_saturate(&mut dag);
    let m64 = dag.const_u64(!7u64);
    let target = dag.alu_val(Width::W64, AluOp::And, x, m64);
    let res = ctx.prove_and_w32_to_w64_eq(&mut dag, and_w32, 2);
    assert_eq!(res.map(|(n, _)| n), Some(target));

    // 2) `x <= 160 <= 0xff` ==> `And(W32, x, 0xf8) == And(W64, x, !7)`
    let mut dag2 = SymDag::new(1);
    let x2 = dag2.var(0);
    let c160 = dag2.const_u64(160);
    let mf8 = dag2.const_u64(0xf8);
    let and_f8 = dag2.alu_val(Width::W32, AluOp::And, x2, mf8);
    let m64_2 = dag2.const_u64(!7u64);
    let target2 = dag2.alu_val(Width::W64, AluOp::And, x2, m64_2);
    let mut ctx2 = ProofCtx::new(vec![Constraint::Ule { a: x2, b: c160 }]);
    ctx2.import_premises_and_saturate(&mut dag2);
    let res2 = ctx2.prove_and_w32_to_w64_eq(&mut dag2, and_f8, 2);
    assert_eq!(res2.map(|(n, _)| n), Some(target2));
}

#[test]
fn test_const_le_addr_base_index_disp_csr_sig_len() {
    // Models `build_p256_csr_der`: `1 <= r_len <= 35`, `1 <= s_len <= 35`,
    // `sig_len = AddrVal(Some(s_len), Some(r_len), 1, 2, MAX)`.
    // Test each query on a FRESH ProofCtx (no prior `prove_ule` caching!).
    let mk = || {
        let mut dag = SymDag::new(2);
        let r_len = dag.var(0);
        let s_len = dag.var(1);
        let c0 = dag.const_u64(0);
        let c1 = dag.const_u64(1);
        let c4 = dag.const_u64(4);
        let c35 = dag.const_u64(35);
        let sig_len = dag.intern(SymNode::AddrVal {
            base: Some(s_len),
            index: Some(r_len),
            scale: 1,
            disp: 2,
            mask: u64::MAX,
        });
        let add04 = dag.alu_val(Width::W64, AluOp::Add, c0, c4);
        let mut ctx = ProofCtx::new(vec![
            Constraint::Ule { a: c1, b: r_len },
            Constraint::Ule { a: r_len, b: c35 },
            Constraint::Ule { a: c1, b: s_len },
            Constraint::Ule { a: s_len, b: c35 },
            Constraint::Ne {
                a: sig_len,
                b: add04,
            },
        ]);
        ctx.import_premises_and_saturate(&mut dag);
        (dag, ctx, c0, c4, add04, sig_len)
    };
    let (mut dag1, mut ctx1, c0_1, _, _, sig1) = mk();
    assert!(
        ctx1.prove_ult(&mut dag1, c0_1, sig1).is_some(),
        "fresh ctx must prove 0 < r_len + s_len + 2"
    );
    let (mut dag2, mut ctx2, _, _, add04_2, sig2) = mk();
    assert!(
        ctx2.prove_ult(&mut dag2, add04_2, sig2).is_some(),
        "fresh ctx must prove 0+4 < r_len + s_len + 2 given sig_len != 0+4"
    );
    let (mut dag3, mut ctx3, _, c4_3, _, sig3) = mk();
    assert!(
        ctx3.prove_ule(&mut dag3, c4_3, sig3).is_some(),
        "fresh ctx must prove 4 <= r_len + s_len + 2"
    );
}

#[test]
fn test_shr_eq_zero_for_sub_small_const() {
    // Models `memset(dst, 0, 1)` qword count `(1 - h) >> 3 == 0` where `h <= 1`.
    let mut dag = SymDag::new(1);
    let h = dag.var(0);
    let c0 = dag.const_u64(0);
    let c1 = dag.const_u64(1);
    let c3 = dag.const_u64(3);
    let rem = dag.alu_val(Width::W64, AluOp::Sub, c1, h);
    let qwords = dag.shift_val(Width::W64, ShiftOp::Shr, rem, c3);
    let mut ctx = ProofCtx::new(vec![Constraint::Ule { a: h, b: c1 }]);
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.try_prove_shr_eq_zero(&mut dag, qwords, c0).is_some(),
        "must prove (1 - h) >> 3 == 0 when h <= 1"
    );
}

#[test]
fn test_setcc_or_je_unpack_and_csr_4x_backedge() {
    // 1) Models `base64url_encode` tail: `or %dl, %r10b; je` where
    //    `dl = setne(rem, 1)`, `r10b = seta(oi, 1026)`.
    let mut dag = SymDag::new(2);
    let oi = dag.var(0);
    let rem = dag.var(1);
    let c1 = dag.const_u64(1);
    let c1026 = dag.const_u64(1026);
    let mk_cc = |d: &mut SymDag, cc: u8, a: u16, b: u16| {
        let cf = d.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        });
        let pf = d.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Pf,
        });
        let zf = d.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        });
        let sf = d.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Sf,
        });
        let of = d.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Of,
        });
        d.intern(SymNode::CondCode {
            cc,
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
        })
    };
    let f_rem = mk_cc(&mut dag, 5, rem, c1);
    let s_rem = dag.intern(SymNode::SetccVal {
        cond: AbsFlagPub::Sym(f_rem),
    });
    let f_oi = mk_cc(&mut dag, 7, oi, c1026);
    let s_oi = dag.intern(SymNode::SetccVal {
        cond: AbsFlagPub::Sym(f_oi),
    });
    let or_zf = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Or,
        w: Width::W8,
        a: s_oi,
        b: s_rem,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    });
    let cc_je = dag.intern(SymNode::CondCode {
        cc: 4,
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Secret,
        zf: AbsFlag::Sym(or_zf),
        sf: AbsFlag::Secret,
        of: AbsFlag::Const(false),
    });
    let mut ctx = ProofCtx::new(vec![Constraint::FlagEq {
        flag_node: cc_je,
        val: true,
    }]);
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ule(&mut dag, oi, c1026).is_some(),
        "setcc/or/je must unpack to Ule(oi, 1026)"
    );

    // 2) Models `build_p256_csr_der` 4x-unrolled inductive backedge:
    //    1 <= r_len <= 35, 1 <= s_len <= 35, X = AddrVal(s_len, r_len, 1, 0),
    //    r12 = AddrVal(s_len, r_len, 1, 2), rcx = Inc(X), rax = Dec(X),
    //    rdx = 4*k < r12, rdx != rcx, rdx != X, rdx != rax, rdx+4 != r12
    //    ==> prove Ult(rdx + 4, r12).
    let mut dag2 = SymDag::new(3);
    let r_len = dag2.var(0);
    let s_len = dag2.var(1);
    let k = dag2.var(2);
    let c1 = dag2.const_u64(1);
    let c4 = dag2.const_u64(4);
    let c35 = dag2.const_u64(35);
    let x_node = dag2.intern(SymNode::AddrVal {
        base: Some(s_len),
        index: Some(r_len),
        scale: 1,
        disp: 0,
        mask: u64::MAX,
    });
    let r12 = dag2.intern(SymNode::AddrVal {
        base: Some(s_len),
        index: Some(r_len),
        scale: 1,
        disp: 2,
        mask: u64::MAX,
    });
    let rcx = dag2.intern(SymNode::UnaryVal {
        un_op: UnaryOp::Inc,
        w: Width::W64,
        a: x_node,
    });
    let rax = dag2.intern(SymNode::UnaryVal {
        un_op: UnaryOp::Dec,
        w: Width::W64,
        a: x_node,
    });
    let rdx = dag2.intern(SymNode::MulLo {
        signed: false,
        w: Width::W64,
        a: k,
        b: c4,
    });
    let rdx_next = dag2.alu_val(Width::W64, AluOp::Add, rdx, c4);
    let mut ctx2 = ProofCtx::new(vec![
        Constraint::Ule { a: c1, b: r_len },
        Constraint::Ule { a: r_len, b: c35 },
        Constraint::Ule { a: c1, b: s_len },
        Constraint::Ule { a: s_len, b: c35 },
        Constraint::Ult { a: rdx, b: r12 },
        Constraint::Ne { a: rcx, b: rdx },
        Constraint::Ne { a: x_node, b: rdx },
        Constraint::Ne { a: rax, b: rdx },
        Constraint::Ne {
            a: r12,
            b: rdx_next,
        },
    ]);
    ctx2.import_premises_and_saturate(&mut dag2);
    let step1 = ctx2.prove_ult(&mut dag2, rdx, rcx).is_some();
    let step2 = ctx2.prove_ult(&mut dag2, rdx, x_node).is_some();
    let step3 = ctx2.prove_ult(&mut dag2, rdx, rax).is_some();
    let step5 = ctx2.prove_ult(&mut dag2, rdx_next, r12).is_some();
    assert!(
        step1 && step2 && step3 && step5,
        "csr_4x backedge failed: rdx<X+1={step1}, rdx<X={step2}, rdx<X-1={step3}, rdx+4<r12={step5}"
    );
}

#[test]
fn test_add_addr_disp_reassoc_tail_loop() {
    // Models `build_metadata_guest_attr_put_request` 8x-tail loop:
    // 13 <= ns_len <= 17, 8*k + 8 == And(ns_len, !7), t < And(ns_len, 7)
    // ==> (8*k) + (t + 8) < ns_len.
    let mut dag = SymDag::new(3);
    let ns_len = dag.var(0);
    let k = dag.var(1);
    let t = dag.var(2);
    let c7 = dag.const_u64(7);
    let c8 = dag.const_u64(8);
    let c13 = dag.const_u64(13);
    let c17 = dag.const_u64(17);
    let mnot7 = dag.const_u64(!7u64);
    let k8 = dag.intern(SymNode::MulLo {
        signed: false,
        w: Width::W64,
        a: k,
        b: c8,
    });
    let k8_p8 = dag.alu_val(Width::W64, AluOp::Add, k8, c8);
    let hi = dag.alu_val(Width::W64, AluOp::And, ns_len, mnot7);
    let rem = dag.alu_val(Width::W64, AluOp::And, ns_len, c7);
    let t_p8 = dag.intern(SymNode::AddrVal {
        base: Some(t),
        index: None,
        scale: 1,
        disp: 8,
        mask: u64::MAX,
    });
    let idx = dag.alu_val(Width::W64, AluOp::Add, k8, t_p8);
    let mut ctx = ProofCtx::new(vec![
        Constraint::Ule { a: c13, b: ns_len },
        Constraint::Ule { a: ns_len, b: c17 },
        Constraint::Eq { a: k8_p8, b: hi },
        Constraint::Ult { a: t, b: rem },
    ]);
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ult(&mut dag, idx, ns_len).is_some(),
        "must prove (8*k) + (t + 8) < ns_len"
    );
}
