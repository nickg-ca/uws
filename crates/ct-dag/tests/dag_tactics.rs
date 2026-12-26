#![allow(clippy::unusual_byte_groupings)]

//! Unit tests for `dag::ProofCtx` proof-step tactics and normalization.

use uws_ct_dag::dag::{SymDag, abs_word_from_node, write_reg_local};
use uws_x86_ct::isa::model::Width;
use uws_x86_ct::symbolic::domain::*;

#[test]
fn test_ule_const_le_shl_divquot_base64_encode() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, SymNode, check_proof_steps};

    let mut dag = SymDag::new(2);
    let src_len = dag.var(0);
    let out_len = dag.var(1);
    let c0 = dag.const_u64(0);
    let c1 = dag.const_u64(1);
    let c2 = dag.const_u64(2);
    let c3 = dag.const_u64(3);
    let c8192 = dag.const_u64(8192);
    let src_p2 = dag.addr_offset(src_len, 2);
    let dqn = dag.intern(SymNode::DivQuot {
        signed: false,
        w: Width::W64,
        lo: src_p2,
        hi: c0,
        div: c3,
    });
    let n24 = dag.shift_val(Width::W64, ShiftOp::Shl, dqn, c2);

    let assumps = vec![
        Constraint::Ule { a: c3, b: src_len },
        Constraint::Ule {
            a: src_len,
            b: c8192,
        },
        Constraint::Ule { a: n24, b: out_len },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let step_idx = ctx.prove_ule(&mut dag, c1, out_len);
    assert!(
        step_idx.is_some(),
        "expected Ule(1, out_len) to prove for base64_encode bound"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ult_mullo_divquot_ceil_bound_base64_encode() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(2);
    let src_len = dag.var(0);
    let q3 = dag.var(1);
    let c0 = dag.const_u64(0);
    let c3 = dag.const_u64(3);
    let c8192 = dag.const_u64(8192);
    let dq_src = dag.div_quot(false, Width::W64, src_len, c0, c3);
    let mul_src = dag.mul_lo(Width::W64, false, dq_src, c3);
    let src_m1 = dag.addr_offset(src_len, u64::MAX);
    let dq_m1 = dag.div_quot(false, Width::W64, src_m1, c0, c3);
    let mul_m1 = dag.mul_lo(Width::W64, false, dq_m1, c3);
    let ceil3 = dag.alu_val(Width::W64, AluOp::Add, mul_m1, c3);

    let assumps = vec![
        Constraint::Ule { a: c3, b: src_len },
        Constraint::Ule {
            a: src_len,
            b: c8192,
        },
        Constraint::Ult { a: q3, b: mul_src },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let step_idx = ctx.prove_ne(&mut dag, ceil3, q3);
    assert!(
        step_idx.is_some(),
        "expected Ne(((src_len - 1) / 3) * 3 + 3, q3) to prove for base64_encode panic check"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_disjoint_const_subrange_of_const_region() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(2);
    let buf_ptr = dag.var(0);
    let buf_len = dag.var(1);
    let stack_base = dag.const_u64(0x7ff8_0000);
    let stack_len = dag.const_u64(0x0007_fff8);
    let sret_base = dag.const_u64(0x7fff_fb88);
    let sret_len = dag.const_u64(19);
    let max_len = dag.const_u64(1024);

    let assumps = vec![
        Constraint::Ule {
            a: buf_len,
            b: max_len,
        },
        Constraint::Disjoint {
            b1: stack_base,
            l1: stack_len,
            b2: buf_ptr,
            l2: buf_len,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let step_idx = ctx.prove_disjoint(&mut dag, sret_base, sret_len, buf_ptr, buf_len);
    assert!(
        step_idx.is_some(),
        "expected Disjoint(sret_base, sret_len, buf_ptr, buf_len) from constant StackFrame disjointness"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ule_sub_sub_const_disp_parse_headers() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(3);
    let buf_len = dag.var(0);
    let hdr_end = dag.var(1);
    let req_line_end = dag.var(2);
    let c2 = dag.const_u64(2);
    let c1024 = dag.const_u64(1024);

    let head_len = dag.addr_offset(hdr_end, 2);
    let req_p2 = dag.addr_offset(req_line_end, 2);
    let headers_len = dag.alu_val(Width::W64, AluOp::Sub, hdr_end, req_line_end);
    let rem_region_len = dag.alu_val(Width::W64, AluOp::Sub, buf_len, req_p2);

    let assumps = vec![
        Constraint::Ule {
            a: buf_len,
            b: c1024,
        },
        Constraint::Ule {
            a: head_len,
            b: buf_len,
        },
        Constraint::Ule {
            a: req_line_end,
            b: hdr_end,
        },
        Constraint::NoOverflowAdd { a: hdr_end, b: c2 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let step_idx = ctx.prove_ule(&mut dag, headers_len, rem_region_len);
    assert!(
        step_idx.is_some(),
        "expected Ule(hdr_end - req_line_end, buf_len - (req_line_end + 2)) to prove"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_eq_and_setcc_nonzero_derives_flag_eq() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlagPub, Constraint, FlagId, SymNode, check_proof_steps,
    };

    let mut dag = SymDag::new(3);
    let colon = dag.var(0);
    let line_len = dag.var(1);
    let al = dag.var(2);
    let c1 = dag.const_u64(1);
    let cf_n = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: colon,
        b: line_len,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Cf,
    });
    let setcc_n = dag.setcc_val(AbsFlagPub::Sym(cf_n));
    let and_n = dag.alu_val(Width::W8, AluOp::And, al, setcc_n);

    let assumps = vec![Constraint::Eq { a: and_n, b: c1 }];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let step_idx = ctx.prove_ult(&mut dag, colon, line_len);
    assert!(
        step_idx.is_some(),
        "expected Ult(colon, line_len) from Eq(And(al, SetccVal(Cf)), 1)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ule_sub_sub_eq_norm_subtrahend() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(3);
    let colon = dag.var(0);
    let line_len = dag.var(1);
    let reg_len = dag.var(2);
    let c1 = dag.const_u64(1);
    let add_c1 = dag.alu_val(Width::W64, AluOp::Add, colon, c1);
    let addr_c1 = dag.addr_offset(colon, 1);
    let sub_lhs = dag.alu_val(Width::W64, AluOp::Sub, line_len, addr_c1);
    let sub_rhs = dag.alu_val(Width::W64, AluOp::Sub, reg_len, add_c1);

    let assumps = vec![
        Constraint::Ule {
            a: add_c1,
            b: line_len,
        },
        Constraint::Ule {
            a: line_len,
            b: reg_len,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let step_idx = ctx.prove_ule(&mut dag, sub_lhs, sub_rhs);
    assert!(
        step_idx.is_some(),
        "expected Ule(line_len - AddrVal(colon, 1), reg_len - Add(colon, 1))"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ule_scaled_and_divrem_virtio_used_ring() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(3);
    let used_off = dag.var(0);
    let qsize = dag.var(1);
    let used_idx = dag.var(2);
    let c0 = dag.const_u64(0);
    let c1 = dag.const_u64(1);
    let c4096 = dag.const_u64(4096);
    let c81920 = dag.const_u64(81920);
    let c8 = dag.const_u64(8);
    let c131072 = dag.const_u64(131072);
    let mask32 = dag.const_u64(0xffff_ffff);

    let rem = dag.div_rem(false, Width::W32, used_idx, c0, qsize);
    let and_rem = dag.alu_val(Width::W64, AluOp::And, rem, mask32);
    let off = dag.addr_val(Some(used_off), Some(and_rem), 8, 4, u64::MAX);
    let end = dag.alu_val(Width::W64, AluOp::Add, off, c8);

    let assumps = vec![
        Constraint::Ule { a: c1, b: qsize },
        Constraint::Ule { a: qsize, b: c4096 },
        Constraint::Ule {
            a: used_off,
            b: c81920,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let step_idx = ctx.prove_ule(&mut dag, end, c131072);
    assert!(
        step_idx.is_some(),
        "expected Ule(used_off + (rem & 0xffffffff)*8 + 4 + 8, 131072)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ule_shr_add_const_checksum_accumulate() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(2);
    let len = dag.var(0);
    let v_iter = dag.var(1);
    let c1 = dag.const_u64(1);
    let c2 = dag.const_u64(2);
    let c2034 = dag.const_u64(2034);

    let len_p1 = dag.addr_offset(len, 1);
    let lim = dag.shift_val(Width::W64, ShiftOp::Shr, len_p1, c1);
    let idx = dag.mul_lo(Width::W64, false, v_iter, c2);
    let end = dag.alu_val(Width::W64, AluOp::Add, idx, c2);

    let assumps = vec![
        Constraint::Ule { a: len, b: c2034 },
        Constraint::Ult { a: v_iter, b: lim },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let step_idx = ctx.prove_ule(&mut dag, end, c2034);
    assert!(
        step_idx.is_some(),
        "expected Ule(2*v_iter + 2, 2034) from len <= 2034 and v_iter < (len + 1) >> 1"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ule_ult_and_w32_sum_const_bound_cert_der() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{AbsBytePub, Constraint, check_proof_steps};

    let mut dag = SymDag::new(3);
    let r = dag.var(0);
    let s = dag.var(1);
    let v_iter = dag.var(2);
    let c2 = dag.const_u64(2);
    let c4 = dag.const_u64(4);
    let c35 = dag.const_u64(35);
    let mask_fc = dag.const_u64(0xffff_fffc);
    let c_458212 = dag.const_u64(458212);
    let c_458752 = dag.const_u64(458752);

    let sum = dag.addr_val(Some(r), Some(s), 1, 0, u64::MAX);
    let rbx = dag.alu_val(Width::W64, AluOp::Add, sum, c2);
    let z32 = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: rbx,
            byte_idx: 0,
        },
        AbsBytePub::SymByte {
            node: rbx,
            byte_idx: 1,
        },
        AbsBytePub::SymByte {
            node: rbx,
            byte_idx: 2,
        },
        AbsBytePub::SymByte {
            node: rbx,
            byte_idx: 3,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);
    let lim = dag.alu_val(Width::W32, AluOp::And, z32, mask_fc);
    let idx = dag.mul_lo(Width::W64, false, v_iter, c4);
    let goal_lhs = dag.alu_val(Width::W64, AluOp::Add, idx, c_458212);

    let assumps = vec![
        Constraint::Ule { a: r, b: c35 },
        Constraint::Ule { a: s, b: c35 },
        Constraint::Ult { a: idx, b: lim },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let step_idx = ctx.prove_ule(&mut dag, goal_lhs, c_458752);
    assert!(
        step_idx.is_some(),
        "expected Ule(idx + 458212, 458752) from Ult(idx, And(W32, zext32(r + s + 2), 0xffff_fffc))"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_packbytes_and_w32_lower_bound_cert_der() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{AbsBytePub, Constraint, check_proof_steps};

    let mut dag = SymDag::new(2);
    let v1 = dag.var(0);
    let v2 = dag.var(1);
    let c0 = dag.const_u64(0);
    let c1 = dag.const_u64(1);
    let c2 = dag.const_u64(2);
    let c4 = dag.const_u64(4);
    let c35 = dag.const_u64(35);
    let mask_fc = dag.const_u64(0xffff_fffc);

    let s = dag.addr_val(Some(v1), Some(v2), 1, 0, u64::MAX);
    let n = dag.alu_val(Width::W64, AluOp::Add, s, c2);
    let a32 = dag.alu_val(Width::W32, AluOp::And, n, mask_fc);
    let pb = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: a32,
            byte_idx: 0,
        },
        AbsBytePub::SymByte {
            node: a32,
            byte_idx: 1,
        },
        AbsBytePub::SymByte {
            node: a32,
            byte_idx: 2,
        },
        AbsBytePub::SymByte {
            node: a32,
            byte_idx: 3,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);

    let assumps = vec![
        Constraint::Ule { a: c1, b: v1 },
        Constraint::Ule { a: v1, b: c35 },
        Constraint::Ule { a: c1, b: v2 },
        Constraint::Ule { a: v2, b: c35 },
        Constraint::Ne { a: pb, b: c4 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ult(&mut dag, c0, pb).is_some(),
        "expected Ult(0, PackBytes(And(W32, v1+v2+2, 0xffff_fffc)))"
    );
    assert!(
        ctx.prove_ult(&mut dag, c4, pb).is_some(),
        "expected Ult(4, PackBytes(And(W32, v1+v2+2, 0xffff_fffc)))"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ne_packbytes_and_w32_proves_ult_shr_cert_der() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{AbsBytePub, Constraint, check_proof_steps};

    let mut dag = SymDag::new(2);
    let v1 = dag.var(0);
    let v2 = dag.var(1);
    let c1 = dag.const_u64(1);
    let c2 = dag.const_u64(2);
    let c4 = dag.const_u64(4);
    let c35 = dag.const_u64(35);
    let mask_fc = dag.const_u64(0xffff_fffc);

    let s = dag.addr_val(Some(v1), Some(v2), 1, 0, u64::MAX);
    let n = dag.alu_val(Width::W64, AluOp::Add, s, c2);
    let a32 = dag.alu_val(Width::W32, AluOp::And, n, mask_fc);
    let pb = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: a32,
            byte_idx: 0,
        },
        AbsBytePub::SymByte {
            node: a32,
            byte_idx: 1,
        },
        AbsBytePub::SymByte {
            node: a32,
            byte_idx: 2,
        },
        AbsBytePub::SymByte {
            node: a32,
            byte_idx: 3,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);
    let shr_n = dag.shift_val(Width::W64, ShiftOp::Shr, n, c2);

    let assumps = vec![
        Constraint::Ule { a: c1, b: v1 },
        Constraint::Ule { a: v1, b: c35 },
        Constraint::Ule { a: c1, b: v2 },
        Constraint::Ule { a: v2, b: c35 },
        Constraint::Ne { a: pb, b: c4 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ult(&mut dag, c1, shr_n).is_some(),
        "expected Ult(1, n >> 2) from Ne(PackBytes(And(W32, n, 0xffff_fffc)), 4)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ule_lb_on_add_disp_dhcp_option_bound() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(4);
    let len = dag.var(0);
    let n = dag.var(1);
    let idx = dag.var(2);
    let raw_olen = dag.var(3);
    let c2 = dag.const_u64(2);
    let c255 = dag.const_u64(255);
    let c65535 = dag.const_u64(65535);

    let olen = dag.alu_val(Width::W64, AluOp::And, raw_olen, c255);
    let idx_olen = dag.addr_val(Some(idx), Some(olen), 1, 0, u64::MAX);
    let end_opt = dag.alu_val(Width::W64, AluOp::Add, idx_olen, c2);

    let assumps = vec![
        Constraint::Ule { a: n, b: len },
        Constraint::Ule { a: n, b: c65535 },
        Constraint::Ult { a: idx, b: n },
        Constraint::Ule { a: end_opt, b: n },
        Constraint::Ule { a: c2, b: olen },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let idx_p2 = dag.addr_offset(idx, 2);
    let end_read = dag.alu_val(Width::W64, AluOp::Add, idx_p2, c2);
    assert!(
        ctx.prove_ule(&mut dag, end_read, len).is_some(),
        "expected Ule(AddrOffset(idx, 2) + 2, len) from olen >= 2 and (idx + olen) + 2 <= n <= len"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // Iter-0 case where `idx = Const(240)` folds into `AddrVal(olen, disp: 240)`:
    // `olen >= 2 && (olen + 240) + 2 <= n <= len ==> 244 <= len`.
    let mut dag0 = SymDag::new(3);
    let len0 = dag0.var(0);
    let n0 = dag0.var(1);
    let raw_olen0 = dag0.var(2);
    let c2_0 = dag0.const_u64(2);
    let c244_0 = dag0.const_u64(244);
    let c255_0 = dag0.const_u64(255);
    let c65535_0 = dag0.const_u64(65535);
    let olen0 = dag0.alu_val(Width::W64, AluOp::And, raw_olen0, c255_0);
    let idx_olen0 = dag0.addr_val(Some(olen0), None, 1, 240, u64::MAX);
    let end_opt0 = dag0.alu_val(Width::W64, AluOp::Add, idx_olen0, c2_0);
    let assumps0 = vec![
        Constraint::Ule { a: n0, b: len0 },
        Constraint::Ule { a: n0, b: c65535_0 },
        Constraint::Ule { a: end_opt0, b: n0 },
        Constraint::Ule { a: c2_0, b: olen0 },
    ];
    let mut ctx0 = ProofCtx::new(assumps0.clone());
    ctx0.import_premises_and_saturate(&mut dag0);
    assert!(
        ctx0.prove_ule(&mut dag0, c244_0, len0).is_some(),
        "expected Ule(244, len) from olen >= 2 and (olen + 240) + 2 <= n <= len"
    );
    assert!(check_proof_steps(
        &dag0.nodes,
        dag0.num_vars,
        &assumps0,
        &ctx0.steps
    ));

    // Third case (`Ult(0, olen)` -> `Ule(1, olen)` via SuccPredOrder, matching option 53 at 0x14002901c):
    let mut dag1 = SymDag::new(4);
    let len1 = dag1.var(0);
    let n1 = dag1.var(1);
    let idx1 = dag1.var(2);
    let raw_olen1 = dag1.var(3);
    let c0_1 = dag1.const_u64(0);
    let c1_1 = dag1.const_u64(1);
    let c2_1 = dag1.const_u64(2);
    let c255_1 = dag1.const_u64(255);
    let c65535_1 = dag1.const_u64(65535);
    let olen1 = dag1.alu_val(Width::W64, AluOp::And, raw_olen1, c255_1);
    let idx_olen1 = dag1.addr_val(Some(idx1), Some(olen1), 1, 0, u64::MAX);
    let end_opt1 = dag1.alu_val(Width::W64, AluOp::Add, idx_olen1, c2_1);
    let assumps1 = vec![
        Constraint::Ule { a: n1, b: len1 },
        Constraint::Ule { a: n1, b: c65535_1 },
        Constraint::Ult { a: idx1, b: n1 },
        Constraint::Ule { a: end_opt1, b: n1 },
        Constraint::Ult { a: c0_1, b: olen1 },
    ];
    let mut ctx1 = ProofCtx::new(assumps1.clone());
    ctx1.import_premises_and_saturate(&mut dag1);
    let idx_p2_1 = dag1.addr_offset(idx1, 2);
    let end_opt53 = dag1.alu_val(Width::W64, AluOp::Add, idx_p2_1, c1_1);
    assert!(
        ctx1.prove_ule(&mut dag1, end_opt53, len1).is_some(),
        "expected Ule(AddrOffset(idx, 2) + 1, len) from Ult(0, olen) and (idx + olen) + 2 <= n <= len"
    );
    assert!(check_proof_steps(
        &dag1.nodes,
        dag1.num_vars,
        &assumps1,
        &ctx1.steps
    ));
}

#[test]
fn test_ule_scaled_addrval_const_bound_range_at() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(1);
    let i = dag.var(0);
    let c7 = dag.const_u64(7);
    let c16 = dag.const_u64(16);
    let c24 = dag.const_u64(24);
    let c24498 = dag.const_u64(24498);

    let i_times_5 = dag.addr_val(Some(i), Some(i), 4, 0, u64::MAX);
    let entry_off = dag.addr_val(Some(c24), Some(i_times_5), 8, 0, u64::MAX);
    let range_off = dag.alu_val(Width::W64, AluOp::Add, entry_off, c16);

    let assumps = vec![Constraint::Ule { a: i, b: c7 }];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ult(&mut dag, range_off, c24498).is_some(),
        "expected Ult(Add(AddrVal(Const(24), AddrVal(i, i, 4, 0), 8, 0), 16), 24498)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_eq_packbytes_and_w8_setcc_pair() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsBytePub, AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, SymNode, check_proof_steps,
    };

    let mut dag = SymDag::new(3);
    let b_len = dag.var(0);
    let off = dag.var(1);
    let len = dag.var(2);
    let c1 = dag.const_u64(1);

    let rem = dag.alu_val(Width::W64, AluOp::Sub, b_len, off);
    // `c1_flag`: `setae` (`!CF`, `cc = 0x3`) on `sub(b_len, off)` (`off <= b_len`)
    let cf1 = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Sub,
        w: Width::W64,
        a: b_len,
        b: off,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Cf,
    });
    let cond1 = dag.cond_code(
        0x3,
        SymFlags {
            cf: AbsFlag::Sym(cf1),
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Secret,
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Secret,
        },
    );
    let s1 = dag.setcc_val(AbsFlagPub::Sym(cond1));
    let ps1 = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: s1,
            byte_idx: 0,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);

    // `c2_flag`: `setbe` (`CF || ZF`, `cc = 0x6`) on `cmp(len, rem)` (`len <= b_len - off`)
    let cf2 = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: len,
        b: rem,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Cf,
    });
    let zf2 = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: len,
        b: rem,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    });
    let cond2 = dag.cond_code(
        0x6,
        SymFlags {
            cf: AbsFlag::Sym(cf2),
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Sym(zf2),
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Secret,
        },
    );
    let s2 = dag.setcc_val(AbsFlagPub::Sym(cond2));
    let ps2 = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: s2,
            byte_idx: 0,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);

    let and_w8 = dag.alu_val(Width::W8, AluOp::And, ps1, ps2);
    let pack_and = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: and_w8,
            byte_idx: 0,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);

    let assumps = vec![Constraint::Eq { a: pack_and, b: c1 }];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let sum = dag.alu_val(Width::W64, AluOp::Add, off, len);
    assert!(
        ctx.prove_no_overflow_add(&mut dag, off, len).is_some(),
        "expected NoOverflowAdd(off, len) from PackBytes_low8(And(W8, setcc1, setcc2)) == 1"
    );
    assert!(
        ctx.prove_ule(&mut dag, sum, b_len).is_some(),
        "expected Ule(off + len, b_len) from PackBytes_low8(And(W8, setcc1, setcc2)) == 1"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_pop_rx_frame_unrolled_tail_and_disjoint_mask() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(5);
    let buf_idx = dag.var(0);
    let total_len = dag.var(1);
    let hdr_len = dag.var(2);
    let q = dag.var(3);
    let i_tail = dag.var(4);

    let c0 = dag.const_u64(0);
    let c1 = dag.const_u64(1);
    let c7 = dag.const_u64(7);
    let c8 = dag.const_u64(8);
    let c11 = dag.const_u64(11);
    let c32 = dag.const_u64(32);
    let c0xff8 = dag.const_u64(0xff8);
    let c2048 = dag.const_u64(2048);
    let c65536 = dag.const_u64(65536);

    let flen = dag.alu_val(Width::W64, AluOp::Sub, total_len, hdr_len);
    let and_hi = dag.alu_val(Width::W64, AluOp::And, flen, c0xff8);
    let and_lo = dag.alu_val(Width::W64, AluOp::And, flen, c7);
    let mul8 = dag.mul_lo(Width::W64, false, q, c8);
    let mul8_p8 = dag.addr_offset(mul8, 8);

    let assumps = vec![
        Constraint::Ult { a: buf_idx, b: c32 },
        Constraint::Ule {
            a: total_len,
            b: c2048,
        },
        Constraint::Ult {
            a: hdr_len,
            b: total_len,
        },
        Constraint::Eq {
            a: and_hi,
            b: mul8_p8,
        },
        Constraint::Ult { a: c0, b: and_lo },
        Constraint::Ult {
            a: i_tail,
            b: and_lo,
        },
    ];

    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let expected_hi = ctx.normalize_node(&mut dag, and_hi).0;
    assert_eq!(
        ctx.normalize_node(&mut dag, mul8_p8).0,
        expected_hi,
        "expected mul8_p8 to normalize to norm(and_hi)"
    );
    let hi_plus_i = dag.alu_val(Width::W64, AluOp::Add, and_hi, i_tail);
    assert!(
        ctx.prove_ult(&mut dag, hi_plus_i, flen).is_some(),
        "expected Ult(and_hi + i_tail, flen)"
    );
    let hi_plus_i_p1 = dag.alu_val(Width::W64, AluOp::Add, hi_plus_i, c1);
    assert!(
        ctx.prove_ule(&mut dag, hi_plus_i_p1, c2048).is_some(),
        "expected Ule(and_hi + i_tail + 1, 2048)"
    );

    let buf_off = dag.shift_val(Width::W64, ShiftOp::Shl, buf_idx, c11);
    let mul8_hdr = dag.alu_val(Width::W64, AluOp::Add, mul8_p8, hdr_len);
    let buf_mul_hdr = dag.alu_val(Width::W64, AluOp::Add, buf_off, mul8_hdr);
    let rx_off = dag.alu_val(Width::W64, AluOp::Add, buf_mul_hdr, i_tail);
    assert!(
        ctx.prove_ult(&mut dag, rx_off, c65536).is_some(),
        "expected Ult((buf_idx << 11) + (mul8_p8 + hdr_len) + i_tail, 65536)"
    );

    let local_tail = dag.addr_val(Some(mul8), Some(i_tail), 1, 8, u64::MAX);
    assert!(
        ctx.prove_ult(&mut dag, local_tail, c2048).is_some(),
        "expected Ult(AddrVal(mul8, i_tail, 1, 8), 2048)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_nested_sum_ule_decomposition_for_try_pack_headers() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    // Case 1: `off2 = AddrVal(n0, n1, 1, 0)`, `off3 = Add(n2, off2)`, `total = AddrVal(n3, off3, 1, 0)`.
    {
        let mut dag = SymDag::new(4);
        let n0 = dag.var(0);
        let n1 = dag.var(1);
        let n2 = dag.var(2);
        let n3 = dag.var(3);

        let c24 = dag.const_u64(24);
        let c36 = dag.const_u64(36);
        let c320 = dag.const_u64(320);
        let c1311 = dag.const_u64(1311);
        let c24514 = dag.const_u64(24514);

        let off2 = dag.addr_val(Some(n0), Some(n1), 1, 0, u64::MAX);
        let off3 = dag.alu_val(Width::W64, AluOp::Add, n2, off2);
        let total = dag.addr_val(Some(n3), Some(off3), 1, 0, u64::MAX);

        let assumps = vec![
            Constraint::Ule { a: n0, b: c1311 },
            Constraint::Ule { a: n1, b: c24514 },
            Constraint::Ule { a: n2, b: c24 },
            Constraint::Ule { a: n3, b: c36 },
            Constraint::Ule { a: total, b: c320 },
        ];
        let mut ctx = ProofCtx::new(assumps.clone());
        ctx.import_premises_and_saturate(&mut dag);

        assert!(ctx.prove_ule(&mut dag, n0, c320).is_some(), "n0 <= 320");
        assert!(ctx.prove_ule(&mut dag, n1, c320).is_some(), "n1 <= 320");
        assert!(ctx.prove_ule(&mut dag, off2, c320).is_some(), "off2 <= 320");
        assert!(ctx.prove_ule(&mut dag, off3, c320).is_some(), "off3 <= 320");
        assert!(
            ctx.prove_no_overflow_add(&mut dag, n0, n1).is_some(),
            "NoOverflowAdd(n0, n1)"
        );
        assert!(
            ctx.prove_no_overflow_add(&mut dag, n2, off2).is_some(),
            "NoOverflowAdd(n2, off2)"
        );
        assert!(
            ctx.prove_no_overflow_add(&mut dag, n3, off3).is_some(),
            "NoOverflowAdd(n3, off3)"
        );
        assert!(check_proof_steps(
            &dag.nodes,
            dag.num_vars,
            &assumps,
            &ctx.steps
        ));
    }

    // Case 2: folded `off3 = AddrVal(n0, n1, 1, 22)`, `total = AddrVal(n3, off3, 1, 0)`.
    {
        let mut dag = SymDag::new(3);
        let n0 = dag.var(0);
        let n1 = dag.var(1);
        let n3 = dag.var(2);

        let c22 = dag.const_u64(22);
        let c36 = dag.const_u64(36);
        let c320 = dag.const_u64(320);
        let c1311 = dag.const_u64(1311);
        let c24514 = dag.const_u64(24514);

        let off2 = dag.addr_val(Some(n0), Some(n1), 1, 0, u64::MAX);
        let off3 = dag.addr_val(Some(n0), Some(n1), 1, 22, u64::MAX);
        let total = dag.addr_val(Some(n3), Some(off3), 1, 0, u64::MAX);

        let assumps = vec![
            Constraint::Ule { a: n0, b: c1311 },
            Constraint::Ule { a: n1, b: c24514 },
            Constraint::Ule { a: n3, b: c36 },
            Constraint::Ule { a: total, b: c320 },
        ];
        let mut ctx = ProofCtx::new(assumps.clone());
        ctx.import_premises_and_saturate(&mut dag);

        assert!(ctx.prove_ule(&mut dag, n0, c320).is_some(), "c2: n0 <= 320");
        assert!(ctx.prove_ule(&mut dag, n1, c320).is_some(), "c2: n1 <= 320");
        assert!(
            ctx.prove_ule(&mut dag, off2, c320).is_some(),
            "c2: off2 <= 320"
        );
        assert!(
            ctx.prove_ule(&mut dag, off3, c320).is_some(),
            "c2: off3 <= 320"
        );
        assert!(
            ctx.prove_no_overflow_add(&mut dag, n0, n1).is_some(),
            "c2: NoOverflowAdd(n0, n1)"
        );
        assert!(
            ctx.prove_no_overflow_add(&mut dag, c22, off2).is_some(),
            "c2: NoOverflowAdd(22, off2)"
        );
        assert!(
            ctx.prove_no_overflow_add(&mut dag, n3, off3).is_some(),
            "c2: NoOverflowAdd(n3, off3)"
        );
        assert!(check_proof_steps(
            &dag.nodes,
            dag.num_vars,
            &assumps,
            &ctx.steps
        ));
    }
}

#[test]
fn test_min_idiom_w64_transitivity_and_bytes_at_subslice() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    for (cc, sym_blen) in [(0x2u8, false), (0x3u8, false), (0x2u8, true), (0x3u8, true)] {
        let mut dag = SymDag::new(if sym_blen { 3 } else { 2 });
        let raw_off = dag.var(0);
        let raw_len = dag.var(1);
        let c24514 = dag.const_u64(24514);
        let c65536 = dag.const_u64(65536);
        let b_len = if sym_blen { dag.var(2) } else { c24514 };

        let mk_min = |dag: &mut SymDag, x: u16, y: u16| -> u16 {
            let (cmp_a, cmp_b) = if cc == 0x2 { (x, y) } else { (y, x) };
            let cf = dag.alu_flag(
                Width::W64,
                AluOp::Cmp,
                FlagId::Cf,
                cmp_a,
                cmp_b,
                AbsFlagPub::Const(false),
            );
            let cond = dag.cond_code(
                cc,
                SymFlags {
                    cf: AbsFlag::Sym(cf),
                    pf: AbsFlag::Secret,
                    af: AbsFlag::Secret,
                    zf: AbsFlag::Secret,
                    sf: AbsFlag::Secret,
                    of: AbsFlag::Secret,
                    df: AbsFlag::Const(false),
                    if_flag: AbsFlag::Secret,
                },
            );
            dag.ite(AbsFlagPub::Sym(cond), x, y)
        };

        let off = mk_min(&mut dag, raw_off, b_len);
        let rem = dag.alu_val(Width::W64, AluOp::Sub, b_len, off);
        let len = mk_min(&mut dag, raw_len, rem);
        let end = dag.alu_val(Width::W64, AluOp::Add, off, len);

        let assumps = if sym_blen {
            vec![Constraint::Ule {
                a: b_len,
                b: c24514,
            }]
        } else {
            vec![]
        };
        let mut ctx = ProofCtx::new(assumps.clone());
        ctx.import_premises_and_saturate(&mut dag);

        assert!(
            ctx.prove_ule(&mut dag, off, b_len).is_some(),
            "cc={cc} sym={sym_blen}: Ule(off, b_len)"
        );
        assert!(
            ctx.prove_ule(&mut dag, len, b_len).is_some(),
            "cc={cc} sym={sym_blen}: Ule(len, b_len)"
        );
        assert!(
            ctx.prove_ule(&mut dag, len, c65536).is_some(),
            "cc={cc} sym={sym_blen}: Ule(len, 65536)"
        );
        assert!(
            ctx.prove_no_overflow_add(&mut dag, off, len).is_some(),
            "cc={cc} sym={sym_blen}: NoOverflowAdd(off, len)"
        );
        assert!(
            ctx.prove_ule(&mut dag, end, b_len).is_some(),
            "cc={cc} sym={sym_blen}: Ule(Add(off, len), b_len)"
        );
        assert!(
            check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
            "cc={cc} sym={sym_blen}: check_proof_steps"
        );
    }
}

#[test]
fn test_rep_movsq_rdata_src_add_mono() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    for use_addr_sum in [false, true] {
        let mut dag = SymDag::new(4);
        let src_off = dag.var(0);
        let count = dag.var(1);
        let prefix = dag.var(2);
        let i = dag.var(3);
        let c0 = dag.const_u64(0);
        let c3 = dag.const_u64(3);
        let c8 = dag.const_u64(8);
        let c320 = dag.const_u64(320);
        let c110592 = dag.const_u64(110592);

        let rem = dag.alu_val(Width::W64, AluOp::Sub, count, prefix);
        let q = dag.shift_val(Width::W64, ShiftOp::Shr, rem, c3);
        let sub_q_i = dag.alu_val(Width::W64, AluOp::Sub, q, i);
        let sum_src_count = if use_addr_sum {
            dag.addr_val(Some(src_off), Some(count), 1, 0, u64::MAX)
        } else {
            dag.alu_val(Width::W64, AluOp::Add, src_off, count)
        };

        let scaled_i = dag.mul_lo(Width::W64, false, i, c8);
        let qword_off = dag.alu_val(Width::W64, AluOp::Add, prefix, scaled_i);
        let elem_off = dag.alu_val(Width::W64, AluOp::Add, src_off, qword_off);
        let total_end = dag.alu_val(Width::W64, AluOp::Add, elem_off, c8);

        let assumps = vec![
            Constraint::Ule {
                a: sum_src_count,
                b: c110592,
            },
            Constraint::NoOverflowAdd {
                a: src_off,
                b: count,
            },
            Constraint::Ule {
                a: prefix,
                b: count,
            },
            Constraint::Ule { a: count, b: c320 },
            Constraint::Ule { a: i, b: q },
            Constraint::Ne { a: sub_q_i, b: c0 },
        ];
        let mut ctx = ProofCtx::new(assumps.clone());
        ctx.import_premises_and_saturate(&mut dag);

        assert!(
            ctx.prove_ule(&mut dag, total_end, c110592).is_some(),
            "use_addr_sum={use_addr_sum}: Ule(Add(Add(src_off, Add(prefix, i*8)), 8), 110592)"
        );
        assert!(
            ctx.prove_no_overflow_add(&mut dag, elem_off, c8).is_some(),
            "use_addr_sum={use_addr_sum}: NoOverflowAdd(elem_off, 8)"
        );
        assert!(
            check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
            "use_addr_sum={use_addr_sum}: check_proof_steps"
        );
    }
}

#[test]
fn test_disjoint_stack_const_off_vs_dyn_off_subslice() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(2);
    let sb = dag.var(0);
    let r15 = dag.var(1);
    let c320 = dag.const_u64(320);
    let c48 = dag.const_u64(48);
    let c136 = dag.const_u64(136);
    let c130368 = dag.const_u64(130368);
    let c131008 = dag.const_u64(131008);
    let c131072 = dag.const_u64(131072);

    let dyn_off = dag.addr_offset(r15, 130368);
    let b2 = dag.addr_offset(sb, 130320);
    let l2 = c48;
    let b1_inner = dag.addr_val(Some(sb), Some(r15), 1, 130232, u64::MAX);
    let b1 = dag.alu_val(Width::W64, AluOp::Add, b1_inner, c136);
    let l1 = dag.alu_val(Width::W64, AluOp::Sub, c131008, dyn_off);
    let sub_base_add = dag.alu_val(Width::W64, AluOp::Add, sb, dyn_off);

    let assumps = vec![
        Constraint::NoOverflowAdd { a: sb, b: c131072 },
        Constraint::Ule { a: r15, b: c320 },
        Constraint::Ule {
            a: dyn_off,
            b: c131008,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.prove_eq(&mut dag, b1, sub_base_add).is_some(),
        "Eq(b1, Add(sb, dyn_off))"
    );
    assert!(
        ctx.prove_ule(&mut dag, c130368, dyn_off).is_some(),
        "Ule(130368, dyn_off)"
    );
    assert!(
        ctx.prove_disjoint(&mut dag, b1, l1, b2, l2).is_some(),
        "Disjoint(b1, l1, b2, l2)"
    );
    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
        "check_proof_steps"
    );
}

#[test]
fn test_prove_mem_access_const_subbase_bounded_scaled_index() {
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_from_node, write_reg_local};
    use uws_x86_ct::isa::model::{AluOp, MemAddr, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    let rdata_base: u64 = 5_369_065_472;
    let rdata_len: u64 = 110_592;
    let rdata = vec![0u8; rdata_len as usize];

    let mut dag = SymDag::new(3);
    let base_n = dag.const_u64(rdata_base);
    let len_n = dag.const_u64(rdata_len);
    let subbase_n = dag.const_u64(rdata_base + 240);
    let c0 = dag.const_u64(0);
    let c5 = dag.const_u64(5);
    let c16 = dag.const_u64(16);
    let c24506 = dag.const_u64(24_506);
    let entry_idx = dag.var(2);

    let scaled = dag.mul_lo(Width::W64, false, entry_idx, c5);
    let addr_part = dag.addr_val(Some(c0), Some(scaled), 8, 0, u64::MAX);
    let r8_node = dag.alu_val(Width::W64, AluOp::Add, addr_part, c16);

    let regions = vec![MemRegionSpec {
        kind: RegionKind::ImageRdata,
        base_node: base_n,
        len_node: len_n,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let assumps = vec![Constraint::Ule {
        a: r8_node,
        b: c24506,
    }];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(
        &mut regs,
        uws_ct_dag::dag::REG_RCX,
        Width::W64,
        true,
        abs_word_from_node(subbase_n),
    );
    write_reg_local(
        &mut regs,
        uws_ct_dag::dag::REG_R8,
        Width::W64,
        true,
        abs_word_from_node(r8_node),
    );

    let mc0 = ctx.prove_mem_access(
        &mut dag,
        &regions,
        rdata_base,
        &rdata,
        &regs,
        MemAddr {
            base: Some(uws_ct_dag::dag::REG_RCX),
            index: Some((uws_ct_dag::dag::REG_R8, 1)),
            disp: 0,
            rip_rel: false,
        },
        0x14002_5e6a,
        Width::W32,
        true,
    );
    assert!(
        mc0.is_some(),
        "expected prove_mem_access(disp=0) to prove bounds"
    );

    let mc4 = ctx.prove_mem_access(
        &mut dag,
        &regions,
        rdata_base,
        &rdata,
        &regs,
        MemAddr {
            base: Some(uws_ct_dag::dag::REG_RCX),
            index: Some((uws_ct_dag::dag::REG_R8, 1)),
            disp: 4,
            rip_rel: false,
        },
        0x14002_5e6f,
        Width::W32,
        true,
    );
    assert!(
        mc4.is_some(),
        "expected prove_mem_access(disp=4) to prove bounds"
    );
    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
        "check_proof_steps"
    );
}

#[test]
fn test_rdata_subslice_loop_bounds_extract_etag() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let rdata_base: u64 = 0x1_4004_0000;
    let rdata_len: u64 = 110_592;
    let mut dag = SymDag::new(6);
    let rb = dag.const_u64(rdata_base);
    let rl = dag.const_u64(rdata_len);
    let p = dag.var(0);
    let hlen = dag.var(1);
    let v_pos = dag.var(2);
    let v_crlf = dag.var(3);
    let v_colon = dag.var(4);
    let v_next = dag.var(5);

    let sub_p_rb = dag.alu_val(Width::W64, AluOp::Sub, p, rb);
    let add_sub_hlen = dag.alu_val(Width::W64, AluOp::Add, sub_p_rb, hlen);
    let rem_ptr = dag.addr_val(Some(p), Some(v_pos), 1, 0, u64::MAX);
    let rem_len = dag.alu_val(Width::W64, AluOp::Sub, hlen, v_pos);
    let val_ptr = dag.addr_val(Some(rem_ptr), Some(v_colon), 1, 1, u64::MAX);
    let colon_p1 = dag.addr_offset(v_colon, 1);
    let val_len = dag.alu_val(Width::W64, AluOp::Sub, v_crlf, colon_p1);
    let next_off = dag.addr_offset(v_next, 2);
    let next_ptr = dag.addr_val(Some(p), Some(v_next), 1, 2, u64::MAX);
    let next_len = dag.alu_val(Width::W64, AluOp::Sub, hlen, next_off);

    let assumps = vec![
        Constraint::Ule { a: rb, b: p },
        Constraint::Ule { a: sub_p_rb, b: rl },
        Constraint::NoOverflowAdd {
            a: sub_p_rb,
            b: hlen,
        },
        Constraint::Ule {
            a: add_sub_hlen,
            b: rl,
        },
        Constraint::Ult { a: v_pos, b: hlen },
        Constraint::Ule {
            a: v_crlf,
            b: rem_len,
        },
        Constraint::Ult {
            a: v_colon,
            b: v_crlf,
        },
        Constraint::Ule {
            a: next_off,
            b: hlen,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    for (label, ptr, len) in [
        ("rem", rem_ptr, rem_len),
        ("line", rem_ptr, v_crlf),
        ("val_raw", val_ptr, val_len),
        ("next_rem", next_ptr, next_len),
    ] {
        assert!(
            ctx.prove_ule_depth(&mut dag, rb, ptr, 3).is_some(),
            "{label}: Ule(rb, ptr)"
        );
        let off = dag.alu_val(Width::W64, AluOp::Sub, ptr, rb);
        assert!(
            ctx.prove_ule_depth(&mut dag, off, rl, 3).is_some(),
            "{label}: Ule(Sub(ptr, rb), rl)"
        );
        assert!(
            ctx.prove_no_overflow_add_depth(&mut dag, off, len, 4)
                .is_some(),
            "{label}: NoOverflowAdd(Sub(ptr, rb), len)"
        );
        let end_off = dag.alu_val(Width::W64, AluOp::Add, off, len);
        assert!(
            ctx.prove_ule_depth(&mut dag, end_off, rl, 3).is_some(),
            "{label}: Ule(Add(Sub(ptr, rb), len), rl)"
        );
    }

    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
        "check_proof_steps"
    );
}

#[test]
fn test_rdata_subslice_multi_hop_ule_bfs_at_depth_zero() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, ProofRule, check_proof_steps};

    let rdata_base: u64 = 0x1_4004_0000;
    let rdata_len: u64 = 110_592;
    let mut dag = SymDag::new(7);
    let rb = dag.const_u64(rdata_base);
    let rl = dag.const_u64(rdata_len);
    let p = dag.var(0);
    let hlen = dag.var(1);
    let v_pos = dag.var(2);
    let v_crlf = dag.var(3);
    let v_colon = dag.var(4);
    let v_name_start = dag.var(5);
    let v_name_end = dag.var(6);

    let sub_p_rb = dag.alu_val(Width::W64, AluOp::Sub, p, rb);
    let add_sub_hlen = dag.alu_val(Width::W64, AluOp::Add, sub_p_rb, hlen);
    let rem_ptr = dag.addr_val(Some(p), Some(v_pos), 1, 0, u64::MAX);
    let rem_len = dag.alu_val(Width::W64, AluOp::Sub, hlen, v_pos);
    let name_ptr = dag.alu_val(Width::W64, AluOp::Add, rem_ptr, v_name_start);
    let name_len = dag.alu_val(Width::W64, AluOp::Sub, v_name_end, v_name_start);

    // 1) Pure multi-hop `Ult`/`Ule` chain at `depth == 0` with zero pre-saturation:
    let chain_assumps = vec![
        Constraint::Ule {
            a: v_crlf,
            b: rem_len,
        },
        Constraint::Ult {
            a: v_colon,
            b: v_crlf,
        },
        Constraint::Ule {
            a: v_name_end,
            b: v_colon,
        },
        Constraint::Ule {
            a: v_name_start,
            b: v_name_end,
        },
    ];
    let mut ctx_bfs = ProofCtx::new(chain_assumps.clone());
    for (i, &c) in chain_assumps.iter().enumerate() {
        assert!(
            ctx_bfs
                .try_emit(&dag, c, ProofRule::Premise { idx: i as u16 })
                .is_some()
        );
    }
    assert!(
        ctx_bfs
            .prove_ule_depth(&mut dag, v_colon, rem_len, 0)
            .is_some(),
        "2-hop Ult/Ule BFS at depth=0"
    );
    assert!(
        ctx_bfs
            .prove_ule_depth(&mut dag, v_name_end, rem_len, 0)
            .is_some(),
        "3-hop Ult/Ule BFS at depth=0"
    );
    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &chain_assumps, &ctx_bfs.steps),
        "chain check_proof_steps"
    );

    // 2) Full extract_etag `ImageRdata` sub-slice obligations for `(rem_ptr, v_colon)` and `(name_ptr, name_len)`:
    let assumps = vec![
        Constraint::Ule { a: rb, b: p },
        Constraint::Ule { a: sub_p_rb, b: rl },
        Constraint::NoOverflowAdd {
            a: sub_p_rb,
            b: hlen,
        },
        Constraint::Ule {
            a: add_sub_hlen,
            b: rl,
        },
        Constraint::Ult { a: v_pos, b: hlen },
        Constraint::Ule {
            a: v_crlf,
            b: rem_len,
        },
        Constraint::Ult {
            a: v_colon,
            b: v_crlf,
        },
        Constraint::Ule {
            a: v_name_end,
            b: v_colon,
        },
        Constraint::Ule {
            a: v_name_start,
            b: v_name_end,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    for (label, ptr, len) in [
        ("trim_colon_arg", rem_ptr, v_colon),
        ("hdr_name", name_ptr, name_len),
    ] {
        assert!(
            ctx.prove_ule_depth(&mut dag, rb, ptr, 3).is_some(),
            "{label}: Ule(rb, ptr)"
        );
        let off = dag.alu_val(Width::W64, AluOp::Sub, ptr, rb);
        assert!(
            ctx.prove_ule_depth(&mut dag, off, rl, 3).is_some(),
            "{label}: Ule(Sub(ptr, rb), rl)"
        );
        assert!(
            ctx.prove_no_overflow_add_depth(&mut dag, off, len, 4)
                .is_some(),
            "{label}: NoOverflowAdd(Sub(ptr, rb), len)"
        );
        let end_off = dag.alu_val(Width::W64, AluOp::Add, off, len);
        assert!(
            ctx.prove_ule_depth(&mut dag, end_off, rl, 3).is_some(),
            "{label}: Ule(Add(Sub(ptr, rb), len), rl)"
        );
    }

    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
        "full check_proof_steps"
    );
}

#[test]
fn test_no_overflow_add_direct_ub_fallback() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, ProofRule, check_proof_steps};

    // (a) Unsaturated Premise-only case where tight_const_max_of picks strictly tighter
    // indirect bounds (via Ult -> Ule) than the direct Ule steps in ctx.steps.
    for depth in [0u8, 1u8] {
        let mut dag = SymDag::new(4);
        let a = dag.var(0);
        let mid_a = dag.var(1);
        let b = dag.var(2);
        let mid_b = dag.var(3);
        let end_c = dag.const_u64(5_369_176_064);
        let end_c_m1 = dag.const_u64(5_369_176_063);
        let c65535 = dag.const_u64(65_535);
        let c65534 = dag.const_u64(65_534);

        let assumps = vec![
            Constraint::Ule { a, b: end_c },
            Constraint::Ult { a, b: mid_a },
            Constraint::Ule {
                a: mid_a,
                b: end_c_m1,
            },
            Constraint::Ule { a: b, b: c65535 },
            Constraint::Ult { a: b, b: mid_b },
            Constraint::Ule {
                a: mid_b,
                b: c65534,
            },
        ];
        let mut ctx = ProofCtx::new(assumps.clone());
        for (idx, c) in assumps.iter().copied().enumerate() {
            assert!(
                ctx.try_emit(&dag, c, ProofRule::Premise { idx: idx as u16 })
                    .is_some(),
                "emit premise {idx}"
            );
        }
        assert!(
            ctx.prove_no_overflow_add_depth(&mut dag, a, b, depth)
                .is_some(),
            "expected NoOverflowAdd(a, b) via direct const UBs at depth={depth}"
        );
        assert!(
            check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
            "part (a) depth={depth} check_proof_steps"
        );
    }

    // (b) Full extract_etag ImageRdata sub-slice obligations for (rem_ptr, v_colon).
    let mut dag = SymDag::new(5);
    let p = dag.var(0);
    let hlen = dag.var(1);
    let off_pos = dag.var(2);
    let v_crlf = dag.var(3);
    let v_colon = dag.var(4);

    let rb = dag.const_u64(5_369_110_529);
    let rl = dag.const_u64(65_535);
    let end_c = dag.const_u64(5_369_176_064);
    let c65535 = dag.const_u64(65_535);
    let c65534 = dag.const_u64(65_534);

    let rem_ptr = dag.addr_val(Some(p), Some(off_pos), 1, 0, u64::MAX);
    let p_plus_hlen = dag.alu_val(Width::W64, AluOp::Add, p, hlen);
    let rem_len = dag.alu_val(Width::W64, AluOp::Sub, hlen, off_pos);

    let assumps = vec![
        Constraint::Ule { a: rb, b: p },
        Constraint::Ule { a: p, b: end_c },
        Constraint::Ule { a: hlen, b: c65535 },
        Constraint::Ult { a: hlen, b: p },
        Constraint::NoOverflowAdd { a: p, b: hlen },
        Constraint::Ule {
            a: p_plus_hlen,
            b: end_c,
        },
        Constraint::Ult {
            a: off_pos,
            b: hlen,
        },
        Constraint::Ule {
            a: v_crlf,
            b: c65534,
        },
        Constraint::Ule {
            a: v_colon,
            b: c65535,
        },
        Constraint::Ult {
            a: v_colon,
            b: v_crlf,
        },
        Constraint::Ule {
            a: v_colon,
            b: rem_len,
        },
    ];

    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.prove_ule_depth(&mut dag, rb, rem_ptr, 3).is_some(),
        "rem_ptr: Ule(rb, rem_ptr)"
    );
    let sub_off = dag.alu_val(Width::W64, AluOp::Sub, rem_ptr, rb);
    assert!(
        ctx.prove_ule_depth(&mut dag, sub_off, rl, 3).is_some(),
        "rem_ptr: Ule(Sub(rem_ptr, rb), rl)"
    );
    assert!(
        ctx.prove_no_overflow_add_depth(&mut dag, sub_off, v_colon, 4)
            .is_some(),
        "rem_ptr: NoOverflowAdd(Sub(rem_ptr, rb), v_colon)"
    );
    let end_off = dag.alu_val(Width::W64, AluOp::Add, sub_off, v_colon);
    assert!(
        ctx.prove_ule_depth(&mut dag, end_off, rl, 3).is_some(),
        "rem_ptr: Ule(Add(Sub(rem_ptr, rb), v_colon), rl)"
    );
    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
        "part (b) check_proof_steps"
    );
}

#[test]
fn test_rdata_subslice_extract_etag_val_return_depth() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(7);
    let p = dag.var(0);
    let hlen = dag.var(1);
    let pos = dag.var(2);
    let line_len = dag.var(3);
    let colon = dag.var(4);
    let vs = dag.var(5);
    let ve = dag.var(6);

    let rb = dag.const_u64(5_369_110_529);
    let rl = dag.const_u64(65_535);
    let end_c = dag.const_u64(5_369_176_064);
    let c65535 = dag.const_u64(65_535);
    let c2 = dag.const_u64(2);
    let c1 = dag.const_u64(1);

    let r12 = dag.addr_val(Some(p), Some(pos), 1, 0, u64::MAX);
    let rem_len = dag.alu_val(Width::W64, AluOp::Sub, hlen, pos);
    let rem_minus_line = dag.alu_val(Width::W64, AluOp::Sub, rem_len, line_len);
    let colon_p1 = dag.addr_offset(colon, 1);
    let val_raw_len = dag.alu_val(Width::W64, AluOp::Sub, line_len, colon_p1);
    let p_colon = dag.addr_val(Some(r12), Some(colon), 1, 0, u64::MAX);
    let val_raw_ptr = dag.alu_val(Width::W64, AluOp::Add, p_colon, c1);
    let val_ptr = dag.alu_val(Width::W64, AluOp::Add, val_raw_ptr, vs);
    let val_len = dag.alu_val(Width::W64, AluOp::Sub, ve, vs);
    let p_plus_hlen = dag.alu_val(Width::W64, AluOp::Add, p, hlen);

    let assumps = vec![
        Constraint::Ule { a: rb, b: p },
        Constraint::Ule { a: p, b: end_c },
        Constraint::Ule { a: hlen, b: c65535 },
        Constraint::Ult { a: hlen, b: p },
        Constraint::NoOverflowAdd { a: p, b: hlen },
        Constraint::Ule {
            a: p_plus_hlen,
            b: end_c,
        },
        Constraint::Ult { a: pos, b: hlen },
        Constraint::Ule {
            a: line_len,
            b: rem_len,
        },
        Constraint::Ule {
            a: c2,
            b: rem_minus_line,
        },
        Constraint::Ult {
            a: colon,
            b: line_len,
        },
        Constraint::Ult { a: vs, b: ve },
        Constraint::Ule {
            a: ve,
            b: val_raw_len,
        },
        Constraint::Ule { a: c2, b: val_len },
    ];

    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.prove_ule_depth(&mut dag, colon_p1, line_len, 0)
            .is_some(),
        "SuccPredOrder at depth == 0: Ule(colon + 1, line_len)"
    );
    assert!(
        ctx.prove_ule_depth(&mut dag, rb, val_ptr, 5).is_some(),
        "Ule(rb, val_ptr) at depth 5"
    );
    let off = dag.alu_val(Width::W64, AluOp::Sub, val_ptr, rb);
    assert!(
        ctx.prove_ule_depth(&mut dag, off, rl, 5).is_some(),
        "Ule(Sub(val_ptr, rb), rl) at depth 5"
    );
    assert!(
        ctx.prove_no_overflow_add_depth(&mut dag, off, val_len, 5)
            .is_some(),
        "NoOverflowAdd(Sub(val_ptr, rb), val_len) at depth 5"
    );
    let end = dag.alu_val(Width::W64, AluOp::Add, off, val_len);
    assert!(
        ctx.prove_ule_depth(&mut dag, end, rl, 5).is_some(),
        "Ule(Add(Sub(val_ptr, rb), val_len), rl) at depth 5"
    );
    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
        "check_proof_steps failed"
    );
}

#[test]
fn test_rdata_subslice_extract_etag_inc_grouped_return() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    let mk_cc = |d: &mut SymDag, w: Width, op: AluOp, cc: u8, lhs: u16, rhs: u16| -> u16 {
        let cf = d.alu_flag(w, op, FlagId::Cf, lhs, rhs, AbsFlagPub::Const(false));
        let pf = d.alu_flag(w, op, FlagId::Pf, lhs, rhs, AbsFlagPub::Const(false));
        let zf = d.alu_flag(w, op, FlagId::Zf, lhs, rhs, AbsFlagPub::Const(false));
        let sf = d.alu_flag(w, op, FlagId::Sf, lhs, rhs, AbsFlagPub::Const(false));
        let of = d.alu_flag(w, op, FlagId::Of, lhs, rhs, AbsFlagPub::Const(false));
        d.cond_code(
            cc,
            SymFlags {
                cf: AbsFlag::Sym(cf),
                pf: AbsFlag::Sym(pf),
                af: AbsFlag::Secret,
                zf: AbsFlag::Sym(zf),
                sf: AbsFlag::Sym(sf),
                of: AbsFlag::Sym(of),
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Secret,
            },
        )
    };

    // Exact `extract_etag` `Some` exit shape from LLVM codegen:
    // `val_raw_ptr = Inc(Add(p, Add(pos, colon)))`, `val_ptr = Add(val_raw_ptr, vs)`,
    // `val_len = Sub(ve, vs)`, with `ImageRdata` entry preconditions and the exact
    // `FlagEq` branch guards (`SetccVal` + `And W8` + `Cmp W8`, `Sub` `Jbe`, `Cmp` `Jb`).
    let mut dag = SymDag::new(7);
    let p = dag.var(0);
    let hlen = dag.var(1);
    let pos = dag.var(2);
    let line_len = dag.var(3);
    let colon = dag.var(4);
    let vs = dag.var(5);
    let ve = dag.var(6);

    let rb = dag.const_u64(5_369_057_280);
    let rl = dag.const_u64(109_568);
    let c65535 = dag.const_u64(65_535);
    let c65534 = dag.const_u64(65_534);
    let c65533 = dag.const_u64(65_533);
    let c16384 = dag.const_u64(16_384);
    let c2 = dag.const_u64(2);
    let c1 = dag.const_u64(1);

    let p_off = dag.alu_val(Width::W64, AluOp::Sub, p, rb);
    let p_end_off = dag.alu_val(Width::W64, AluOp::Add, p_off, hlen);
    let p_plus_pos = dag.addr_val(Some(p), Some(pos), 1, 0, u64::MAX);
    let rem_len = dag.alu_val(Width::W64, AluOp::Sub, hlen, pos);
    let rem_minus_line = dag.alu_val(Width::W64, AluOp::Sub, rem_len, line_len);
    let cc_rem = mk_cc(&mut dag, Width::W64, AluOp::Cmp, 2, rem_minus_line, c2);
    let cc_colon_lt = mk_cc(&mut dag, Width::W64, AluOp::Cmp, 2, colon, line_len);
    let setb_colon = dag.setcc_val(AbsFlagPub::Sym(cc_colon_lt));
    let and_colon = dag.alu_val(Width::W8, AluOp::And, setb_colon, c1);
    let cc_and_ne1 = mk_cc(&mut dag, Width::W8, AluOp::Cmp, 5, and_colon, c1);
    let colon_p1 = dag.addr_offset(colon, 1);
    let val_raw_len = dag.alu_val(Width::W64, AluOp::Sub, line_len, colon_p1);
    let pos_plus_colon = dag.alu_val(Width::W64, AluOp::Add, pos, colon);
    let p_plus_pc = dag.alu_val(Width::W64, AluOp::Add, p, pos_plus_colon);
    let val_raw_ptr = dag.unary_val(Width::W64, UnaryOp::Inc, p_plus_pc);
    let val_ptr = dag.alu_val(Width::W64, AluOp::Add, val_raw_ptr, vs);
    let val_len = dag.alu_val(Width::W64, AluOp::Sub, ve, vs);
    let vs_plus_ve = dag.alu_val(Width::W64, AluOp::Add, vs, ve);
    let cc_ve_le_vs = mk_cc(&mut dag, Width::W64, AluOp::Sub, 6, ve, vs);
    let cc_val_lt2 = mk_cc(&mut dag, Width::W64, AluOp::Cmp, 2, val_len, c2);

    let assumps = vec![
        Constraint::Ule { a: c16384, b: p },
        Constraint::Ule { a: rb, b: p },
        Constraint::Ule { a: p_off, b: rl },
        Constraint::NoOverflowAdd { a: p_off, b: hlen },
        Constraint::Ule {
            a: p_end_off,
            b: rl,
        },
        Constraint::Ule { a: hlen, b: c65535 },
        Constraint::Ult { a: hlen, b: p },
        Constraint::Ult { a: pos, b: hlen },
        Constraint::Ule { a: pos, b: c65534 },
        Constraint::Ule {
            a: line_len,
            b: c65535,
        },
        Constraint::Ule {
            a: line_len,
            b: p_plus_pos,
        },
        Constraint::Ule {
            a: line_len,
            b: rem_len,
        },
        Constraint::FlagEq {
            flag_node: cc_rem,
            val: false,
        },
        Constraint::Ule {
            a: colon,
            b: c65535,
        },
        Constraint::Ule {
            a: colon,
            b: p_plus_pos,
        },
        Constraint::Ule {
            a: colon,
            b: line_len,
        },
        Constraint::FlagEq {
            flag_node: cc_and_ne1,
            val: false,
        },
        Constraint::Ule { a: vs, b: c65533 },
        Constraint::Ule {
            a: vs,
            b: val_raw_ptr,
        },
        Constraint::Ule {
            a: vs,
            b: val_raw_len,
        },
        Constraint::Ule { a: ve, b: c65533 },
        Constraint::Ule {
            a: ve,
            b: val_raw_ptr,
        },
        Constraint::Ule {
            a: ve,
            b: val_raw_len,
        },
        Constraint::NoOverflowAdd { a: vs, b: ve },
        Constraint::Ule {
            a: vs_plus_ve,
            b: val_raw_ptr,
        },
        Constraint::FlagEq {
            flag_node: cc_ve_le_vs,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: cc_val_lt2,
            val: false,
        },
    ];

    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let has_colon_lt = ctx.prove_ult_depth(&mut dag, colon, line_len, 2).is_some();
    let has_vs_lt_ve = ctx.prove_ult_depth(&mut dag, vs, ve, 2).is_some();
    let has_val_ge2 = ctx.prove_ule_depth(&mut dag, c2, val_len, 2).is_some();
    let has_rem_ge2 = ctx
        .prove_ule_depth(&mut dag, c2, rem_minus_line, 2)
        .is_some();
    let p1 = ctx.prove_ule_depth(&mut dag, rb, val_ptr, 5).is_some();
    let off = dag.alu_val(Width::W64, AluOp::Sub, val_ptr, rb);
    let p2 = ctx.prove_ule_depth(&mut dag, off, rl, 5).is_some();
    let p3 = ctx
        .prove_no_overflow_add_depth(&mut dag, off, val_len, 5)
        .is_some();
    let end = dag.alu_val(Width::W64, AluOp::Add, off, val_len);
    let p4 = ctx.prove_ule_depth(&mut dag, end, rl, 5).is_some();
    assert!(
        p1 && p2 && p3 && p4,
        "p1={p1} p2={p2} p3={p3} p4={p4} colon_lt={has_colon_lt} vs_lt_ve={has_vs_lt_ve} val_ge2={has_val_ge2} rem_ge2={has_rem_ge2}"
    );
    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
        "check_proof_steps failed"
    );
}

#[test]
fn test_prove_slice_in_region_derives_off_from_end() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(6);
    let p = dag.var(0);
    let hlen = dag.var(1);
    let line_len = dag.var(2);
    let colon = dag.var(3);
    let vs = dag.var(4);
    let ve = dag.var(5);

    let rb = dag.const_u64(5_369_065_472);
    let rl = dag.const_u64(110_592);
    let c0 = dag.const_u64(0);
    let c65535 = dag.const_u64(65_535);

    let off_p = dag.alu_val(Width::W64, AluOp::Sub, p, rb);
    let end_p = dag.alu_val(Width::W64, AluOp::Add, off_p, hlen);
    let rem0 = dag.alu_val(Width::W64, AluOp::Sub, hlen, c0);
    let colon_p1 = dag.addr_val(Some(colon), None, 1, 1, u64::MAX);
    let val_raw_len = dag.alu_val(Width::W64, AluOp::Sub, line_len, colon_p1);
    let p_colon = dag.addr_val(Some(p), Some(colon), 1, 0, u64::MAX);
    let val_raw_ptr = dag.unary_val(Width::W64, UnaryOp::Inc, p_colon);
    let qp = dag.alu_val(Width::W64, AluOp::Add, val_raw_ptr, vs);
    let ql = dag.alu_val(Width::W64, AluOp::Sub, ve, vs);

    let assumps = vec![
        Constraint::Ule { a: rb, b: p },
        Constraint::Ule { a: off_p, b: rl },
        Constraint::NoOverflowAdd { a: off_p, b: hlen },
        Constraint::Ule { a: end_p, b: rl },
        Constraint::Ule { a: hlen, b: c65535 },
        Constraint::Ult { a: hlen, b: p },
        Constraint::Ule {
            a: line_len,
            b: rem0,
        },
        Constraint::Ult {
            a: colon,
            b: line_len,
        },
        Constraint::Ule {
            a: vs,
            b: val_raw_len,
        },
        Constraint::Ule {
            a: ve,
            b: val_raw_len,
        },
        Constraint::Ult { a: vs, b: ve },
    ];

    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.prove_slice_in_region_depth(&mut dag, rb, rl, qp, ql, 5, 5),
        "prove_slice_in_region_depth should derive off <= rl from end <= rl"
    );
    let off = dag.alu_val(Width::W64, AluOp::Sub, qp, rb);
    let end = dag.alu_val(Width::W64, AluOp::Add, off, ql);
    assert!(ctx.find_step(&Constraint::Ule { a: rb, b: qp }).is_some());
    assert!(ctx.find_step(&Constraint::Ule { a: off, b: rl }).is_some());
    assert!(
        ctx.find_step(&Constraint::NoOverflowAdd { a: off, b: ql })
            .is_some()
    );
    assert!(ctx.find_step(&Constraint::Ule { a: end, b: rl }).is_some());
    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
        "check_proof_steps failed"
    );
}

#[test]
fn test_prove_mem_access_hoisted_sum_sub_range_preserves_region_inv() {
    use uws_ct_dag::dag::{ProofCtx, REG_RDI, SymDag, write_reg_local};
    use uws_x86_ct::isa::model::{AluOp, MemAddr, Width};
    use uws_x86_ct::symbolic::domain::{
        Constraint, MemRegionSpec, RegionDefault, RegionKind, RegionValInv, RegionValInvKind,
    };
    use uws_x86_ct::symbolic::step::{word_from_const_u64, write_mem_abs_exec};

    let live_net_base: u64 = 0x14007_57d8;
    let live_net_len: u64 = 0x15_e060;
    let rdata_base: u64 = 0x14005_0000;
    let rdata = vec![0u8; 64];

    for &(tcp_off, expected_hi) in &[(0x15d468u32, 0x15d868u32), (0x15da48u32, 0x15de48u32)] {
        let run_case = |iter0: bool, flip_add: bool| {
            let mut dag = SymDag::new(2);
            let r10 = if iter0 { dag.const_u64(0) } else { dag.var(0) };
            let v_rx_len = dag.var(1);
            let rax = dag.addr_val(Some(r10), Some(v_rx_len), 1, 0, u64::MAX);
            let c_1023 = dag.const_u64(1023);
            let c_1024 = dag.const_u64(1024);
            let c_base = dag.const_u64(live_net_base);
            let c_len = dag.const_u64(live_net_len);
            let c_tcp_ptr = dag.const_u64(live_net_base + (tcp_off as u64));
            let rdi_n = if flip_add {
                dag.alu_val(Width::W64, AluOp::Add, c_tcp_ptr, v_rx_len)
            } else {
                dag.alu_val(Width::W64, AluOp::Add, v_rx_len, c_tcp_ptr)
            };

            let regions = vec![MemRegionSpec {
                kind: RegionKind::BufferRw,
                base_node: c_base,
                len_node: c_len,
                default_class: RegionDefault::PubUnknown,
                is_sink: false,
                is_dma: false,
            }];
            let region_invs = vec![
                RegionValInv {
                    region_idx: 0,
                    start_off: 0x15d468,
                    end_off: 0x15da48,
                    stride: 0x5e0,
                    field_off: 0x400,
                    kind: RegionValInvKind::WordRange {
                        width: Width::W64,
                        lo: 0,
                        hi: 1024,
                    },
                },
                RegionValInv {
                    region_idx: 0,
                    start_off: 0x15da48,
                    end_off: 0x15e028,
                    stride: 0x5e0,
                    field_off: 0x400,
                    kind: RegionValInvKind::WordRange {
                        width: Width::W64,
                        lo: 0,
                        hi: 1024,
                    },
                },
            ];

            let prems = if iter0 {
                vec![Constraint::Ule {
                    a: v_rx_len,
                    b: c_1023,
                }]
            } else {
                vec![
                    Constraint::Ule { a: r10, b: c_1023 },
                    Constraint::Ule {
                        a: v_rx_len,
                        b: c_1024,
                    },
                    Constraint::Ule { a: rax, b: c_1023 },
                ]
            };
            let mut ctx = ProofCtx::new(prems);
            ctx.import_premises_and_saturate(&mut dag);

            let mut regs = [AbsByte::Const(0); 128];
            write_reg_local(&mut regs, 10, Width::W64, true, abs_word_from_node(r10));
            write_reg_local(
                &mut regs,
                REG_RDI,
                Width::W64,
                true,
                abs_word_from_node(rdi_n),
            );

            let addr = MemAddr {
                base: Some(10),
                index: Some((REG_RDI, 1)),
                disp: 0,
                rip_rel: false,
            };
            let mc = ctx
                .prove_mem_access(
                    &mut dag,
                    &regions,
                    rdata_base,
                    &rdata,
                    &regs,
                    addr,
                    0x14002_a453,
                    Width::W8,
                    false,
                )
                .expect("prove_mem_access should succeed on hoisted tcp sum");
            let sr = mc.sub_range.expect("expected narrowed MemSubRangeCert");
            assert_eq!(sr.lo, tcp_off, "unexpected sub_range.lo");
            assert_eq!(sr.hi, expected_hi, "unexpected sub_range.hi");

            let mut ovs = [TrackedMemByte {
                region_idx: 0,
                off: 0,
                val: AbsByte::Const(0),
            }; uws_x86_ct::symbolic::step::MAX_OVERRIDES];
            let mut ov_len = 0usize;
            assert!(
                write_mem_abs_exec(
                    &dag.nodes,
                    dag.num_vars,
                    &regions,
                    &region_invs,
                    &ctx.steps,
                    rdata_base,
                    &rdata,
                    &mut ovs,
                    &mut ov_len,
                    Width::W8,
                    word_from_const_u64(0x41),
                    &mc,
                ),
                "write_mem_abs_exec failed for tcp_off=0x{tcp_off:x} iter0={iter0} flip={flip_add} sub_range={sr:?}"
            );
        };
        run_case(false, false);
        run_case(true, false);
        run_case(true, true);
    }
}

#[test]
fn test_rdata_finite_or_and_signed_mullo_scaled_bounds() {
    use std::sync::Arc;
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps_rdata};

    let mut dag = SymDag::new(2);
    let v_iter = dag.var(0);
    let v_slot = dag.var(1);

    let c1 = dag.const_u64(1);
    let c2 = dag.const_u64(2);
    let c3 = dag.const_u64(3);
    let c32 = dag.const_u64(32);
    let c64 = dag.const_u64(64);
    let c127 = dag.const_u64(127);
    let c_stride = dag.const_u64(0x2ba8);
    let c_disp = dag.const_u64(0x2c04);
    let c_live_net_len = dag.const_u64(1_433_696);

    let idx4 = dag.addr_val(None, Some(v_iter), 4, 0, u64::MAX);
    let idx4_or_2 = dag.alu_val(Width::W64, AluOp::Or, idx4, c2);
    let idx4_or_3 = dag.alu_val(Width::W64, AluOp::Or, idx4, c3);
    let idx4_add_3 = dag.alu_val(Width::W64, AluOp::Add, idx4, c3);

    // First sub-test: v_iter < 32
    {
        let assumps = vec![Constraint::Ult { a: v_iter, b: c32 }];
        let mut ctx = ProofCtx::new(assumps.clone());
        ctx.set_rdata(0, Arc::new(Vec::new()));
        ctx.import_premises_and_saturate(&mut dag);

        assert!(
            ctx.prove_ule_depth(&mut dag, idx4_or_2, c127, 2).is_some(),
            "Ult(v_iter, 32) => Ule(idx4 | 2, 127)"
        );
        assert!(
            ctx.prove_ule_depth(&mut dag, idx4_or_3, c127, 2).is_some(),
            "Ult(v_iter, 32) => Ule(idx4 | 3, 127)"
        );
        assert!(
            ctx.prove_ule_depth(&mut dag, idx4_add_3, c127, 2).is_some(),
            "Ult(v_iter, 32) => Ule(idx4 + 3, 127)"
        );
        assert!(
            check_proof_steps_rdata(&dag.nodes, dag.num_vars, &assumps, &ctx.steps, 0, &[]),
            "check_proof_steps_rdata failed for v_iter < 32 cases"
        );
    }

    // Second sub-test: v_iter < 64 and v_slot <= 127
    let idx2 = dag.addr_val(None, Some(v_iter), 2, 0, u64::MAX);
    let idx2_add_1 = dag.alu_val(Width::W64, AluOp::Add, idx2, c1);
    let slot_scaled = dag.mul_lo(Width::W64, true, v_slot, c_stride);
    let slot_off = dag.alu_val(Width::W64, AluOp::Add, slot_scaled, c_disp);
    let slot_end = dag.alu_val(Width::W64, AluOp::Add, slot_off, c2);

    let assumps = vec![
        Constraint::Ult { a: v_iter, b: c64 },
        Constraint::Ule { a: v_slot, b: c127 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.set_rdata(0, Arc::new(Vec::new()));
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.prove_ule_depth(&mut dag, idx2_add_1, c127, 2).is_some(),
        "Ult(v_iter, 64) => Ule(idx2 + 1, 127)"
    );
    assert!(
        ctx.prove_ule_depth(&mut dag, slot_end, c_live_net_len, 2)
            .is_some(),
        "Ule(v_slot, 127) => Ule(MulLo(true, v_slot, 0x2ba8) + 0x2c04 + 2, 1433696)"
    );
    assert!(
        ctx.prove_no_overflow_add_depth(&mut dag, slot_off, c2, 2)
            .is_some(),
        "Ule(v_slot, 127) => NoOverflowAdd(MulLo(true, v_slot, 0x2ba8) + 0x2c04, 2)"
    );
    assert!(
        check_proof_steps_rdata(&dag.nodes, dag.num_vars, &assumps, &ctx.steps, 0, &[]),
        "check_proof_steps_rdata failed for v_iter < 64 / v_slot <= 127 cases"
    );
}

#[test]
fn test_deep_wave_succ_pred_order_unrolled_copy_loop() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    let mut dag = SymDag::new(2);
    let v_len = dag.var(0);
    let v_iter = dag.var(1);
    let c1 = dag.const_u64(1);
    let c2 = dag.const_u64(2);
    let c3 = dag.const_u64(3);
    let c1338 = dag.const_u64(1338);

    let m = dag.mul_lo(Width::W64, false, v_iter, c3);
    let neg_len = dag.unary_val(Width::W64, UnaryOp::Neg, v_len);
    let m_p2 = dag.addr_offset(m, 2);
    let m_p3 = dag.addr_offset(m, 3);
    let cmp_lhs = dag.addr_val(Some(neg_len), Some(m), 1, 2, u64::MAX);
    let zf1 = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Zf,
        cmp_lhs,
        c1,
        AbsFlagPub::Const(false),
    );
    let cc1 = dag.cond_code(
        4,
        SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Sym(zf1),
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Secret,
        },
    );
    let zf2 = dag.alu_flag(
        Width::W64,
        AluOp::Add,
        FlagId::Zf,
        neg_len,
        m_p2,
        AbsFlagPub::Const(false),
    );
    let cc2 = dag.cond_code(
        4,
        SymFlags {
            cf: AbsFlag::Secret,
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Sym(zf2),
            sf: AbsFlag::Secret,
            of: AbsFlag::Secret,
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Secret,
        },
    );
    let _keep = (c2, m_p3);

    let assumps = vec![
        Constraint::Ule { a: c1, b: v_len },
        Constraint::Ule { a: v_len, b: c1338 },
        Constraint::Ult { a: m, b: v_len },
        Constraint::FlagEq {
            flag_node: cc1,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: cc2,
            val: false,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.prove_ult(&mut dag, m_p2, c1338).is_some(),
        "expected Ult(3*v_iter + 2, 1338)"
    );
    assert!(
        ctx.prove_ule(&mut dag, m_p3, v_len).is_some(),
        "expected Ule(3*v_iter + 3, v_len)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_try_decide_flag_w32_cmp_bounded_addrval() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    let mut dag = SymDag::new(2);
    let v_hi = dag.var(0);
    let v_lo = dag.var(1);
    let c_255 = dag.const_u64(255);
    let c_8 = dag.const_u64(8);
    let c_u32_max = dag.const_u64(0xffff_ffff);
    let c_16640 = dag.const_u64(16640);
    let c_42 = dag.const_u64(42);
    let c_9 = dag.const_u64(9);

    let hi_byte = dag.alu_val(Width::W64, AluOp::And, v_hi, c_255);
    let b_hi = dag.shift_val(Width::W32, ShiftOp::Shl, hi_byte, c_8);
    let b_hi_z = dag.alu_val(Width::W64, AluOp::And, b_hi, c_u32_max);
    let b_lo = dag.alu_val(Width::W64, AluOp::And, v_lo, c_255);
    let rec_len = dag.addr_val(Some(b_hi_z), Some(b_lo), 1, 0, u64::MAX);
    let total = dag.addr_val(Some(b_hi_z), Some(b_lo), 1, 5, u64::MAX);

    let zf_node = dag.alu_flag(
        Width::W32,
        AluOp::Cmp,
        FlagId::Zf,
        total,
        c_9,
        AbsFlagPub::Const(false),
    );
    let cc_node = dag.cond_code(
        4,
        SymFlags {
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Const(false),
            af: AbsFlag::Const(false),
            zf: AbsFlag::Sym(zf_node),
            sf: AbsFlag::Const(false),
            of: AbsFlag::Const(false),
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        },
    );

    let assumps = vec![
        Constraint::Ule {
            a: rec_len,
            b: c_16640,
        },
        Constraint::Ule {
            a: c_42,
            b: rec_len,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(ctx.try_decide_flag(&mut dag, cc_node, false).is_some());
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ule_addrval_plus_disp_bounded_by_min_ite() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsBytePub, AbsFlagPub, Constraint, FlagId, check_proof_steps,
    };

    // Case 1: 2-term AddrVal matching process_rx_records @ 0x14002be04..0x14002be18.
    let mut dag1 = SymDag::new(3);
    let v0 = dag1.var(0);
    let v1 = dag1.var(1);
    let rx_len = dag1.var(2);
    let c_8 = dag1.const_u64(8);
    let c_2048 = dag1.const_u64(2048);
    let c_11171 = dag1.const_u64(11171);
    let c_16640 = dag1.const_u64(16640);

    let pack_u8 = |d: &mut SymDag, v: u16| {
        d.pack_bytes([
            AbsBytePub::SymByte {
                node: v,
                byte_idx: 0,
            },
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
            AbsBytePub::Const(0),
        ])
    };
    let b_hi_byte = pack_u8(&mut dag1, v0);
    let b_hi = dag1.shift_val(Width::W32, ShiftOp::Shl, b_hi_byte, c_8);
    let b_lo = pack_u8(&mut dag1, v1);
    let rec_len = dag1.addr_val(Some(b_hi), Some(b_lo), 1, 0, u64::MAX);
    let total_rec = dag1.addr_val(Some(b_hi), Some(b_lo), 1, 5, u64::MAX);
    let cmp_cf = dag1.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        rx_len,
        c_2048,
        AbsFlagPub::Const(false),
    );
    let min_rx = dag1.ite(AbsFlagPub::Sym(cmp_cf), rx_len, c_2048);

    let assumps1 = vec![
        Constraint::Ule {
            a: rec_len,
            b: c_16640,
        },
        Constraint::Ule {
            a: total_rec,
            b: min_rx,
        },
    ];
    let mut ctx1 = ProofCtx::new(assumps1.clone());
    ctx1.import_premises_and_saturate(&mut dag1);

    assert_eq!(ctx1.tight_const_max_of(&dag1, rec_len), Some(2043));
    assert!(
        ctx1.prove_ule_depth(&mut dag1, rec_len, c_11171, 2)
            .is_some()
    );
    assert!(check_proof_steps(
        &dag1.nodes,
        dag1.num_vars,
        &assumps1,
        &ctx1.steps
    ));

    // Case 2: single-base AddrVal matching process_rx_records @ 0x14002ae90..0x14002ae97.
    let mut dag2 = SymDag::new(2);
    let v_rec = dag2.var(0);
    let rx_len2 = dag2.var(1);
    let c2_2048 = dag2.const_u64(2048);
    let c2_11171 = dag2.const_u64(11171);
    let c2_16640 = dag2.const_u64(16640);
    let total_single = dag2.addr_val(Some(v_rec), None, 1, 5, u64::MAX);
    let cmp_cf2 = dag2.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        rx_len2,
        c2_2048,
        AbsFlagPub::Const(false),
    );
    let min_rx2 = dag2.ite(AbsFlagPub::Sym(cmp_cf2), rx_len2, c2_2048);

    let assumps2 = vec![
        Constraint::Ule {
            a: v_rec,
            b: c2_16640,
        },
        Constraint::Ule {
            a: total_single,
            b: min_rx2,
        },
    ];
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag2);

    assert_eq!(ctx2.tight_const_max_of(&dag2, v_rec), Some(2043));
    assert!(
        ctx2.prove_ule_depth(&mut dag2, v_rec, c2_11171, 2)
            .is_some()
    );
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));
}

#[test]
fn test_sub_range_relational_sub_bound_hoisted_sum_and_scalar_gap() {
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_from_node, write_reg_local};
    use uws_x86_ct::isa::model::{AluOp, MemAddr, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    // Part 1: `Sha256::update` short-copy write `self.buf[buf_len + i]` with `i < data_len < 64 - buf_len`.
    // Component maxes (`48 + 62 + 1 = 111`) would wipe `self.buf_len` at `0x60`; relational `Sub(64, buf_len)`
    // + hoisted `AddrVal(v_iter, buf_len, 1, 0)` tightens `sub_range` to `[0, 64)`.
    let mut dag = SymDag::new(4);
    let self_ptr = dag.var(0);
    let buf_len = dag.var(1);
    let data_len = dag.var(2);
    let v_iter = dag.var(3);
    let c48 = dag.const_u64(48);
    let c63 = dag.const_u64(63);
    let c64 = dag.const_u64(64);
    let c112 = dag.const_u64(112);
    let rem_space = dag.alu_val(Width::W64, AluOp::Sub, c64, buf_len);
    let rax_node = dag.alu_val(Width::W64, AluOp::Add, buf_len, self_ptr);

    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: self_ptr,
        len_node: c112,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let assumps = vec![
        Constraint::Ule { a: buf_len, b: c48 },
        Constraint::Ule {
            a: data_len,
            b: c63,
        },
        Constraint::Ult {
            a: data_len,
            b: rem_space,
        },
        Constraint::Ult {
            a: v_iter,
            b: data_len,
        },
        Constraint::NoOverflowAdd {
            a: self_ptr,
            b: c112,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(&mut regs, 0, Width::W64, true, abs_word_from_node(rax_node)); // rax = buf_len + self
    write_reg_local(&mut regs, 2, Width::W64, true, abs_word_from_node(v_iter)); // rdx = v_iter

    let mc = ctx
        .prove_mem_access(
            &mut dag,
            &regions,
            0,
            &[],
            &regs,
            MemAddr {
                base: Some(0),
                index: Some((2, 1)),
                disp: 0,
                rip_rel: false,
            },
            0x1000,
            Width::W8,
            false,
        )
        .expect("expected prove_mem_access to succeed for self.buf[buf_len + v_iter]");
    let sr = mc
        .sub_range
        .expect("expected tight sub_range preserving self.buf_len at 0x60");
    assert_eq!((sr.lo, sr.hi), (0, 64));
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // Part 2: 22-byte TLS 1.3 record overhead scalar gap (`out_len = pt_len + 22`) normalizes
    // to exact `Const(22)` and proves `Ule(22, out_len - pt_len)`.
    let mut dag2 = SymDag::new(1);
    let pt_len = dag2.var(0);
    let c22 = dag2.const_u64(22);
    let c2048 = dag2.const_u64(2048);
    let out_len = dag2.addr_offset(pt_len, 22);
    let diff = dag2.alu_val(Width::W64, AluOp::Sub, out_len, pt_len);
    let assumps2 = vec![Constraint::Ule {
        a: pt_len,
        b: c2048,
    }];
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag2);
    let (norm_diff, _) = ctx2.normalize_node(&mut dag2, diff);
    assert_eq!(dag2.eval_ground_u64(norm_diff), Some(22));
    assert!(
        ctx2.prove_ule_depth(&mut dag2, c22, diff, 2).is_some(),
        "expected Ule(22, (pt_len + 22) - pt_len) to prove"
    );
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));
}

#[test]
fn test_prove_ule_const_add_tree_and_sub_zero_norm() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlagPub, Constraint, FlagId, SymNode, check_proof_steps,
    };

    // Part 1: Deep 6-level accumulated sum `flight_pos + cv_need < 0x1c01`
    // (`build_server_handshake_flight_resumable @ 0x14003dbce`).
    let mut dag = SymDag::new(4);
    let sid_len = dag.var(0);
    let ev_cert = dag.var(1);
    let ev_r = dag.var(2);
    let ev_s = dag.var(3);
    let c28 = dag.const_u64(28);
    let c32 = dag.const_u64(32);
    let c35 = dag.const_u64(35);
    let c6226 = dag.const_u64(6226);
    let c_lim = dag.const_u64(0x1c01);

    let sh_rec_len = dag.addr_offset(sid_len, 95);
    let after_ccs = dag.addr_offset(sh_rec_len, 6);
    let r15 = dag.alu_val(Width::W64, AluOp::Add, after_ccs, c28);
    let rdi = dag.alu_val(Width::W64, AluOp::Add, r15, ev_cert);
    let rsi = dag.addr_val(Some(ev_s), Some(ev_r), 1, 0, u64::MAX);
    let sum_sr = dag.addr_val(Some(rsi), Some(rdi), 1, 0, u64::MAX);
    let rdx = dag.alu_val(Width::W64, AluOp::Add, sum_sr, c32);
    let cmp_cf = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: rdx,
        b: c_lim,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Cf,
    });

    let assumps = vec![
        Constraint::Ule { a: sid_len, b: c32 },
        Constraint::Ule {
            a: ev_cert,
            b: c6226,
        },
        Constraint::Ule { a: ev_r, b: c35 },
        Constraint::Ule { a: ev_s, b: c35 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.try_decide_flag(&mut dag, cmp_cf, true).is_some(),
        "expected deep 6-level sum rdx < 0x1c01 to decide Cf=true via prove_ule_const_add_tree"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // Part 2: `Sub(x, y)` with `y == 0` normalizes to `x` via `Sub(x, 0) == Add(x, 0) == x`
    // so `AddrVal(Sub(x, iter), -1)` matches `Sub(x, Add(iter, 1))` when `iter == 0`.
    let mut dag2 = SymDag::new(2);
    let count = dag2.var(0);
    let iter = dag2.var(1);
    let c0 = dag2.const_u64(0);
    let c1 = dag2.const_u64(1);
    let sub_ci = dag2.alu_val(Width::W64, AluOp::Sub, count, iter);
    let src_r1 = dag2.addr_offset(sub_ci, u64::MAX);
    let iter_p1 = dag2.alu_val(Width::W64, AluOp::Add, iter, c1);
    let dst_r1 = dag2.alu_val(Width::W64, AluOp::Sub, count, iter_p1);
    let assumps2 = vec![Constraint::Ule { a: iter, b: c0 }];
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag2);
    let (ns, _) = ctx2.normalize_node(&mut dag2, src_r1);
    let (nd, _) = ctx2.normalize_node(&mut dag2, dst_r1);
    assert_eq!(
        ns, nd,
        "src_r1 and dst_r1 should normalize identically when iter == 0"
    );
    assert!(ctx2.prove_eq(&mut dag2, src_r1, dst_r1).is_some());
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));
}

#[test]
fn test_prove_ule_const_add_tree_slack_direct_leaf_bound() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlagPub, Constraint, FlagId, SymNode, check_proof_steps,
    };

    // Regression for `build_server_handshake_flight_resumable @ 0x14003b9b2`:
    // `clen` has direct premise `Ule(clen, 6144)` plus an unrolled-loop exit equality
    // `Eq(clen, AddrVal(MulLo(k, 3), 3))` where `MulLo(k, 3)` has `tight_const_max_of = 6128`,
    // making `tight_const_max_of(clen) = 6131` (unprovable at depth 2). With plenty of slack
    // (`6437 < 7169`), `prove_ule_const_add_tree` must use the direct `Ule(clen, 6144)` bound
    // instead of demanding exact `Ule(clen, 6131)`.
    let mut dag = SymDag::new(5);
    let clen = dag.var(0);
    let sid_len = dag.var(1);
    let r_der = dag.var(2);
    let s_der = dag.var(3);
    let loop_k = dag.var(4);
    let c3 = dag.const_u64(3);
    let c32 = dag.const_u64(32);
    let c35 = dag.const_u64(35);
    let c2042 = dag.const_u64(2042);
    let c6144 = dag.const_u64(6144);
    let c_lim = dag.const_u64(0x1c01);

    let mul_3k = dag.intern(SymNode::MulLo {
        signed: false,
        w: Width::W64,
        a: loop_k,
        b: c3,
    });
    let exit_len = dag.addr_offset(mul_3k, 3);
    let sid_plus = dag.addr_offset(sid_len, 191);
    let s1 = dag.alu_val(Width::W64, AluOp::Add, clen, sid_plus);
    let s2 = dag.alu_val(Width::W64, AluOp::Add, s_der, s1);
    let rdx = dag.alu_val(Width::W64, AluOp::Add, r_der, s2);
    let cmp_cf = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: rdx,
        b: c_lim,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Cf,
    });

    let assumps = vec![
        Constraint::Ule { a: clen, b: c6144 },
        Constraint::Ule { a: sid_len, b: c32 },
        Constraint::Ule { a: r_der, b: c35 },
        Constraint::Ule { a: s_der, b: c35 },
        Constraint::Ule {
            a: loop_k,
            b: c2042,
        },
        Constraint::Eq {
            a: exit_len,
            b: clen,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert_eq!(ctx.tight_const_max_of(&dag, clen), Some(6129));
    assert!(
        ctx.try_decide_flag(&mut dag, cmp_cf, true).is_some(),
        "expected rdx < 0x1c01 to succeed using slack + direct Ule(clen, 6144)"
    );
    let c8104 = dag.const_u64(8104);
    let rem_cap = dag.alu_val(Width::W64, AluOp::Sub, c8104, rdx);
    assert!(
        ctx.prove_ult(&mut dag, sid_len, rem_cap).is_some(),
        "expected Ult(sid_len, Sub(8104, rdx)) to succeed via prove_ord_const_sub_add_tree"
    );
    assert!(
        ctx.prove_ule(&mut dag, sid_len, rem_cap).is_some(),
        "expected Ule(sid_len, Sub(8104, rdx)) to succeed via prove_ord_const_sub_add_tree"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ult_zero_sub_from_ne_and_ne_const_ult_pred() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    // Part 1: `Ne(buf_len, 64) ==> Ult(0, Sub(64, buf_len))` and `Ule(1, Sub(64, buf_len))`,
    // plus `Ne(Sub(64, buf_len), 1) ==> Ult(1, Sub(64, buf_len))` (`Sha256::update`).
    let mut dag1 = SymDag::new(1);
    let buf_len = dag1.var(0);
    let c0 = dag1.const_u64(0);
    let c1 = dag1.const_u64(1);
    let c64 = dag1.const_u64(64);
    let need = dag1.alu_val(Width::W64, AluOp::Sub, c64, buf_len);
    let assumps1 = vec![
        Constraint::Ne { a: buf_len, b: c64 },
        Constraint::Ne { a: need, b: c1 },
    ];
    let mut ctx1 = ProofCtx::new(assumps1.clone());
    ctx1.import_premises_and_saturate(&mut dag1);
    assert!(
        ctx1.prove_ult(&mut dag1, c0, need).is_some(),
        "expected Ult(0, 64 - buf_len) from Ne(buf_len, 64)"
    );
    assert!(
        ctx1.prove_ule(&mut dag1, c1, need).is_some(),
        "expected Ule(1, 64 - buf_len) from Ult(0, 64 - buf_len)"
    );
    assert!(
        ctx1.prove_ult(&mut dag1, c1, need).is_some(),
        "expected Ult(1, 64 - buf_len) from Ule(1, need) + Ne(need, 1)"
    );
    assert!(check_proof_steps(
        &dag1.nodes,
        dag1.num_vars,
        &assumps1,
        &ctx1.steps
    ));

    // Part 2: `Ult(x, v) && Ule(v, 9) && Ne(8, x) && Ne(7, x) && Ne(9, x + 3)`
    // derives `Ult(x, 8)`, `Ult(x, 7)`, `Ule(x, 6)` (via `Sub(7, 1) == 6`), and
    // `Ult(AddrVal(x, 3), 9)` (`encrypt_tls13_record` 3x-unrolled copy when `pt_len == 9`).
    let mut dag2 = SymDag::new(2);
    let v_len = dag2.var(0);
    let x = dag2.var(1);
    let c6 = dag2.const_u64(6);
    let c7 = dag2.const_u64(7);
    let c8 = dag2.const_u64(8);
    let c9 = dag2.const_u64(9);
    let x_p3 = dag2.addr_offset(x, 3);
    let assumps2 = vec![
        Constraint::Ule { a: v_len, b: c9 },
        Constraint::Ult { a: x, b: v_len },
        Constraint::Ne { a: c8, b: x },
        Constraint::Ne { a: c7, b: x },
        Constraint::Ne { a: c9, b: x_p3 },
    ];
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag2);
    assert!(
        ctx2.prove_ult(&mut dag2, x, c7).is_some(),
        "expected Ult(x, 7) from Ult(x, v) <= 9 and Ne(8, x), Ne(7, x)"
    );
    assert!(
        ctx2.prove_ule(&mut dag2, x, c6).is_some(),
        "expected Ule(x, 6) from Ult(x, 7) via SuccPredOrder + EvalConst"
    );
    assert!(
        ctx2.prove_ult(&mut dag2, x_p3, c9).is_some(),
        "expected Ult(x + 3, 9) from Ule(x, 6) and Ne(9, x + 3)"
    );
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));
}

#[test]
fn test_ule_addrval_disp_to_var_const_ub_decrypt_record_len() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    // `rec_len <= 65535`, `16 <= rec_len`, `record_len <= 2048`, `AddrVal(rec_len, +5) <= record_len`
    // ==> derives `rec_len <= 2043` and proves `Add(rec_len, -16) <= 10579` (and `<= 2027`).
    let mut dag = SymDag::new(2);
    let rec_len = dag.var(0);
    let record_len = dag.var(1);
    let c16 = dag.const_u64(16);
    let c65535 = dag.const_u64(65535);
    let c2048 = dag.const_u64(2048);
    let c10579 = dag.const_u64(10579);
    let c2027 = dag.const_u64(2027);
    let rec_plus_5 = dag.addr_offset(rec_len, 5);
    let neg16 = dag.const_u64(0u64.wrapping_sub(16));
    let ct_len = dag.alu_val(Width::W64, AluOp::Add, rec_len, neg16);

    let assumps = vec![
        Constraint::Ule {
            a: rec_len,
            b: c65535,
        },
        Constraint::Ule { a: c16, b: rec_len },
        Constraint::Ule {
            a: record_len,
            b: c2048,
        },
        Constraint::Ule {
            a: rec_plus_5,
            b: record_len,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert_eq!(ctx.tight_const_max_of(&dag, rec_len), Some(2043));
    assert!(ctx.prove_ule_depth(&mut dag, ct_len, c10579, 2).is_some());
    assert!(ctx.prove_ule_depth(&mut dag, ct_len, c2027, 2).is_some());
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_reverse_scan_dec_ne_max_derives_ult_and_sub_bound() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    // Reverse-scan loop in `decrypt_tls13_record`:
    // `1 <= inner_len <= 2048`, `iter <= inner_len`, `Ne(Sub(Dec(inner_len), iter), u64::MAX)`
    // ==> derives `Ult(iter, inner_len)`, `Ule(iter, Dec(inner_len))`,
    // `Ult(Sub(Dec(inner_len), iter), 2048)`, and inductive `Ule(Add(iter, 1), inner_len)`.
    let mut dag = SymDag::new(2);
    let inner_len = dag.var(0);
    let iter = dag.var(1);
    let c1 = dag.const_u64(1);
    let c2048 = dag.const_u64(2048);
    let c_max = dag.const_u64(u64::MAX);
    let dec_len = dag.unary_val(Width::W64, UnaryOp::Dec, inner_len);
    let scan_idx = dag.alu_val(Width::W64, AluOp::Sub, dec_len, iter);
    let iter_p1 = dag.alu_val(Width::W64, AluOp::Add, iter, c1);

    let assumps = vec![
        Constraint::Ule {
            a: c1,
            b: inner_len,
        },
        Constraint::Ule {
            a: inner_len,
            b: c2048,
        },
        Constraint::Ule {
            a: iter,
            b: inner_len,
        },
        Constraint::Ne {
            a: scan_idx,
            b: c_max,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.prove_ult(&mut dag, iter, inner_len).is_some(),
        "expected Ult(iter, inner_len)"
    );
    assert!(
        ctx.prove_ule(&mut dag, iter, dec_len).is_some(),
        "expected Ule(iter, Dec(inner_len))"
    );
    assert!(
        ctx.prove_ult(&mut dag, scan_idx, c2048).is_some(),
        "expected Ult(Sub(Dec(inner_len), iter), 2048)"
    );
    assert!(
        ctx.prove_ule(&mut dag, iter_p1, inner_len).is_some(),
        "expected inductive Ule(iter + 1, inner_len)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ult_add_sub_disp_and_const_fast_reject() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    // `process_rx_records @ 0x14002c8e1` rx_buf shift pattern:
    // `Ule(p + 5, sx)`, `Ult(q, sx - (p + 5))`, `Ule(sx, 2048)` ==> `Ult(p + q, 2043)`.
    let mut dag = SymDag::new(3);
    let p = dag.var(0);
    let q = dag.var(1);
    let sx = dag.var(2);
    let c5 = dag.const_u64(5);
    let c2048 = dag.const_u64(2048);
    let c2043 = dag.const_u64(2043);
    let p_plus_5 = dag.addr_offset(p, 5);
    let rem = dag.alu_val(Width::W64, AluOp::Sub, sx, p_plus_5);
    let p_plus_q = dag.alu_val(Width::W64, AluOp::Add, p, q);

    let assumps = vec![
        Constraint::Ule { a: p, b: c2048 },
        Constraint::Ule { a: p_plus_5, b: sx },
        Constraint::Ult { a: q, b: rem },
        Constraint::Ule { a: sx, b: c2048 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.prove_ult(&mut dag, p_plus_q, c2043).is_some(),
        "expected Ult(p + q, 2043) via add-sub-disp tactic"
    );
    // Normalized-constant fast-rejects: impossible ground relations fail cleanly.
    let c0 = dag.const_u64(0);
    let five_plus_zero = dag.alu_val(Width::W64, AluOp::Add, c5, c0);
    let c3 = dag.const_u64(3);
    assert!(ctx.prove_eq(&mut dag, five_plus_zero, c3).is_none());
    assert!(ctx.prove_ule(&mut dag, five_plus_zero, c3).is_none());
    assert!(ctx.prove_ult(&mut dag, five_plus_zero, c5).is_none());
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ult_psk_binder_last_byte_const_add_peel() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlagPub, Constraint, FlagId, SymNode, check_proof_steps,
    };

    // Exact `process_rx_records` PSK binder unrolled bounds-check pattern (`disp = 9..=40`):
    // `n87 = And(v0, 0xffff_ffff)`, `n88 = And(v1, 255)`, `n89 = n87 + n88 <= 16640`,
    // `total_rec = n97 = n87 + n88 + 5`, `n344 = (n287 + n335) + 6 <= n87 + n88 + 3`,
    // `n354 = Rol(W16, ...) >= 33`, `n365 = (n354 + n363) + 2 == n97`.
    // `normalize_node(n365)` produces `Add(n354, n90)` where `n90 = Add(n287, AddrVal(n335, 8))`
    // is linked via `eq_adj` to `AddrVal(n363, 2)`; `tight_const_max_of` must traverse `eq_adj`
    // at `depth - 1` so `NoOverflowAdd(n354, n90)` proves and all 32 binder bytes decide!
    let mut dag = SymDag::new(6);
    let v0 = dag.var(0);
    let v1 = dag.var(1);
    let n287 = dag.var(2);
    let n335 = dag.var(3);
    let n352 = dag.var(4);
    let n386 = dag.var(5);
    let c2 = dag.const_u64(2);
    let c6 = dag.const_u64(6);
    let c8 = dag.const_u64(8);
    let c32 = dag.const_u64(32);
    let c33 = dag.const_u64(33);
    let c255 = dag.const_u64(255);
    let c65535 = dag.const_u64(65535);
    let c16640 = dag.const_u64(16640);
    let c_u32 = dag.const_u64(0xffff_ffff);
    let n87 = dag.alu_val(Width::W64, AluOp::And, v0, c_u32);
    let n88 = dag.alu_val(Width::W64, AluOp::And, v1, c255);
    let n89 = dag.addr_val(Some(n87), Some(n88), 1, 0, u64::MAX);
    let n97 = dag.addr_val(Some(n87), Some(n88), 1, 5, u64::MAX);
    let n343 = dag.addr_val(Some(n287), Some(n335), 1, 0, u64::MAX);
    let n344 = dag.alu_val(Width::W64, AluOp::Add, n343, c6);
    let n345 = dag.addr_val(Some(n87), Some(n88), 1, 3, u64::MAX);
    let n353 = dag.alu_val(Width::W64, AluOp::And, n352, c65535);
    let n354 = dag.shift_val(Width::W16, ShiftOp::Rol, n353, c8);
    let n362 = dag.addr_offset(n335, 6);
    let n363 = dag.alu_val(Width::W64, AluOp::Add, n287, n362);
    let n364 = dag.addr_val(Some(n354), Some(n363), 1, 0, u64::MAX);
    let n365 = dag.alu_val(Width::W64, AluOp::Add, n364, c2);
    let n387 = dag.alu_val(Width::W64, AluOp::And, n386, c255);
    let n448 = dag.addr_offset(n335, 9);
    let n449 = dag.alu_val(Width::W64, AluOp::Add, n287, n448);
    let n709 = dag.addr_offset(n335, 39);
    let n710 = dag.alu_val(Width::W64, AluOp::Add, n287, n709);
    let n718 = dag.addr_offset(n335, 40);
    let n719 = dag.alu_val(Width::W64, AluOp::Add, n287, n718);

    let mk_cc = |dag: &mut SymDag, w: Width, a: u16, b: u16, cc: u8| -> u16 {
        let cf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        });
        let pf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Pf,
        });
        let zf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        });
        let sf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Sf,
        });
        let of = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Of,
        });
        dag.intern(SymNode::CondCode {
            cc,
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
        })
    };
    let f_hs_le = mk_cc(&mut dag, Width::W64, n89, c16640, 7); // ja -> false => n89 <= 16640
    let f_344_le_345 = mk_cc(&mut dag, Width::W64, n344, n345, 7); // ja -> false => n344 <= n345
    let f_354_ge_33 = mk_cc(&mut dag, Width::W16, n354, c33, 2); // jb -> false => 33 <= n354
    let f_365_eq_97 = mk_cc(&mut dag, Width::W64, n365, n97, 5); // jne -> false => n365 == n97
    let f_387_ge_32 = mk_cc(&mut dag, Width::W64, n387, c32, 2); // jb -> false => 32 <= n387
    let f_387_lt_354 = mk_cc(&mut dag, Width::W32, n354, n387, 6); // jbe -> false => n387 < n354
    let f_455_jae = mk_cc(&mut dag, Width::W64, n449, n97, 3);
    let f_456_jae = mk_cc(&mut dag, Width::W64, n344, n89, 3);
    let f_716_jae = mk_cc(&mut dag, Width::W64, n710, n97, 3);
    let f_726_jb = mk_cc(&mut dag, Width::W64, n719, n97, 2);

    let assumps = vec![
        Constraint::FlagEq {
            flag_node: f_hs_le,
            val: false,
        },
        Constraint::Ule { a: n287, b: n97 },
        Constraint::FlagEq {
            flag_node: f_344_le_345,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f_354_ge_33,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f_365_eq_97,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f_387_ge_32,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f_387_lt_354,
            val: false,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.try_decide_flag(&mut dag, f_455_jae, false).is_some(),
        "expected jae(449, 97) == false"
    );
    assert!(
        ctx.try_decide_flag(&mut dag, f_456_jae, false).is_some(),
        "expected jae(344, 89) == false (+5 shift cancel)"
    );
    assert!(
        ctx.try_decide_flag(&mut dag, f_716_jae, false).is_some(),
        "expected jae(710, 97) == false"
    );
    assert!(
        ctx.try_decide_flag(&mut dag, f_726_jb, true).is_some(),
        "expected jb(719, 97) == true"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ne_psk_ticket_unrolled_copy_bounds_checks() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlagPub, Constraint, FlagId, SymNode, check_proof_steps,
    };

    // Exact `process_rx_records` 2x-unrolled 70-byte PSK ticket copy bounds checks:
    // `Ule(n89, 16640)`, `n97 = n87 + n88 + 5`, `Ule(n287 + 78, n97)`,
    // `n419 = 2 * iter`, `Ule(n419 + 2, 70)`.
    // Check 1 (`437`): `(3 - n88 - n87) + (n287 + n419 + 8) != 8` (i.e. `n287 + n419 + 8 < n97`).
    // Check 2 (`446`): `n419 + 1 != (n87 + n88 - 3) - n287` (i.e. `n419 + 1 < 70 <= n97 - 8 - n287`).
    let mut dag = SymDag::new(4);
    let v0 = dag.var(0);
    let v1 = dag.var(1);
    let n287 = dag.var(2);
    let n418 = dag.var(3);
    let c2 = dag.const_u64(2);
    let c3 = dag.const_u64(3);
    let c8 = dag.const_u64(8);
    let c35 = dag.const_u64(35);
    let c70 = dag.const_u64(70);
    let c255 = dag.const_u64(255);
    let c16640 = dag.const_u64(16640);
    let c_u32 = dag.const_u64(0xffff_ffff);
    let n87 = dag.alu_val(Width::W64, AluOp::And, v0, c_u32);
    let n88 = dag.alu_val(Width::W64, AluOp::And, v1, c255);
    let n89 = dag.addr_val(Some(n87), Some(n88), 1, 0, u64::MAX);
    let n97 = dag.addr_val(Some(n87), Some(n88), 1, 5, u64::MAX);
    let n408 = dag.addr_offset(n287, 78);
    let n416 = dag.addr_val(Some(n87), Some(n88), 1, 0u64.wrapping_sub(3), u64::MAX);
    let n417 = dag.alu_val(Width::W64, AluOp::Sub, n416, n287);
    let n419 = dag.mul_lo(Width::W64, false, n418, c2);
    let n420 = dag.addr_offset(n419, 8);
    let n421 = dag.alu_val(Width::W64, AluOp::Add, n287, n420);
    let n426 = dag.addr_offset(n419, 2);
    let n429 = dag.alu_val(Width::W64, AluOp::Sub, c3, n88);
    let n430 = dag.alu_val(Width::W64, AluOp::Sub, n429, n87);
    let n431 = dag.addr_val(Some(n430), Some(n421), 1, 0, u64::MAX);
    let n431_iter0 = dag.addr_val(Some(n430), Some(n287), 1, 8, u64::MAX);
    let n438 = dag.addr_offset(n419, 1);
    let c1 = dag.const_u64(1);

    let mk_cc = |dag: &mut SymDag, a: u16, b: u16, cc: u8| -> u16 {
        let cf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        });
        let pf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Pf,
        });
        let zf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        });
        let sf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Sf,
        });
        let of = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Of,
        });
        dag.intern(SymNode::CondCode {
            cc,
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
        })
    };
    let f_hs_le = mk_cc(&mut dag, n89, c16640, 7);
    let f_408_le_97 = mk_cc(&mut dag, n408, n97, 7);
    let f_437_je = mk_cc(&mut dag, n431, c8, 4);
    let f_437_iter0_je = mk_cc(&mut dag, n431_iter0, c8, 4);
    let f_446_je = mk_cc(&mut dag, n438, n417, 4);
    let f_446_iter0_je = mk_cc(&mut dag, c1, n417, 4);

    let assumps = vec![
        Constraint::FlagEq {
            flag_node: f_hs_le,
            val: false,
        },
        Constraint::Ule { a: n287, b: n97 },
        Constraint::FlagEq {
            flag_node: f_408_le_97,
            val: false,
        },
        Constraint::Ult { a: n418, b: c35 },
        Constraint::Ult { a: n419, b: c70 },
        Constraint::Ule { a: n426, b: c70 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.try_decide_flag(&mut dag, f_437_iter0_je, false)
            .is_some(),
        "expected iter0 je(429, 8) == false"
    );
    assert!(
        ctx.try_decide_flag(&mut dag, f_446_iter0_je, false)
            .is_some(),
        "expected iter0 je(1, 417) == false"
    );
    assert!(
        ctx.try_decide_flag(&mut dag, f_437_je, false).is_some(),
        "expected je(431, 8) == false"
    );
    assert!(
        ctx.try_decide_flag(&mut dag, f_446_je, false).is_some(),
        "expected je(438, 417) == false"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_supported_versions_loop_bounds_and_neg_disp_load() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, MemAddr, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, MemRegionSpec, RegionDefault, RegionKind, SymNode,
        check_proof_steps,
    };

    // Exact `process_rx_records` `TLS_EXT_SUPPORTED_VERSIONS` loop (`0x14002c9cd`):
    // `338 = Add(AddrVal(287, sv_len), 5) <= ext_end <= 97 <= 2048`,
    // `346 = Add(287, 7) <= 338`, `354 = 2 * iter`, `356 = Add(287, AddrVal(354, 7)) <= 338`.
    let mut dag = SymDag::new(5);
    let r12 = dag.var(0);
    let n287 = dag.var(1);
    let sv_raw = dag.var(2);
    let n97 = dag.var(3);
    let n353 = dag.var(4); // iter
    let c1 = dag.const_u64(1);
    let c2 = dag.const_u64(2);
    let c5 = dag.const_u64(5);
    let c7 = dag.const_u64(7);
    let c255 = dag.const_u64(255);
    let c2048 = dag.const_u64(2048);
    let c11176 = dag.const_u64(11176);
    let sv_len = dag.alu_val(Width::W64, AluOp::And, sv_raw, c255);
    let n337 = dag.addr_val(Some(n287), Some(sv_len), 1, 0, u64::MAX);
    let n338 = dag.alu_val(Width::W64, AluOp::Add, n337, c5);
    let n346 = dag.alu_val(Width::W64, AluOp::Add, n287, c7);
    let n354 = dag.mul_lo(Width::W64, false, n353, c2);
    let n355 = dag.addr_offset(n354, 7);
    let n356 = dag.alu_val(Width::W64, AluOp::Add, n287, n355);

    let mk_cc = |dag: &mut SymDag, a: u16, b: u16, cc: u8| -> u16 {
        let cf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        });
        let pf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Pf,
        });
        let zf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        });
        let sf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Sf,
        });
        let of = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Of,
        });
        dag.intern(SymNode::CondCode {
            cc,
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
        })
    };
    let f_338_le_97 = mk_cc(&mut dag, n338, n97, 7);
    let f_346_le_338 = mk_cc(&mut dag, n346, n338, 7);

    let assumps = vec![
        Constraint::RegionValid {
            base: r12,
            len: c11176,
        },
        Constraint::NoOverflowAdd { a: r12, b: c11176 },
        Constraint::Ule { a: n97, b: c2048 },
        Constraint::Ule { a: n287, b: n97 },
        Constraint::FlagEq {
            flag_node: f_338_le_97,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f_346_le_338,
            val: false,
        },
        Constraint::Ule { a: n356, b: n338 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    // Test with ONLY `Ult(354 [2*iter], 338)` in header: both `-0x2(%r12, %rcx, 1)` AND
    // inductive back-edge `Ult(2*(iter + 1), 338)` must prove cleanly!
    let mut assumps2 = assumps.clone();
    assumps2.push(Constraint::Ult { a: n354, b: n338 });
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag);
    let mut regs = [uws_x86_ct::symbolic::domain::AbsByte::Secret; 128];
    write_reg_local(&mut regs, 12, Width::W64, true, abs_word_from_node(r12));
    write_reg_local(&mut regs, 1, Width::W64, true, abs_word_from_node(n356));
    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: r12,
        len_node: c11176,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let addr = MemAddr {
        base: Some(12),
        index: Some((1, 1)),
        disp: -2,
        rip_rel: false,
    };
    let mc = ctx2.prove_mem_access(
        &mut dag,
        &regions,
        0,
        &[],
        &regs,
        addr,
        0x1000,
        Width::W16,
        true,
    );
    assert!(mc.is_some(), "expected -2(%r12,%rcx,1) Movzx load to prove");
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps2,
        &ctx2.steps
    ));
    // Back-edge: `Ule(n356 + 2, n338)` ==> `Ult(2*(iter + 1), n338)`.
    let n356_p2 = dag.alu_val(Width::W64, AluOp::Add, n356, c2);
    let n353_p1 = dag.alu_val(Width::W64, AluOp::Add, n353, c1);
    let n354_p2 = dag.mul_lo(Width::W64, false, n353_p1, c2);
    let mut assumps3 = assumps2.clone();
    assumps3.push(Constraint::Ule {
        a: n356_p2,
        b: n338,
    });
    let mut ctx3 = ProofCtx::new(assumps3.clone());
    ctx3.import_premises_and_saturate(&mut dag);
    assert!(
        ctx3.prove_ult(&mut dag, n354_p2, n338).is_some(),
        "expected inductive back-edge Ult(2*(iter + 1), 338) to prove"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps3,
        &ctx3.steps
    ));
}

#[test]
fn test_ult_psk_binder_deep_nested_add_iter0() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlagPub, Constraint, FlagId, SymNode, check_proof_steps,
    };

    // Exact `process_rx_records` iter-0 PSK binder bounds checks (`0x14002cbea..0x14002cd80`):
    // `342 = Add(Add(135, Add(168, Add(229, AddrVal(330, 49)))), 6) <= AddrVal(87, 88, 3)`,
    // `364 = Add(135, Add(168, Add(229, AddrVal(330, 55))))`,
    // `366 = Add(AddrVal(352 [binders_len >= 33], 364, 0), 2) == 97 [AddrVal(87, 88, 5)]`,
    // and binder bytes `Add(135, Add(168, Add(229, AddrVal(330, 55 + d)))) < 97` (`d = 3..=34`)
    // plus `342 < 89 [AddrVal(87, 88, 0)]`.
    let mut dag = SymDag::new(8);
    let n87 = dag.var(0);
    let n88 = dag.var(1);
    let n135 = dag.var(2);
    let n168 = dag.var(3);
    let n229 = dag.var(4);
    let v_hi = dag.var(5);
    let v_lo = dag.var(6);
    let v_bl = dag.var(7);

    let c2 = dag.const_u64(2);
    let c6 = dag.const_u64(6);
    let c8 = dag.const_u64(8);
    let c33 = dag.const_u64(33);
    let c255 = dag.const_u64(255);
    let c65535 = dag.const_u64(65535);
    let c16640 = dag.const_u64(16640);
    let mask32 = dag.const_u64(0xffff_ffff);

    let n89 = dag.addr_val(Some(n87), Some(n88), 1, 0, u64::MAX);
    let n97 = dag.addr_val(Some(n87), Some(n88), 1, 5, u64::MAX);
    let n343 = dag.addr_val(Some(n87), Some(n88), 1, 3, u64::MAX);

    // Unbounded W64 `Or` for `ids_len` (`330`), matching LLVM lowering.
    let hi_b = dag.alu_val(Width::W64, AluOp::And, v_hi, c255);
    let hi_s = dag.shift_val(Width::W32, ShiftOp::Shl, hi_b, c8);
    let hi_z = dag.alu_val(Width::W64, AluOp::And, hi_s, mask32);
    let lo_b = dag.alu_val(Width::W64, AluOp::And, v_lo, c255);
    let n330 = dag.alu_val(Width::W64, AluOp::Or, lo_b, hi_z);

    let bl_m = dag.alu_val(Width::W64, AluOp::And, v_bl, c65535);
    let n352 = dag.shift_val(Width::W16, ShiftOp::Rol, bl_m, c8);

    let n338 = dag.addr_offset(n330, 49);
    let n339 = dag.alu_val(Width::W64, AluOp::Add, n229, n338);
    let n340 = dag.alu_val(Width::W64, AluOp::Add, n168, n339);
    let n341 = dag.alu_val(Width::W64, AluOp::Add, n135, n340);
    let n342 = dag.alu_val(Width::W64, AluOp::Add, n341, c6);

    let n361 = dag.addr_offset(n330, 55);
    let n362 = dag.alu_val(Width::W64, AluOp::Add, n229, n361);
    let n363 = dag.alu_val(Width::W64, AluOp::Add, n168, n362);
    let n364 = dag.alu_val(Width::W64, AluOp::Add, n135, n363);
    let n365 = dag.addr_val(Some(n352), Some(n364), 1, 0, u64::MAX);
    let n366 = dag.alu_val(Width::W64, AluOp::Add, n365, c2);

    let mk_cc = |dag: &mut SymDag, w: Width, a: u16, b: u16, cc: u8| -> u16 {
        let cf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        });
        let pf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Pf,
        });
        let zf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        });
        let sf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Sf,
        });
        let of = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Of,
        });
        dag.intern(SymNode::CondCode {
            cc,
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
        })
    };

    let f96 = mk_cc(&mut dag, Width::W64, n89, c16640, 7); // 89 <= 16640
    let f349 = mk_cc(&mut dag, Width::W64, n342, n343, 7); // 342 <= 343
    let f359 = mk_cc(&mut dag, Width::W16, n352, c33, 2); // 352 >= 33
    let f372 = mk_cc(&mut dag, Width::W64, n366, n97, 5); // 366 == 97

    let assumps = vec![
        Constraint::Ule { a: n87, b: c16640 },
        Constraint::Ule { a: n88, b: c255 },
        Constraint::FlagEq {
            flag_node: f96,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f349,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f359,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f372,
            val: false,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    for d in [3u64, 4, 6, 34] {
        let a0 = dag.addr_offset(n330, 55 + d);
        let a1 = dag.alu_val(Width::W64, AluOp::Add, n229, a0);
        let a2 = dag.alu_val(Width::W64, AluOp::Add, n168, a1);
        let a3 = dag.alu_val(Width::W64, AluOp::Add, n135, a2);
        let f_jae = mk_cc(&mut dag, Width::W64, a3, n97, 3);
        assert!(
            ctx.try_decide_flag(&mut dag, f_jae, false).is_some(),
            "expected deep nested Add(135, Add(168, Add(229, AddrVal(330, {})))) < 97 to decide jae==false",
            55 + d
        );
    }
    let f_342_89 = mk_cc(&mut dag, Width::W64, n342, n89, 3);
    assert!(
        ctx.try_decide_flag(&mut dag, f_342_89, false).is_some(),
        "expected 342 < 89 to decide jae==false via +5 shift"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ne_psk_ticket_unrolled_copy_deep_add_iter0() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlagPub, Constraint, FlagId, SymNode, check_proof_steps,
    };

    // Exact `process_rx_records` iter-0 2x-unrolled ticket copy bounds check (`0x14002cbc6`):
    // `411 = Add(135, Add(168, AddrVal(229, 127))) <= 97 [AddrVal(87, 88, 5)]`,
    // `247 = Add(135, Add(168, AddrVal(229, 49)))`,
    // `419 = AddrVal(87, 88, -3)`, `420 = Sub(419, 247)`,
    // `422 = 2 * iter`, `Ule(AddrVal(422, 2), 70)`, `447 = AddrVal(422, 1)`.
    // Prove `je(447, 420) == false` (`447 != 420`) with `168` bounded only via `Ule(168, Add(188, 2))`!
    let mut dag = SymDag::new(8);
    let n87 = dag.var(0);
    let n88 = dag.var(1);
    let v135 = dag.var(2);
    let v_cs_hi = dag.var(3);
    let v_cs_lo = dag.var(4);
    let v229 = dag.var(5);
    let n188 = dag.var(6);
    let n421 = dag.var(7);

    let c2 = dag.const_u64(2);
    let c8 = dag.const_u64(8);
    let c35 = dag.const_u64(35);
    let c70 = dag.const_u64(70);
    let c255 = dag.const_u64(255);
    let c16640 = dag.const_u64(16640);
    let mask32 = dag.const_u64(0xffff_ffff);

    let n89 = dag.addr_val(Some(n87), Some(n88), 1, 0, u64::MAX);
    let n97 = dag.addr_val(Some(n87), Some(n88), 1, 5, u64::MAX);
    let n419 = dag.addr_val(Some(n87), Some(n88), 1, 0u64.wrapping_sub(3), u64::MAX);

    let n135 = dag.alu_val(Width::W64, AluOp::And, v135, c255);
    let cs_hi = dag.alu_val(Width::W64, AluOp::And, v_cs_hi, c255);
    let cs_sh = dag.shift_val(Width::W32, ShiftOp::Shl, cs_hi, c8);
    let cs_z = dag.alu_val(Width::W64, AluOp::And, cs_sh, mask32);
    let cs_lo = dag.alu_val(Width::W64, AluOp::And, v_cs_lo, c255);
    let n168 = dag.alu_val(Width::W64, AluOp::Or, cs_z, cs_lo);
    let n229 = dag.alu_val(Width::W64, AluOp::And, v229, c255);

    let n208 = dag.alu_val(Width::W64, AluOp::Add, n188, c2);
    let n245 = dag.addr_offset(n229, 49);
    let n246 = dag.alu_val(Width::W64, AluOp::Add, n168, n245);
    let n247 = dag.alu_val(Width::W64, AluOp::Add, n135, n246);

    let n409 = dag.addr_offset(n229, 127);
    let n410 = dag.alu_val(Width::W64, AluOp::Add, n168, n409);
    let n411 = dag.alu_val(Width::W64, AluOp::Add, n135, n410);

    let n420 = dag.alu_val(Width::W64, AluOp::Sub, n419, n247);
    let n422 = dag.mul_lo(Width::W64, false, n421, c2);
    let n432 = dag.addr_offset(n422, 2);
    let n447 = dag.addr_offset(n422, 1);

    let mk_cc = |dag: &mut SymDag, a: u16, b: u16, cc: u8| -> u16 {
        let cf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        });
        let pf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Pf,
        });
        let zf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        });
        let sf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Sf,
        });
        let of = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Of,
        });
        dag.intern(SymNode::CondCode {
            cc,
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
        })
    };

    let f96 = mk_cc(&mut dag, n89, c16640, 7); // 89 <= 16640
    let f214 = mk_cc(&mut dag, n208, n168, 3); // 168 <= 188 + 2
    let f417 = mk_cc(&mut dag, n411, n97, 7); // 411 <= 97
    let f455 = mk_cc(&mut dag, n447, n420, 4); // je(447, 420)

    let assumps = vec![
        Constraint::Ule { a: n87, b: c16640 },
        Constraint::Ule { a: n88, b: c255 },
        Constraint::FlagEq {
            flag_node: f96,
            val: false,
        },
        Constraint::Ult { a: n188, b: n97 },
        Constraint::FlagEq {
            flag_node: f214,
            val: true,
        },
        Constraint::FlagEq {
            flag_node: f417,
            val: false,
        },
        Constraint::Ult { a: n421, b: c35 },
        Constraint::Ult { a: n422, b: c70 },
        Constraint::Ule { a: n432, b: c70 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.try_decide_flag(&mut dag, f455, false).is_some(),
        "expected je(447, 420) == false on iter-0 deep nested Add chain"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_supported_versions_iter0_deep_nested_add() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, MemAddr, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, MemRegionSpec, RegionDefault, RegionKind, SymNode,
        check_proof_steps,
    };

    // Exact `process_rx_records` iter-0 `TLS_EXT_SUPPORTED_VERSIONS` loop (`0x14002c9cd`):
    // `355 = Add(135, Add(168, Add(229, AddrVal(2*iter, 56)))) <= 336 <= 97 <= 2048`.
    // Verify BOTH `-2(%r12, %rcx, 1)` Movzx load AND back-edge `Ult(2*(iter+1), 336)`!
    let mut dag = SymDag::new(10);
    let r12 = dag.var(0);
    let v135 = dag.var(1);
    let v_cs_hi = dag.var(2);
    let v_cs_lo = dag.var(3);
    let v229 = dag.var(4);
    let n188 = dag.var(5);
    let n97 = dag.var(6);
    let v_sv = dag.var(7);
    let iter = dag.var(8);

    let c0 = dag.const_u64(0);
    let c1 = dag.const_u64(1);
    let c2 = dag.const_u64(2);
    let c8 = dag.const_u64(8);
    let c255 = dag.const_u64(255);
    let c2048 = dag.const_u64(2048);
    let c11176 = dag.const_u64(11176);
    let mask32 = dag.const_u64(0xffff_ffff);

    let n135 = dag.alu_val(Width::W64, AluOp::And, v135, c255);
    let cs_hi = dag.alu_val(Width::W64, AluOp::And, v_cs_hi, c255);
    let cs_sh = dag.shift_val(Width::W32, ShiftOp::Shl, cs_hi, c8);
    let cs_z = dag.alu_val(Width::W64, AluOp::And, cs_sh, mask32);
    let cs_lo = dag.alu_val(Width::W64, AluOp::And, v_cs_lo, c255);
    let n168 = dag.alu_val(Width::W64, AluOp::Or, cs_z, cs_lo);
    let n229 = dag.alu_val(Width::W64, AluOp::And, v229, c255);
    let sv_len = dag.alu_val(Width::W64, AluOp::And, v_sv, c255);
    let n208 = dag.alu_val(Width::W64, AluOp::Add, n188, c2);

    let n336_a = dag.addr_val(Some(n229), Some(sv_len), 1, 54, u64::MAX);
    let n336_b = dag.alu_val(Width::W64, AluOp::Add, n168, n336_a);
    let n336 = dag.alu_val(Width::W64, AluOp::Add, n135, n336_b);

    let vpos0_a = dag.addr_offset(n229, 56);
    let vpos0_b = dag.alu_val(Width::W64, AluOp::Add, n168, vpos0_a);
    let vpos0 = dag.alu_val(Width::W64, AluOp::Add, n135, vpos0_b);

    let n352 = dag.mul_lo(Width::W64, false, iter, c2);
    // Real normalized form from Run 31: `AddrVal(229, 352, disp: 56)` inside `Add(135, Add(168, ...))`!
    let n354a = dag.addr_val(Some(n229), Some(n352), 1, 56, u64::MAX);
    let n354 = dag.alu_val(Width::W64, AluOp::Add, n168, n354a);
    let n355 = dag.alu_val(Width::W64, AluOp::Add, n135, n354);

    let mk_cc = |dag: &mut SymDag, a: u16, b: u16, cc: u8| -> u16 {
        let cf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        });
        let pf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Pf,
        });
        let zf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        });
        let sf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Sf,
        });
        let of = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Of,
        });
        dag.intern(SymNode::CondCode {
            cc,
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
        })
    };
    let f214 = mk_cc(&mut dag, n208, n168, 3); // 168 <= 188 + 2
    let f342 = mk_cc(&mut dag, n336, n97, 7); // 336 <= 97
    let f350 = mk_cc(&mut dag, vpos0, n336, 7); // vpos0 <= 336

    let base_assumps = vec![
        Constraint::RegionValid {
            base: r12,
            len: c11176,
        },
        Constraint::NoOverflowAdd { a: r12, b: c11176 },
        Constraint::Ule { a: n97, b: c2048 },
        Constraint::Ult { a: n188, b: n97 },
        Constraint::FlagEq {
            flag_node: f214,
            val: true,
        },
        Constraint::FlagEq {
            flag_node: f342,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f350,
            val: false,
        },
    ];
    let mut snap_ctx = ProofCtx::new(base_assumps.clone());
    snap_ctx.import_premises_and_saturate(&mut dag);
    assert!(
        snap_ctx.prove_ult(&mut dag, c0, n336).is_some(),
        "expected snap_ctx to prove 0 < 336"
    );
    assert!(
        snap_ctx.prove_ult(&mut dag, c2, n336).is_some(),
        "expected snap_ctx to prove 2 < 336"
    );

    let mut assumps = base_assumps;
    assumps.push(Constraint::Ule { a: n355, b: n336 });
    assumps.push(Constraint::Ult { a: n352, b: n336 });
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let mut regs = [uws_x86_ct::symbolic::domain::AbsByte::Secret; 128];
    write_reg_local(&mut regs, 12, Width::W64, true, abs_word_from_node(r12));
    write_reg_local(&mut regs, 1, Width::W64, true, abs_word_from_node(n355));
    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: r12,
        len_node: c11176,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let addr = MemAddr {
        base: Some(12),
        index: Some((1, 1)),
        disp: -2,
        rip_rel: false,
    };
    assert!(
        ctx.prove_mem_access(
            &mut dag,
            &regions,
            0,
            &[],
            &regs,
            addr,
            0x1000,
            Width::W16,
            true
        )
        .is_some(),
        "expected iter-0 -2(%r12,%rcx,1) Movzx load to prove"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    let n355_p2 = dag.alu_val(Width::W64, AluOp::Add, n355, c2);
    let iter_p1 = dag.alu_val(Width::W64, AluOp::Add, iter, c1);
    let n352_p2 = dag.mul_lo(Width::W64, false, iter_p1, c2);
    let mut assumps2 = assumps.clone();
    assumps2.push(Constraint::Ule {
        a: n355_p2,
        b: n336,
    });
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag);
    assert!(
        ctx2.prove_ult(&mut dag, n352_p2, n336).is_some(),
        "expected iter-0 back-edge Ult(2*(iter+1), 336) to prove"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps2,
        &ctx2.steps
    ));
}

#[test]
fn test_psk_ticket_unrolled_copy_disp1_load() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, MemAddr, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, MemRegionSpec, RegionDefault, RegionKind, SymNode,
        check_proof_steps,
    };

    // Exact `process_rx_records` `0x14002cbb9` + `0x14002cbcf` loads after the `CipherSuites`
    // 32-bit `cmp %eax, %edx`:
    // `168 = Or(W64, And(Shl(W32, cs_hi, 8), 0xffff_ffff), cs_lo)` (no `And` mask on `Or`!)
    // `245 = Add(168, Add(135, AddrVal(227, 49)))`
    // `Ule(AddrVal(245, 78), 97)`, `Ule(97, 2048)`, `len = 11176`,
    // `424 = Add(245, 8)`.
    // Prove BOTH `(%r12, %rcx, 1)` (`disp=0`) and `0x1(%r12, %rcx, 1)` (`disp=1`)!
    let mut dag = SymDag::new(6);
    let r12 = dag.var(0);
    let v135 = dag.var(1);
    let v_cs_hi = dag.var(2);
    let v_cs_lo = dag.var(3);
    let v227 = dag.var(4);
    let n97 = dag.var(5);

    let c8 = dag.const_u64(8);
    let c255 = dag.const_u64(255);
    let c2048 = dag.const_u64(2048);
    let c11176 = dag.const_u64(11176);
    let mask32 = dag.const_u64(0xffff_ffff);

    let n135 = dag.alu_val(Width::W64, AluOp::And, v135, c255);
    let cs_hi = dag.alu_val(Width::W64, AluOp::And, v_cs_hi, c255);
    let cs_sh = dag.shift_val(Width::W32, ShiftOp::Shl, cs_hi, c8);
    let cs_z = dag.alu_val(Width::W64, AluOp::And, cs_sh, mask32);
    let cs_lo = dag.alu_val(Width::W64, AluOp::And, v_cs_lo, c255);
    let n168 = dag.alu_val(Width::W64, AluOp::Or, cs_z, cs_lo);
    let n227 = dag.alu_val(Width::W64, AluOp::And, v227, c255);

    let n243 = dag.addr_offset(n227, 49);
    let n244 = dag.alu_val(Width::W64, AluOp::Add, n135, n243);
    let n245 = dag.alu_val(Width::W64, AluOp::Add, n168, n244);
    let n424 = dag.alu_val(Width::W64, AluOp::Add, n245, c8);

    let n_pos_cs = dag.addr_offset(n135, 43);
    let n_rem = dag.alu_val(Width::W64, AluOp::Sub, n97, n_pos_cs);
    let n_rdx_p78 = dag.addr_offset(n245, 78);

    let mk_cc = |dag: &mut SymDag, w: Width, a: u16, b: u16, cc: u8| -> u16 {
        let cf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        });
        let pf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Pf,
        });
        let zf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Zf,
        });
        let sf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Sf,
        });
        let of = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Of,
        });
        dag.intern(SymNode::CondCode {
            cc,
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
        })
    };

    // 32-bit `cmp %eax, %edx; ja` NOT taken (`168 <= n_rem` at W32) + `pos + 78 <= n97` at W64
    let f_cs = mk_cc(&mut dag, Width::W32, n168, n_rem, 7);
    let f_p245 = mk_cc(&mut dag, Width::W64, n245, n97, 7);
    let f_p78 = mk_cc(&mut dag, Width::W64, n_rdx_p78, n97, 7);

    let assumps = vec![
        Constraint::RegionValid {
            base: r12,
            len: c11176,
        },
        Constraint::NoOverflowAdd { a: r12, b: c11176 },
        Constraint::Ule { a: n97, b: c2048 },
        Constraint::Ule {
            a: n_pos_cs,
            b: n97,
        },
        Constraint::FlagEq {
            flag_node: f_cs,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f_p245,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f_p78,
            val: false,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let mut regs = [uws_x86_ct::symbolic::domain::AbsByte::Secret; 128];
    write_reg_local(&mut regs, 12, Width::W64, true, abs_word_from_node(r12));
    write_reg_local(&mut regs, 1, Width::W64, true, abs_word_from_node(n424));
    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: r12,
        len_node: c11176,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    let addr0 = MemAddr {
        base: Some(12),
        index: Some((1, 1)),
        disp: 0,
        rip_rel: false,
    };
    let addr1 = MemAddr {
        base: Some(12),
        index: Some((1, 1)),
        disp: 1,
        rip_rel: false,
    };
    assert!(
        ctx.prove_mem_access(
            &mut dag,
            &regions,
            0,
            &[],
            &regs,
            addr0,
            0x1000,
            Width::W8,
            true
        )
        .is_some(),
        "expected (%r12,%rcx,1) disp=0 load to prove"
    );
    assert!(
        ctx.prove_mem_access(
            &mut dag,
            &regions,
            0,
            &[],
            &regs,
            addr1,
            0x1000,
            Width::W8,
            true
        )
        .is_some(),
        "expected 0x1(%r12,%rcx,1) disp=1 load to prove"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // Widened ticket-copy loop (`0x14002cbc9: je 0x14002d6f3`):
    // `408 = Add(168, Add(135, AddrVal(227, 127))) <= 97` (where `97 = AddrVal(87, 88, 5)`),
    // `245 = Add(168, Add(135, AddrVal(227, 49))) <= 97`, `168` unbounded `Or(W64)`,
    // `416 = AddrVal(87, 88, -3)`, `417 = Sub(416, 245)`, `419 = 2*iter`, `Ule(419 + 2, 70)`,
    // `443 = 419 + 1`. Prove `je(443, 417) == false` AND widened `%rcx = Add(245, AddrVal(419, 8))`
    // loads at disp=0 and disp=1!
    let mut dag2 = SymDag::new(8);
    let r12_2 = dag2.var(0);
    let n87 = dag2.var(1);
    let n88 = dag2.var(2);
    let v135_2 = dag2.var(3);
    let v_hi2 = dag2.var(4);
    let v_lo2 = dag2.var(5);
    let v227_2 = dag2.var(6);
    let n418 = dag2.var(7);
    let c2_2 = dag2.const_u64(2);
    let c8_2 = dag2.const_u64(8);
    let c70_2 = dag2.const_u64(70);
    let c255_2 = dag2.const_u64(255);
    let c2048_2 = dag2.const_u64(2048);
    let c11176_2 = dag2.const_u64(11176);
    let mask32_2 = dag2.const_u64(0xffff_ffff);
    let n89_2 = dag2.addr_val(Some(n87), Some(n88), 1, 0, u64::MAX);
    let n97_2 = dag2.addr_val(Some(n87), Some(n88), 1, 5, u64::MAX);
    let n416_2 = dag2.addr_val(Some(n87), Some(n88), 1, 0u64.wrapping_sub(3), u64::MAX);
    let n135_2 = dag2.alu_val(Width::W64, AluOp::And, v135_2, c255_2);
    let hi2 = dag2.alu_val(Width::W64, AluOp::And, v_hi2, c255_2);
    let sh2 = dag2.shift_val(Width::W32, ShiftOp::Shl, hi2, c8_2);
    let z2 = dag2.alu_val(Width::W64, AluOp::And, sh2, mask32_2);
    let lo2 = dag2.alu_val(Width::W64, AluOp::And, v_lo2, c255_2);
    let n168_2 = dag2.alu_val(Width::W64, AluOp::Or, z2, lo2);
    let n227_2 = dag2.alu_val(Width::W64, AluOp::And, v227_2, c255_2);
    let n243_2 = dag2.addr_offset(n227_2, 49);
    let n244_2 = dag2.alu_val(Width::W64, AluOp::Add, n135_2, n243_2);
    let n245_2 = dag2.alu_val(Width::W64, AluOp::Add, n168_2, n244_2);
    let n406_2 = dag2.addr_offset(n227_2, 127);
    let n407_2 = dag2.alu_val(Width::W64, AluOp::Add, n135_2, n406_2);
    let n408_2 = dag2.alu_val(Width::W64, AluOp::Add, n168_2, n407_2);
    let n417_2 = dag2.alu_val(Width::W64, AluOp::Sub, n416_2, n245_2);
    let n419_2 = dag2.mul_lo(Width::W64, false, n418, c2_2);
    let n428_2 = dag2.addr_offset(n419_2, 2);
    let n443_2 = dag2.addr_offset(n419_2, 1);
    let n420_2 = dag2.addr_offset(n419_2, 8);
    let n421_2 = dag2.alu_val(Width::W64, AluOp::Add, n245_2, n420_2);
    let f245_2 = mk_cc(&mut dag2, Width::W64, n245_2, n97_2, 7);
    let f414_2 = mk_cc(&mut dag2, Width::W64, n408_2, n97_2, 7);
    let f451_2 = mk_cc(&mut dag2, Width::W64, n443_2, n417_2, 4);
    let assumps2 = vec![
        Constraint::RegionValid {
            base: r12_2,
            len: c11176_2,
        },
        Constraint::NoOverflowAdd {
            a: r12_2,
            b: c11176_2,
        },
        Constraint::Ule { a: n87, b: c2048_2 },
        Constraint::Ule { a: n88, b: c255_2 },
        Constraint::Ule {
            a: n89_2,
            b: c2048_2,
        },
        Constraint::FlagEq {
            flag_node: f245_2,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f414_2,
            val: false,
        },
        Constraint::Ult {
            a: n419_2,
            b: c70_2,
        },
        Constraint::Ule {
            a: n428_2,
            b: c70_2,
        },
    ];
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag2);
    // Also test `0x14002cbb3: je(AddrVal(Sub(Sub(3, 88), 87), norm(n421_2), 0), 8) == false`:
    let c3_2 = dag2.const_u64(3);
    let n429_2 = dag2.alu_val(Width::W64, AluOp::Sub, c3_2, n88);
    let n430_2 = dag2.alu_val(Width::W64, AluOp::Sub, n429_2, n87);
    let (n435_2, _) = ctx2.normalize_node(&mut dag2, n421_2);
    let n436_2 = dag2.addr_val(Some(n430_2), Some(n435_2), 1, 0, u64::MAX);
    let f443_2 = mk_cc(&mut dag2, Width::W64, n436_2, c8_2, 4);
    assert!(
        ctx2.try_decide_flag(&mut dag2, f443_2, false).is_some(),
        "expected widened je(436, 8) == false via un-flattened eq_adj alias 421"
    );
    assert!(
        ctx2.try_decide_flag(&mut dag2, f451_2, false).is_some(),
        "expected widened je(443, 417) == false without bounding 168"
    );
    let mut regs2 = [uws_x86_ct::symbolic::domain::AbsByte::Secret; 128];
    write_reg_local(&mut regs2, 12, Width::W64, true, abs_word_from_node(r12_2));
    write_reg_local(&mut regs2, 1, Width::W64, true, abs_word_from_node(n421_2));
    let regions2 = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: r12_2,
        len_node: c11176_2,
        default_class: RegionDefault::Secret,
        is_sink: false,
        is_dma: false,
    }];
    assert!(
        ctx2.prove_mem_access(
            &mut dag2,
            &regions2,
            0,
            &[],
            &regs2,
            addr0,
            0x1000,
            Width::W8,
            true
        )
        .is_some(),
        "expected widened disp=0 ticket load to prove"
    );
    assert!(
        ctx2.prove_mem_access(
            &mut dag2,
            &regions2,
            0,
            &[],
            &regs2,
            addr1,
            0x1000,
            Width::W8,
            true
        )
        .is_some(),
        "expected widened disp=1 ticket load to prove"
    );
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));

    // Also test `0x14002c9cd`: `-2(%r12, %rcx, 1)` W16 load with unbounded `168` (`Or(W64)`),
    // `245 <= 97 <= 2048`, and `%rcx = Add(245, Const(7))` (iter-0) + `%rcx = Add(245, AddrVal(419, 7))` (widened).
    let c7_2 = dag2.const_u64(7);
    let n341_iter0 = dag2.alu_val(Width::W64, AluOp::Add, n245_2, c7_2);
    let n419_p7 = dag2.addr_offset(n419_2, 7);
    let n341_wide = dag2.alu_val(Width::W64, AluOp::Add, n245_2, n419_p7);
    let addr_m2 = MemAddr {
        base: Some(12),
        index: Some((1, 1)),
        disp: -2,
        rip_rel: false,
    };
    for (label, rcx_n) in [("iter0", n341_iter0), ("wide", n341_wide)] {
        let mut regs_sv = [uws_x86_ct::symbolic::domain::AbsByte::Secret; 128];
        write_reg_local(
            &mut regs_sv,
            12,
            Width::W64,
            true,
            abs_word_from_node(r12_2),
        );
        write_reg_local(&mut regs_sv, 1, Width::W64, true, abs_word_from_node(rcx_n));
        assert!(
            ctx2.prove_mem_access(
                &mut dag2,
                &regions2,
                0,
                &[],
                &regs_sv,
                addr_m2,
                0x1000,
                Width::W16,
                true
            )
            .is_some(),
            "expected {label} -2(%r12,%rcx,1) W16 load to prove with unbounded 168"
        );
    }
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));
}

#[test]
fn test_ule_const_le_add_rhs_lower_bound() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    // Regression for `build_self_signed_p256_cert_der` cert length (`Add(sig_len, tbs_len)`):
    // when `1 <= y` (RHS) and `x <= 72, y <= 400`, `prove_ule(1, Add(x, y))` must succeed via `y`
    // even when `x` has no positive lower bound.
    let mut dag = SymDag::new(2);
    let x = dag.var(0);
    let y = dag.var(1);
    let c1 = dag.const_u64(1);
    let c54 = dag.const_u64(54);
    let c72 = dag.const_u64(72);
    let c400 = dag.const_u64(400);
    let sum = dag.alu_val(Width::W64, AluOp::Add, x, y);

    let assumps = vec![
        Constraint::Ule { a: x, b: c72 },
        Constraint::Ule { a: c54, b: y },
        Constraint::Ule { a: y, b: c400 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ule(&mut dag, c1, sum).is_some(),
        "expected Ule(1, Add(x, y)) to prove via RHS lower bound 54 <= y"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ule_add_sub_wrap_le_const_and_memset_rem() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, SymNode, check_proof_steps,
    };

    // Exact `tls_handle_slot @ 0x140030fd0 -> memset` DAG:
    //   rsi   = min(rax, 0x400)                (Ite via cmovb)
    //   r8    = min(r15, rsi)                  (Ite via cmovb)
    //   off   = Sub(AddrVal(rsi, 0x800), r8)   (<= 0xc00 = 3072)
    //   count = Add(Sub(r8, rsi), 0x400)       (wrapping diff + 0x400 <= 0x400)
    //   cl1   = Sub(Const(11176), off)
    //   cl2   = Sub(Var(conn_len), off) with `11176 <= conn_len`
    let mk_min64 = |dag: &mut SymDag, x: u16, y: u16| -> u16 {
        let cf = dag.intern(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a: x,
            b: y,
            cf_in: AbsFlagPub::Const(false),
            which: FlagId::Cf,
        });
        let cc = dag.cond_code(
            0x2,
            SymFlags {
                cf: AbsFlag::Sym(cf),
                pf: AbsFlag::Secret,
                af: AbsFlag::Secret,
                zf: AbsFlag::Secret,
                sf: AbsFlag::Secret,
                of: AbsFlag::Secret,
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Secret,
            },
        );
        dag.ite(AbsFlagPub::Sym(cc), x, y)
    };

    let mut dag = SymDag::new(3);
    let rax = dag.var(0);
    let r15 = dag.var(1);
    let conn_len = dag.var(2);
    let c400 = dag.const_u64(0x400);
    let c11176 = dag.const_u64(11176);

    let rsi = mk_min64(&mut dag, rax, c400);
    let r8 = mk_min64(&mut dag, r15, rsi);
    let rsi_p800 = dag.addr_offset(rsi, 0x800);
    let off = dag.alu_val(Width::W64, AluOp::Sub, rsi_p800, r8);
    let r8_sub_rsi = dag.alu_val(Width::W64, AluOp::Sub, r8, rsi);
    let count = dag.alu_val(Width::W64, AluOp::Add, r8_sub_rsi, c400);
    let count_addr = dag.addr_offset(r8_sub_rsi, 0x400);
    let cl_const = dag.alu_val(Width::W64, AluOp::Sub, c11176, off);
    let cl_var = dag.alu_val(Width::W64, AluOp::Sub, conn_len, off);

    let assumps = vec![Constraint::Ule {
        a: c11176,
        b: conn_len,
    }];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert_eq!(ctx.tight_const_max_of(&dag, count), Some(0x400));
    assert_eq!(ctx.tight_const_max_of(&dag, count_addr), Some(0x400));
    assert!(
        ctx.prove_ule(&mut dag, count, c400).is_some(),
        "expected Ule(Add(Sub(r8, rsi), 0x400), 0x400)"
    );
    assert!(
        ctx.prove_ule(&mut dag, count_addr, c400).is_some(),
        "expected Ule(AddrVal(Sub(r8, rsi), 0x400), 0x400)"
    );
    assert!(
        ctx.prove_ule(&mut dag, count, cl_const).is_some(),
        "expected Ule(count, Sub(11176, Sub(AddrVal(rsi, 0x800), r8)))"
    );
    assert!(
        ctx.prove_ule(&mut dag, count, cl_var).is_some(),
        "expected Ule(count, Sub(conn_len, Sub(AddrVal(rsi, 0x800), r8)))"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_saturate_ule_ne_ladder_single_wave() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    // Regression for 32-step unrolled `session_id` ladder in `build_server_handshake`:
    // `x <= 32` plus `x != 0, x != 1, ..., x != 31` must collapse to `Eq(32, x)` in one
    // saturation wave via `Ule(k, x) && Ne(x, k) ==> Ult(k, x) ==> Ule(k + 1, x)`.
    let mut dag = SymDag::new(1);
    let x = dag.var(0);
    let c32 = dag.const_u64(32);
    let mut assumps = vec![Constraint::Ule { a: x, b: c32 }];
    for k in 0..32u64 {
        let ck = dag.const_u64(k);
        assumps.push(Constraint::Ne { a: x, b: ck });
    }
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_eq(&mut dag, x, c32).is_some(),
        "expected x == 32 from x <= 32 and x != 0..31"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_prove_ule_pack_bytes_zext_mask_bound() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::symbolic::domain::{AbsBytePub, check_proof_steps};

    // Regression for `tls_handle_slot` `Option<usize>` exit splitting: a zero-extended byte
    // `[PubExpr(v, 0), Const(0)..]` packed via `PackBytes` must prove `<= 1460` directly from
    // the 8-bit mask `0xff <= 1460` even with zero assumptions on `v`.
    let mut dag = SymDag::new(1);
    let v = dag.var(0);
    let pb = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: v,
            byte_idx: 0,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);
    let c1460 = dag.const_u64(1460);
    let mut ctx = ProofCtx::new(Vec::new());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ule_depth(&mut dag, pb, c1460, 2).is_some(),
        "expected Ule(PackBytes([SymByte(v, 0), 0..]), 1460)"
    );
    assert!(check_proof_steps(&dag.nodes, dag.num_vars, &[], &ctx.steps));
}

#[test]
fn test_prove_ne_addrval_neg_disp_vs_neg_iter() {
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    // Exact inlined `http_copy_body_from_desc` bounds check at `fetch_metadata_oauth_token @ 0x1400198d9`:
    // - `out_pos <= 4096`
    // - `chunk_len <= 4096 - out_pos`
    // - `v_iter < chunk_len`
    // - `r14 = AddrVal(out_pos, disp = -4096)` (`add $-4096, %r14`)
    // - `r12 = Neg(v_iter)` (`dec %r12`)
    // - `cmp %r12, %r14; je panic_bounds_check` must decide `je == false`!
    let mut dag = SymDag::new(3);
    let out_pos = dag.var(0);
    let chunk_len = dag.var(1);
    let v_iter = dag.var(2);
    let c4096 = dag.const_u64(4096);
    let rem = dag.alu_val(Width::W64, AluOp::Sub, c4096, out_pos);
    let r14 = dag.addr_offset(out_pos, 0u64.wrapping_sub(4096));
    let r12 = dag.unary_val(Width::W64, UnaryOp::Neg, v_iter);

    let cf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        r14,
        r12,
        AbsFlagPub::Const(false),
    );
    let pf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Pf,
        r14,
        r12,
        AbsFlagPub::Const(false),
    );
    let zf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Zf,
        r14,
        r12,
        AbsFlagPub::Const(false),
    );
    let sf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Sf,
        r14,
        r12,
        AbsFlagPub::Const(false),
    );
    let of = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Of,
        r14,
        r12,
        AbsFlagPub::Const(false),
    );
    let flags = SymFlags {
        cf: AbsFlag::Sym(cf),
        pf: AbsFlag::Sym(pf),
        zf: AbsFlag::Sym(zf),
        sf: AbsFlag::Sym(sf),
        of: AbsFlag::Sym(of),
        af: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };

    let assumps = vec![
        Constraint::Ule {
            a: out_pos,
            b: c4096,
        },
        Constraint::Ule {
            a: chunk_len,
            b: rem,
        },
        Constraint::Ult {
            a: v_iter,
            b: chunk_len,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let cond = ctx.prove_cond_pub(&mut dag, flags, 4); // `je`
    assert!(
        matches!(cond, Some((AbsFlagPub::Const(false), _, _))),
        "expected AddrVal(out_pos, -4096) != Neg(v_iter) (je==false), got {cond:?}"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // Sibling src check at `0x1400198d0`: `r15 = AddrVal(Neg(resp_len), off, scale=1, disp=0)`
    // (`neg %r8; lea (%r8, %rcx, 1), %r15`) vs `r12 = Neg(v_iter)` with `off <= resp_len`,
    // `chunk_len <= resp_len - off`, `v_iter < chunk_len`.
    let mut dag2 = SymDag::new(4);
    let resp_len = dag2.var(0);
    let off = dag2.var(1);
    let clen = dag2.var(2);
    let iter = dag2.var(3);
    let src_rem = dag2.alu_val(Width::W64, AluOp::Sub, resp_len, off);
    let neg_resp = dag2.unary_val(Width::W64, UnaryOp::Neg, resp_len);
    let r15 = dag2.addr_val(Some(neg_resp), Some(off), 1, 0, u64::MAX);
    let r12_2 = dag2.unary_val(Width::W64, UnaryOp::Neg, iter);
    let cf2 = dag2.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        r15,
        r12_2,
        AbsFlagPub::Const(false),
    );
    let pf2 = dag2.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Pf,
        r15,
        r12_2,
        AbsFlagPub::Const(false),
    );
    let zf2 = dag2.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Zf,
        r15,
        r12_2,
        AbsFlagPub::Const(false),
    );
    let sf2 = dag2.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Sf,
        r15,
        r12_2,
        AbsFlagPub::Const(false),
    );
    let of2 = dag2.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Of,
        r15,
        r12_2,
        AbsFlagPub::Const(false),
    );
    let flags2 = SymFlags {
        cf: AbsFlag::Sym(cf2),
        pf: AbsFlag::Sym(pf2),
        zf: AbsFlag::Sym(zf2),
        sf: AbsFlag::Sym(sf2),
        of: AbsFlag::Sym(of2),
        af: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let assumps2 = vec![
        Constraint::Ule {
            a: off,
            b: resp_len,
        },
        Constraint::Ule {
            a: clen,
            b: src_rem,
        },
        Constraint::Ult { a: iter, b: clen },
    ];
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag2);
    let cond2 = ctx2.prove_cond_pub(&mut dag2, flags2, 4);
    assert!(
        matches!(cond2, Some((AbsFlagPub::Const(false), _, _))),
        "expected AddrVal(Neg(resp_len), off) != Neg(v_iter) (je==false), got {cond2:?}"
    );
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));
}

#[test]
fn test_resolve_dns_a_or_setcc_wave_order_addr_neg8_load() {
    use uws_ct_dag::dag::{ProofCtx, SymDag, abs_word_from_node, write_reg_local};
    use uws_x86_ct::isa::model::{AluOp, MemAddr, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsBytePub, AbsFlag, AbsFlagPub, Constraint, FlagId, MemRegionSpec, RegionDefault,
        RegionKind, SymFlags, check_proof_steps,
    };

    let mut dag = SymDag::new(5);
    let ip_ptr = dag.var(0);
    let ip_len = dag.var(1);
    let rx_len = dag.var(2);
    let raw_u16 = dag.var(3);
    let pos = dag.var(4);
    let rx_base = dag.const_u64(5371015168);
    let eth_base = dag.addr_offset(rx_base, 14);
    let c2048 = dag.const_u64(2048);
    let c2034 = dag.const_u64(2034);
    let c8 = dag.const_u64(8);
    let c65535 = dag.const_u64(65535);

    let ip_off = dag.alu_val(Width::W64, AluOp::Sub, ip_ptr, eth_base);
    let ip_end = dag.alu_val(Width::W64, AluOp::Add, ip_off, ip_len);
    let raw_m = dag.alu_val(Width::W64, AluOp::And, raw_u16, c65535);
    let rol = dag.shift_val(Width::W16, ShiftOp::Rol, raw_m, c8);
    let ulen = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: rol,
            byte_idx: 0,
        },
        AbsBytePub::SymByte {
            node: rol,
            byte_idx: 1,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);
    let mk_cmp_flags = |dag: &mut SymDag, w: Width, a: u16, b: u16| SymFlags {
        cf: AbsFlag::Sym(dag.alu_flag(w, AluOp::Cmp, FlagId::Cf, a, b, AbsFlagPub::Const(false))),
        pf: AbsFlag::Sym(dag.alu_flag(w, AluOp::Cmp, FlagId::Pf, a, b, AbsFlagPub::Const(false))),
        zf: AbsFlag::Sym(dag.alu_flag(w, AluOp::Cmp, FlagId::Zf, a, b, AbsFlagPub::Const(false))),
        sf: AbsFlag::Sym(dag.alu_flag(w, AluOp::Cmp, FlagId::Sf, a, b, AbsFlagPub::Const(false))),
        of: AbsFlag::Sym(dag.alu_flag(w, AluOp::Cmp, FlagId::Of, a, b, AbsFlagPub::Const(false))),
        af: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let f_b = mk_cmp_flags(&mut dag, Width::W16, ulen, c8);
    let cc_b = dag.cond_code(2, f_b);
    let dl = dag.setcc_val(AbsFlagPub::Sym(cc_b));
    let f_a = mk_cmp_flags(&mut dag, Width::W64, ulen, ip_len);
    let cc_a = dag.cond_code(7, f_a);
    let al = dag.setcc_val(AbsFlagPub::Sym(cc_a));
    let dl_b = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: dl,
            byte_idx: 0,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);
    let al_b = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: al,
            byte_idx: 0,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);
    let or_zf = dag.alu_flag(
        Width::W8,
        AluOp::Or,
        FlagId::Zf,
        al_b,
        dl_b,
        AbsFlagPub::Const(false),
    );
    let or_je = dag.cond_code(
        4,
        SymFlags {
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Sym(or_zf),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Const(false),
        },
    );
    let rdx = dag.addr_offset(ulen, 0u64.wrapping_sub(8));

    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: rx_base,
        len_node: c2048,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let assumps = vec![
        Constraint::Ule {
            a: eth_base,
            b: ip_ptr,
        },
        Constraint::Ule {
            a: rx_len,
            b: c2034,
        },
        Constraint::Ule {
            a: ip_off,
            b: rx_len,
        },
        Constraint::NoOverflowAdd {
            a: ip_off,
            b: ip_len,
        },
        Constraint::Ule {
            a: ip_end,
            b: rx_len,
        },
        Constraint::Ule {
            a: ip_end,
            b: c2034,
        },
        Constraint::Ule {
            a: ip_len,
            b: rx_len,
        },
        Constraint::Ule {
            a: ip_len,
            b: c2034,
        },
        Constraint::FlagEq {
            flag_node: or_je,
            val: true,
        },
        Constraint::Ult { a: pos, b: rdx },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(&mut regs, 8, Width::W64, true, abs_word_from_node(ip_ptr));
    write_reg_local(&mut regs, 10, Width::W64, true, abs_word_from_node(pos));
    let addr = MemAddr {
        base: Some(8),
        index: Some((10, 1)),
        disp: 8,
        rip_rel: false,
    };
    let mc = ctx.prove_mem_access(
        &mut dag,
        &regions,
        0,
        &[],
        &regs,
        addr,
        0x1000,
        Width::W8,
        true,
    );
    assert!(
        mc.is_some(),
        "expected 0x8(%r8, %r10, 1) load in skip_dns_name to prove in-bounds of rx"
    );
    // Also verify `parse_dns_a_response @ 0x14000ff24..0x14000ff9b` with REAL Run-47 flags:
    // `FlagEq(297, false)` (`cmp $2, rdx - pos; setb %al; test %al, %al; jne` — wave-2 `Ule(2, Sub(rdx, pos))`)
    // and `FlagEq(305, false)` (`cmp $10, rdx - (pos + 2); jb` — wave-1 `Ule(10, Sub(rdx, Add(pos, 2)))`),
    // WITHOUT pre-assuming `Ult(AddrVal(rcx, 9), rdx)` (since LLVM's panic checks fold dead!).
    let c2 = dag.const_u64(2);
    let c10 = dag.const_u64(10);
    let rcx_after = dag.alu_val(Width::W64, AluOp::Add, pos, c2);
    let rem_pos = dag.alu_val(Width::W64, AluOp::Sub, rdx, pos);
    let f297 = mk_cmp_flags(&mut dag, Width::W64, rem_pos, c2);
    let cc297_setb = dag.cond_code(2, f297);
    let al_setb = dag.setcc_val(AbsFlagPub::Sym(cc297_setb));
    let test_zf = dag.alu_flag(
        Width::W8,
        AluOp::And,
        FlagId::Zf,
        al_setb,
        al_setb,
        AbsFlagPub::Const(false),
    );
    let cc297_jne = dag.cond_code(
        5, // jne (ZF == 0)
        SymFlags {
            cf: AbsFlag::Const(false),
            pf: AbsFlag::Secret,
            af: AbsFlag::Secret,
            zf: AbsFlag::Sym(test_zf),
            sf: AbsFlag::Secret,
            of: AbsFlag::Const(false),
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Secret,
        },
    );
    let rem_rcx = dag.alu_val(Width::W64, AluOp::Sub, rdx, rcx_after);
    let f305 = mk_cmp_flags(&mut dag, Width::W64, rem_rcx, c10);
    let cc305 = dag.cond_code(2, f305);
    let mut assumps2 = assumps.clone();
    assumps2.push(Constraint::FlagEq {
        flag_node: cc297_jne,
        val: false,
    });
    assumps2.push(Constraint::FlagEq {
        flag_node: cc305,
        val: false,
    });
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag);
    write_reg_local(
        &mut regs,
        1,
        Width::W64,
        true,
        abs_word_from_node(rcx_after),
    );
    let addr16 = MemAddr {
        base: Some(8),
        index: Some((1, 1)),
        disp: 16,
        rip_rel: false,
    };
    let mc2 = ctx2.prove_mem_access(
        &mut dag,
        &regions,
        0,
        &[],
        &regs,
        addr16,
        0x1000,
        Width::W16,
        true,
    );
    assert!(
        mc2.is_some(),
        "expected movzwl 0x10(%r8, %rcx=Add(pos,2), 1) in parse_dns_a_response to prove from FlagEq(297/305,false)"
    );
    // `0x14000ffc8: movzwl 0x8(%r8,%rcx)` (TYPE) and `0x14000ffd8: movzwl 0xa(%r8,%rcx)` (CLASS).
    for disp in [8i64, 10i64, 12i64, 14i64] {
        let a = MemAddr {
            base: Some(8),
            index: Some((1, 1)),
            disp,
            rip_rel: false,
        };
        let mcd = ctx2.prove_mem_access(
            &mut dag,
            &regions,
            0,
            &[],
            &regs,
            a,
            0x1000,
            Width::W16,
            true,
        );
        assert!(
            mcd.is_some(),
            "expected movzwl 0x{disp:x}(%r8,%rcx) in parse_dns_a_response to prove"
        );
    }
    // Also verify `parse_dns_a_response @ 0x14000ffa9..0x14001004d`:
    // `lea 0xa(%rcx), %rax; sub %rax, %rsi; cmp %r10, %rsi; jb` + `cmp $4, %r10d; je`
    // proves the 4 IPv4 octet loads `0x12(%r8,%rcx)`, `0x13(%r8,%rcx)`, `0x8(%r8,rcx+12)`, `0x8(%r8,rcx+13)`.
    let rdlen_v = dag.alloc_var();
    let rdlen = dag.var(rdlen_v);
    let c4 = dag.const_u64(4);
    // Run-49 shape: `lea 0xa(%rcx), %rax` folds to `AddrVal(pos, 12)`, `rdlen = Rol16(And(raw, 0xffff), 8)`.
    {
        let raw_rd_v = dag.alloc_var();
        let raw_rd = dag.var(raw_rd_v);
        let raw_rd_m = dag.alu_val(Width::W64, AluOp::And, raw_rd, c65535);
        let rdlen_rol = dag.shift_val(Width::W16, ShiftOp::Rol, raw_rd_m, c8);
        let rax_p12 = dag.addr_offset(pos, 12);
        let rem_p12 = dag.alu_val(Width::W64, AluOp::Sub, rdx, rax_p12);
        let f_rd = mk_cmp_flags(&mut dag, Width::W64, rem_p12, rdlen_rol);
        let cc_rd = dag.cond_code(2, f_rd);
        let mut assumps_r = assumps2.clone();
        assumps_r.push(Constraint::FlagEq {
            flag_node: cc_rd,
            val: false,
        });
        let mut ctx_r = ProofCtx::new(assumps_r.clone());
        ctx_r.import_premises_and_saturate(&mut dag);
        for disp in [8i64, 10i64] {
            let a = MemAddr {
                base: Some(8),
                index: Some((1, 1)),
                disp,
                rip_rel: false,
            };
            let mcd = ctx_r.prove_mem_access(
                &mut dag,
                &regions,
                0,
                &[],
                &regs,
                a,
                0x1000,
                Width::W16,
                true,
            );
            assert!(
                mcd.is_some(),
                "expected movzwl 0x{disp:x}(%r8,%rcx) after Run-49 rdlen check to prove"
            );
        }
        assert!(check_proof_steps(
            &dag.nodes,
            dag.num_vars,
            &assumps_r,
            &ctx_r.steps
        ));
    }
    let rax_10 = dag.addr_offset(rcx_after, 10);
    let rem_10 = dag.alu_val(Width::W64, AluOp::Sub, rdx, rax_10);
    let f_rdlen = mk_cmp_flags(&mut dag, Width::W64, rem_10, rdlen);
    let cc_rdlen = dag.cond_code(2, f_rdlen);
    let f_eq4 = mk_cmp_flags(&mut dag, Width::W32, rdlen, c4);
    let cc_eq4 = dag.cond_code(4, f_eq4);
    let mut assumps3 = assumps2.clone();
    assumps3.push(Constraint::Ule {
        a: rdlen,
        b: dag.const_u64(0xffff),
    });
    assumps3.push(Constraint::FlagEq {
        flag_node: cc_rdlen,
        val: false,
    });
    {
        let mut ctx_r = ProofCtx::new(assumps3.clone());
        ctx_r.import_premises_and_saturate(&mut dag);
        for disp in [8i64, 10i64] {
            let a = MemAddr {
                base: Some(8),
                index: Some((1, 1)),
                disp,
                rip_rel: false,
            };
            let mcd = ctx_r.prove_mem_access(
                &mut dag,
                &regions,
                0,
                &[],
                &regs,
                a,
                0x1000,
                Width::W16,
                true,
            );
            assert!(
                mcd.is_some(),
                "expected movzwl 0x{disp:x}(%r8,%rcx) after rdlen check to prove"
            );
        }
    }
    assumps3.push(Constraint::FlagEq {
        flag_node: cc_eq4,
        val: true,
    });
    let mut ctx3 = ProofCtx::new(assumps3.clone());
    ctx3.import_premises_and_saturate(&mut dag);
    let rax_12 = dag.addr_offset(rcx_after, 12);
    let r9_13 = dag.addr_offset(rcx_after, 13);
    write_reg_local(&mut regs, 0, Width::W64, true, abs_word_from_node(rax_12));
    write_reg_local(&mut regs, 9, Width::W64, true, abs_word_from_node(r9_13));
    for (label, idx_r, disp) in [
        ("0x12(%r8,%rcx)", 1u8, 0x12i64),
        ("0x13(%r8,%rcx)", 1u8, 0x13i64),
        ("0x8(%r8,rcx+12)", 0u8, 0x08i64),
        ("0x8(%r8,rcx+13)", 9u8, 0x08i64),
    ] {
        let a = MemAddr {
            base: Some(8),
            index: Some((idx_r, 1)),
            disp,
            rip_rel: false,
        };
        let mc3 = ctx3.prove_mem_access(
            &mut dag,
            &regions,
            0,
            &[],
            &regs,
            a,
            0x1000,
            Width::W8,
            true,
        );
        assert!(
            mc3.is_some(),
            "expected {label} in parse_dns_a_response to prove"
        );
    }
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps3,
        &ctx3.steps
    ));
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps2,
        &ctx2.steps
    ));
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_ingest_and_two_setb_cmp1_je_derives_both_ult() {
    // `ClientTcpAssembler::ingest @ 0x140032b04..0x140032b1b`:
    // `cmp $0x4001, %eax; setb %cl; cmp $0x5dd, %r13; setb %dl; and %cl, %dl; cmp $1, %dl; je`
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    let mut dag = SymDag::new(2);
    let eax = dag.var(0);
    let r13 = dag.var(1);
    let c4001 = dag.const_u64(0x4001);
    let c5dd = dag.const_u64(0x5dd);
    let c1 = dag.const_u64(1);
    let cf_a = dag.alu_flag(
        Width::W32,
        AluOp::Cmp,
        FlagId::Cf,
        eax,
        c4001,
        AbsFlagPub::Const(false),
    );
    let cl = dag.setcc_val(AbsFlagPub::Sym(cf_a));
    let cf_b = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        r13,
        c5dd,
        AbsFlagPub::Const(false),
    );
    let dl = dag.setcc_val(AbsFlagPub::Sym(cf_b));
    let and_n = dag.alu_val(Width::W8, AluOp::And, dl, cl);
    let mk = |dag: &mut SymDag, which: FlagId| {
        AbsFlag::Sym(dag.alu_flag(
            Width::W8,
            AluOp::Cmp,
            which,
            and_n,
            c1,
            AbsFlagPub::Const(false),
        ))
    };
    let flags = SymFlags {
        cf: mk(&mut dag, FlagId::Cf),
        pf: mk(&mut dag, FlagId::Pf),
        af: AbsFlag::Secret,
        zf: mk(&mut dag, FlagId::Zf),
        sf: mk(&mut dag, FlagId::Sf),
        of: mk(&mut dag, FlagId::Of),
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Const(false),
    };
    let cc = dag.cond_code(4, flags);
    let assumps = vec![Constraint::FlagEq {
        flag_node: cc,
        val: true,
    }];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ult(&mut dag, r13, c5dd).is_some(),
        "expected Ult(r13, 0x5dd) from FlagEq(cmp $1, and(setb, setb); je)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_prove_ule_prove_time_addrval_neg_shift_slack() {
    // `parse_dns_a_response @ 0x14000ffd8`: `Ule(pos + 12, ulen - 8)` ==> `Ule(pos + 14, ip_len)`.
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(3);
    let pos = dag.var(0);
    let ulen = dag.var(1);
    let ip_len = dag.var(2);
    let c8 = dag.const_u64(8);
    let c2034 = dag.const_u64(2034);
    let pos12 = dag.addr_offset(pos, 12);
    let ulen_m8 = dag.addr_offset(ulen, 0u64.wrapping_sub(8));
    let assumps = vec![
        Constraint::Ule { a: c8, b: ulen },
        Constraint::Ule { a: ulen, b: ip_len },
        Constraint::Ule {
            a: ip_len,
            b: c2034,
        },
        Constraint::Ult { a: pos, b: ulen_m8 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    // Emit `Ule(pos + 12, ulen - 8)` at prove time (after saturation) via a FlagEq-free premise copy.
    let mut assumps2 = assumps.clone();
    assumps2.push(Constraint::Ule {
        a: pos12,
        b: ulen_m8,
    });
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag);
    let pos14 = dag.addr_offset(pos, 14);
    assert!(
        ctx2.prove_ule(&mut dag, pos14, ip_len).is_some(),
        "expected Ule(pos + 14, ip_len) from Ule(pos + 12, ulen - 8)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps2,
        &ctx2.steps
    ));
    let _ = ctx;
}

#[test]
fn test_prove_ule_nested_sum_with_prove_time_addrval_neg_shift() {
    // Run-52 `[DIAG MEM]` at `parse_dns_a_response @ 0x14000ffd8`:
    // `75726 + ((r8 - (rsp + 75726)) + AddrVal(pos, 14)) <= 77824` from
    // `Ule((r8 - eth) + ip_len, 2034)`, `Ule(ulen, ip_len)`, `Ule(pos + 12, ulen - 8)`.
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    let mut dag = SymDag::new(5);
    let rsp = dag.var(0);
    let r8 = dag.var(1);
    let ip_len = dag.var(2);
    let ulen = dag.var(3);
    let pos = dag.var(4);
    let c8 = dag.const_u64(8);
    let c2034 = dag.const_u64(2034);
    let c75726 = dag.const_u64(75726);
    let c77824 = dag.const_u64(77824);
    let eth = dag.addr_offset(rsp, 75726);
    let rel = dag.alu_val(Width::W64, AluOp::Sub, r8, eth);
    let rel_ip = dag.alu_val(Width::W64, AluOp::Add, rel, ip_len);
    let pos12 = dag.addr_offset(pos, 12);
    let ulen_m8 = dag.addr_offset(ulen, 0u64.wrapping_sub(8));
    let assumps = vec![
        Constraint::Ule { a: eth, b: r8 },
        Constraint::Ule { a: rel, b: c2034 },
        Constraint::NoOverflowAdd { a: rel, b: ip_len },
        Constraint::Ule {
            a: rel_ip,
            b: c2034,
        },
        Constraint::Ule {
            a: ip_len,
            b: c2034,
        },
        Constraint::Ule { a: c8, b: ulen },
        Constraint::Ule { a: ulen, b: ip_len },
        Constraint::Ult { a: pos, b: ulen_m8 },
        Constraint::Ule {
            a: pos12,
            b: ulen_m8,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    for d in [12u64, 14u64, 20u64] {
        let pd = dag.addr_offset(pos, d);
        let inner = dag.alu_val(Width::W64, AluOp::Add, rel, pd);
        let _ = (ulen, ip_len);
        let _ = (inner, c75726, c77824);
    }
    {
        use uws_ct_dag::dag::{abs_word_from_node, write_reg_local};
        use uws_x86_ct::isa::model::MemAddr;
        use uws_x86_ct::symbolic::domain::{AbsByte, MemRegionSpec, RegionDefault, RegionKind};
        let regions = vec![MemRegionSpec {
            kind: RegionKind::StackFrame,
            base_node: rsp,
            len_node: c77824,
            default_class: RegionDefault::PubUnknown,
            is_sink: false,
            is_dma: false,
        }];
        let c2 = dag.const_u64(2);
        let rcx = dag.alu_val(Width::W64, AluOp::Add, pos, c2);
        let mut regs = [AbsByte::Secret; 128];
        write_reg_local(&mut regs, 8, Width::W64, true, abs_word_from_node(r8));
        write_reg_local(&mut regs, 1, Width::W64, true, abs_word_from_node(rcx));
        for disp in [8i64, 10i64] {
            let a = MemAddr {
                base: Some(8),
                index: Some((1, 1)),
                disp,
                rip_rel: false,
            };
            let mc = ctx.prove_mem_access(
                &mut dag,
                &regions,
                0,
                &[],
                &regs,
                a,
                0x1000,
                Width::W16,
                true,
            );
            assert!(
                mc.is_some(),
                "expected movzwl 0x{disp:x}(%r8,%rcx) in stack rx frame to prove"
            );
        }
        // `0x14001003b..0x14001004d`: IPv4 octet loads after `lea 0xd(%rcx), %r9; cmp %rdx, %r9; jae panic`.
        let pos15 = dag.addr_offset(pos, 15);
        let mut assumps_v4: Vec<Constraint> = assumps[..8].to_vec();
        assumps_v4.push(Constraint::Ult {
            a: pos15,
            b: ulen_m8,
        });
        let mut ctx4 = ProofCtx::new(assumps_v4.clone());
        ctx4.import_premises_and_saturate(&mut dag);
        let r9 = dag.addr_offset(rcx, 13);
        write_reg_local(&mut regs, 9, Width::W64, true, abs_word_from_node(r9));
        for (ix, disp) in [(1u8, 0x12i64), (1u8, 0x13i64), (9u8, 0x8i64)] {
            let a = MemAddr {
                base: Some(8),
                index: Some((ix, 1)),
                disp,
                rip_rel: false,
            };
            let mc = ctx4.prove_mem_access(
                &mut dag,
                &regions,
                0,
                &[],
                &regs,
                a,
                0x1000,
                Width::W8,
                true,
            );
            assert!(
                mc.is_some(),
                "expected movzbl 0x{disp:x}(%r8,r{ix}) IPv4 octet load to prove"
            );
        }
        assert!(check_proof_steps(
            &dag.nodes,
            dag.num_vars,
            &assumps_v4,
            &ctx4.steps
        ));
    }
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_fetch_metadata_dec_cmp_setb_test_wrap_range_bounds() {
    // `fetch_metadata_oauth_token @ 0x1400191cd..0x1400191db`:
    // `dec %rax; cmp $0x800, %rax; setb %al; test %al, %bl; je None`
    // On fallthrough (`ZF == false`), must derive both `1 <= tok_len` and `tok_len <= 2048`.
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsBytePub, AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    let mut dag = SymDag::new(2);
    let tok_len = dag.var(0);
    let bl = dag.var(1);
    let c800 = dag.const_u64(0x800);
    let c1 = dag.const_u64(1);
    let dec_tok = dag.unary_val(Width::W64, UnaryOp::Dec, tok_len);
    let cf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        dec_tok,
        c800,
        AbsFlagPub::Const(false),
    );
    let pf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Pf,
        dec_tok,
        c800,
        AbsFlagPub::Const(false),
    );
    let zf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Zf,
        dec_tok,
        c800,
        AbsFlagPub::Const(false),
    );
    let sf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Sf,
        dec_tok,
        c800,
        AbsFlagPub::Const(false),
    );
    let of = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Of,
        dec_tok,
        c800,
        AbsFlagPub::Const(false),
    );
    let cc_b = dag.cond_code(
        0x2,
        SymFlags {
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            af: AbsFlag::Secret,
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Secret,
        },
    );
    let setb_al = dag.setcc_val(AbsFlagPub::Sym(cc_b));
    let pack_al = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: setb_al,
            byte_idx: 0,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);
    let pack_bl = dag.pack_bytes([
        AbsBytePub::SymByte {
            node: bl,
            byte_idx: 0,
        },
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
        AbsBytePub::Const(0),
    ]);
    // Test both operand orders (and CondCode(cc=4) wrapper), matching exact `84 c3: test %al, %bl; je`.
    for (op_a, op_b) in [(pack_al, bl), (pack_bl, pack_al)] {
        for wrap_cc in [false, true] {
            let mut d = dag.clone();
            let test_zf = d.alu_flag(
                Width::W8,
                AluOp::Test,
                FlagId::Zf,
                op_a,
                op_b,
                AbsFlagPub::Const(false),
            );
            let flag_node = if wrap_cc {
                d.cond_code(
                    0x4,
                    SymFlags {
                        cf: AbsFlag::Const(false),
                        pf: AbsFlag::Secret,
                        af: AbsFlag::Secret,
                        zf: AbsFlag::Sym(test_zf),
                        sf: AbsFlag::Secret,
                        of: AbsFlag::Const(false),
                        df: AbsFlag::Const(false),
                        if_flag: AbsFlag::Secret,
                    },
                )
            } else {
                test_zf
            };
            let assumps = vec![Constraint::FlagEq {
                flag_node,
                val: false,
            }];
            let mut ctx = ProofCtx::new(assumps.clone());
            ctx.import_premises_and_saturate(&mut d);
            assert!(
                ctx.prove_ule_depth(&mut d, c1, tok_len, 2).is_some(),
                "expected Ule(1, tok_len) from dec; cmp $0x800; setb; test %al, %bl; je (wrap_cc={wrap_cc})"
            );
            assert!(
                ctx.prove_ule_depth(&mut d, tok_len, c800, 2).is_some(),
                "expected Ule(tok_len, 0x800) from dec; cmp $0x800; setb; test %al, %bl; je (wrap_cc={wrap_cc})"
            );
            assert!(check_proof_steps(
                &d.nodes, d.num_vars, &assumps, &ctx.steps
            ));
        }
    }
}

#[test]
fn test_parse_server_hello_record_entry_latch_and_key_share_32_bounds() {
    // Mirrors `uws_tls::parse_server_hello_record @ 0x140037650`:
    // 1. Entry: `sid_len <= 32`, `exts_len = Rol(W16, ...)` >= 4, `rec_len = Rol(W16, ...)` <= 16640,
    //    `total_rec = rec_len + 5 <= buf_len`, `Cmp W32 (sid_len + exts_len + 49) == total_rec`
    //    ==> `pos_0 + 4 <= total_rec` and `pos_0 < total_rec`.
    // 2. Body key_share arm (`ext_len == 36`): `Ule(pos + 4, total_rec)`, `Ult(pos, total_rec)`,
    //    `Ule(ext_len, Sub(total_rec, pos + 4))`, `Eq(ext_len, 36)`
    //    ==> `Ne(buf_len - 8, pos)` and `Ne((buf_len - 8) - pos, k)` for ALL `k = 1..=31`.
    // 3. Latch (`pos_next = Add(ext_len, pos + 4)` with `Sub(total_rec, pos_next) > 3`):
    //    ==> `Ule(pos_next + 4, total_rec)`, `Ult(pos_next, total_rec)`, `Ule(1, pos_next)`.
    use uws_ct_dag::dag::{ProofCtx, SymDag};
    use uws_x86_ct::isa::model::{AluOp, ShiftOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    let mk_cmp_cc = |dag: &mut SymDag, w: Width, cc: u8, a: u16, b: u16| -> u16 {
        let cf = dag.alu_flag(w, AluOp::Cmp, FlagId::Cf, a, b, AbsFlagPub::Const(false));
        let pf = dag.alu_flag(w, AluOp::Cmp, FlagId::Pf, a, b, AbsFlagPub::Const(false));
        let zf = dag.alu_flag(w, AluOp::Cmp, FlagId::Zf, a, b, AbsFlagPub::Const(false));
        let sf = dag.alu_flag(w, AluOp::Cmp, FlagId::Sf, a, b, AbsFlagPub::Const(false));
        let of = dag.alu_flag(w, AluOp::Cmp, FlagId::Of, a, b, AbsFlagPub::Const(false));
        dag.cond_code(
            cc,
            SymFlags {
                cf: AbsFlag::Sym(cf),
                pf: AbsFlag::Sym(pf),
                af: AbsFlag::Secret,
                zf: AbsFlag::Sym(zf),
                sf: AbsFlag::Sym(sf),
                of: AbsFlag::Sym(of),
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Const(false),
            },
        )
    };

    // --- Stage 1: Entry ---
    {
        let mut dag = SymDag::new(4);
        let buf_len = dag.var(0);
        let raw_rec = dag.var(1);
        let raw_sid = dag.var(2);
        let raw_exts = dag.var(3);
        let c8 = dag.const_u64(8);
        let c255 = dag.const_u64(255);
        let c65535 = dag.const_u64(65535);
        let c16640 = dag.const_u64(16640);
        let c32 = dag.const_u64(32);
        let c4 = dag.const_u64(4);

        let rec_and = dag.alu_val(Width::W64, AluOp::And, raw_rec, c65535);
        let rec_len = dag.shift_val(Width::W16, ShiftOp::Rol, rec_and, c8);
        let total_rec = dag.addr_offset(rec_len, 5);
        let sid_len = dag.alu_val(Width::W64, AluOp::And, raw_sid, c255);
        let exts_and = dag.alu_val(Width::W64, AluOp::And, raw_exts, c65535);
        let exts_len = dag.shift_val(Width::W16, ShiftOp::Rol, exts_and, c8);
        let sum_end = dag.addr_val(Some(sid_len), Some(exts_len), 1, 49, u64::MAX);

        let f_rec = mk_cmp_cc(&mut dag, Width::W32, 7, rec_len, c16640);
        let f_buf = mk_cmp_cc(&mut dag, Width::W64, 2, buf_len, total_rec);
        let f_sid = mk_cmp_cc(&mut dag, Width::W64, 7, sid_len, c32);
        let f_eq = mk_cmp_cc(&mut dag, Width::W32, 5, sum_end, total_rec);
        let f_exts4 = mk_cmp_cc(&mut dag, Width::W32, 2, exts_len, c4);

        let assumps = vec![
            Constraint::FlagEq {
                flag_node: f_rec,
                val: false,
            },
            Constraint::FlagEq {
                flag_node: f_buf,
                val: false,
            },
            Constraint::FlagEq {
                flag_node: f_sid,
                val: false,
            },
            Constraint::FlagEq {
                flag_node: f_eq,
                val: false,
            },
            Constraint::FlagEq {
                flag_node: f_exts4,
                val: false,
            },
        ];
        let mut ctx = ProofCtx::new(assumps.clone());
        ctx.import_premises_and_saturate(&mut dag);

        let pos0 = dag.addr_offset(sid_len, 49);
        // Verify cold `Ult(pos0 + d, buf_len)` for `d = 0..=3` (iter-1 bounds checks at
        // `0x14003791f..0x140037946`) BEFORE warming `Ule(pos0 + 4, total_rec)`!
        for d in 0u64..=3 {
            let p_d = dag.addr_offset(pos0, d);
            assert!(
                ctx.prove_ult(&mut dag, p_d, buf_len).is_some(),
                "Stage 1: expected cold Ult(pos0 + {d}, buf_len)"
            );
        }
        let pos0_p4 = dag.addr_offset(pos0, 4);
        assert!(
            ctx.prove_ule(&mut dag, pos0_p4, total_rec).is_some(),
            "Stage 1: expected Ule(pos0 + 4, total_rec)"
        );
        assert!(
            ctx.prove_no_overflow_add(&mut dag, pos0, c4).is_some(),
            "Stage 1: expected NoOverflowAdd(pos0, 4)"
        );
        assert!(
            ctx.prove_ult(&mut dag, pos0, total_rec).is_some(),
            "Stage 1: expected Ult(pos0, total_rec)"
        );
        assert!(check_proof_steps(
            &dag.nodes,
            dag.num_vars,
            &assumps,
            &ctx.steps
        ));
    }

    // --- Stage 2 & 3: Loop body key_share 32-branch bounds + latch ---
    {
        let mut dag = SymDag::new(4);
        let buf_len = dag.var(0);
        let raw_rec = dag.var(1);
        let pos = dag.var(2);
        let raw_ext = dag.var(3);
        let c1 = dag.const_u64(1);
        let c3 = dag.const_u64(3);
        let c4 = dag.const_u64(4);
        let c8 = dag.const_u64(8);
        let c36 = dag.const_u64(36);
        let c65535 = dag.const_u64(65535);
        let c16640 = dag.const_u64(16640);

        let rec_and = dag.alu_val(Width::W64, AluOp::And, raw_rec, c65535);
        let rec_len = dag.shift_val(Width::W16, ShiftOp::Rol, rec_and, c8);
        let total_rec = dag.addr_offset(rec_len, 5);
        let buf_len_m8 = dag.addr_offset(buf_len, 0u64.wrapping_sub(8));
        let pos_p4 = dag.addr_offset(pos, 4);
        let ext_and = dag.alu_val(Width::W64, AluOp::And, raw_ext, c65535);
        let ext_len = dag.shift_val(Width::W16, ShiftOp::Rol, ext_and, c8);
        let rem = dag.alu_val(Width::W64, AluOp::Sub, total_rec, pos_p4);

        let f_rec = mk_cmp_cc(&mut dag, Width::W32, 7, rec_len, c16640);
        let f_buf = mk_cmp_cc(&mut dag, Width::W64, 2, buf_len, total_rec);
        let f_ext_le = mk_cmp_cc(&mut dag, Width::W64, 7, ext_len, rem);
        let f_ext_36 = mk_cmp_cc(&mut dag, Width::W32, 5, ext_len, c36);

        // Stage 2: key_share 32-branch check
        let assumps2 = vec![
            Constraint::FlagEq {
                flag_node: f_rec,
                val: false,
            },
            Constraint::FlagEq {
                flag_node: f_buf,
                val: false,
            },
            Constraint::Ule { a: c1, b: pos },
            Constraint::Ult {
                a: pos,
                b: total_rec,
            },
            Constraint::Ule {
                a: pos_p4,
                b: total_rec,
            },
            Constraint::FlagEq {
                flag_node: f_ext_le,
                val: false,
            },
            Constraint::FlagEq {
                flag_node: f_ext_36,
                val: false,
            },
        ];
        let mut d2 = dag.clone();
        let mut ctx2 = ProofCtx::new(assumps2.clone());
        ctx2.import_premises_and_saturate(&mut d2);
        let diff = d2.alu_val(Width::W64, AluOp::Sub, buf_len_m8, pos);
        assert!(
            ctx2.prove_ne(&mut d2, buf_len_m8, pos).is_some(),
            "Stage 2: expected Ne(buf_len - 8, pos)"
        );
        for k in 1u64..=31 {
            let ck = d2.const_u64(k);
            assert!(
                ctx2.prove_ne(&mut d2, diff, ck).is_some(),
                "Stage 2: expected Ne((buf_len - 8) - pos, {k})"
            );
        }
        assert!(check_proof_steps(
            &d2.nodes,
            d2.num_vars,
            &assumps2,
            &ctx2.steps
        ));

        // Stage 3: general latch (without `ext_len == 36`!)
        let mut d3 = dag;
        let pos_next = d3.alu_val(Width::W64, AluOp::Add, ext_len, pos_p4);
        let rem_next = d3.alu_val(Width::W64, AluOp::Sub, total_rec, pos_next);
        let f_latch = mk_cmp_cc(&mut d3, Width::W64, 7, rem_next, c3);
        let assumps3 = vec![
            Constraint::FlagEq {
                flag_node: f_rec,
                val: false,
            },
            Constraint::FlagEq {
                flag_node: f_buf,
                val: false,
            },
            Constraint::Ule { a: c1, b: pos },
            Constraint::Ult {
                a: pos,
                b: total_rec,
            },
            Constraint::Ule {
                a: pos_p4,
                b: total_rec,
            },
            Constraint::FlagEq {
                flag_node: f_ext_le,
                val: false,
            },
            Constraint::FlagEq {
                flag_node: f_latch,
                val: true,
            },
        ];
        let mut ctx3 = ProofCtx::new(assumps3.clone());
        ctx3.import_premises_and_saturate(&mut d3);
        let pos_next_p4 = d3.addr_offset(pos_next, 4);
        assert!(
            ctx3.prove_ule(&mut d3, c1, pos_next).is_some(),
            "Stage 3: expected Ule(1, pos_next) cold"
        );
        assert!(
            ctx3.prove_ule(&mut d3, pos_next_p4, total_rec).is_some(),
            "Stage 3: expected Ule(pos_next + 4, total_rec)"
        );
        assert!(
            ctx3.prove_no_overflow_add(&mut d3, pos_next, c4).is_some(),
            "Stage 3: expected NoOverflowAdd(pos_next, 4)"
        );
        assert!(
            ctx3.prove_ult(&mut d3, pos_next, total_rec).is_some(),
            "Stage 3: expected Ult(pos_next, total_rec)"
        );
        assert!(check_proof_steps(
            &d3.nodes,
            d3.num_vars,
            &assumps3,
            &ctx3.steps
        ));
    }
}

#[test]
fn test_sub_const_addrval_stack_subslice_ule() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    // Exact `try_complete_client_handshake @ 0x1400182aa -> Sha256::update` + `0x140018272 ->
    // verify_tls13_server_cert_and_cv` stack-subslice length check:
    // `r5.len = Sub(Const(77824), AddrVal(m_off, 65536))` (with `Const(65536)` NOT pre-existing
    // in DAG before `AddrVal(m_off, 65536)`!),
    // caller facts: `Ule(msg_len, Sub(hs_len, m_off))`, `Ule(hs_len, 12288)`,
    // `Ult(AddrVal(m_off, 3), hs_len)`, `Ult(m_off, 12288)`, `msg_len = Add(body_len, 4)`.
    let mut dag = SymDag::new(3);
    let m_off = dag.var(0);
    let hs_len = dag.var(1);
    let body_len = dag.var(2);

    // Create `AddrVal(m_off, 65536)` and `AddrVal(m_off, 65540)` BEFORE `Const(65536)` / `Const(65540)`.
    let hs_off = dag.addr_offset(m_off, 65536);
    let cv_off = dag.addr_offset(m_off, 65540);
    let m_off_p3 = dag.addr_offset(m_off, 3);
    let c4 = dag.const_u64(4);
    let c12284 = dag.const_u64(12284);
    let c12288 = dag.const_u64(12288);
    let c77824 = dag.const_u64(77824);
    let msg_len = dag.alu_val(Width::W64, AluOp::Add, body_len, c4);
    let rem = dag.alu_val(Width::W64, AluOp::Sub, hs_len, m_off);
    let r5_len = dag.alu_val(Width::W64, AluOp::Sub, c77824, hs_off);
    let cv_r_len = dag.alu_val(Width::W64, AluOp::Sub, c77824, cv_off);

    let assumps = vec![
        Constraint::Ule {
            a: hs_len,
            b: c12288,
        },
        Constraint::Ult {
            a: m_off,
            b: c12288,
        },
        Constraint::Ult {
            a: m_off_p3,
            b: hs_len,
        },
        Constraint::Ule {
            a: body_len,
            b: c12284,
        },
        Constraint::Ule { a: msg_len, b: rem },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let (norm_r5, eq_r5) = ctx.normalize_node(&mut dag, r5_len);
    let expected_norm = dag.alu_val(Width::W64, AluOp::Sub, c12288, m_off);
    assert_eq!(
        norm_r5, expected_norm,
        "expected Sub(77824, AddrVal(m_off, 65536)) to normalize to Sub(12288, m_off)"
    );
    assert!(eq_r5.is_some());

    assert!(
        ctx.prove_ule_depth(&mut dag, msg_len, r5_len, 3).is_some(),
        "expected Ule(msg_len, Sub(77824, AddrVal(m_off, 65536))) at depth 3"
    );
    assert!(
        ctx.prove_ule_depth(&mut dag, body_len, cv_r_len, 3)
            .is_some(),
        "expected Ule(body_len, Sub(77824, AddrVal(m_off, 65540))) at depth 3"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_pinned_root_3x_unrolled_issuer_cmp() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, MemAddr, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, AbsFlag, AbsFlagPub, Constraint, FlagId, MemRegionSpec, RegionDefault, RegionKind,
        SymNode, check_proof_steps,
    };

    let mut dag = SymDag::new(6);
    let der_ptr = dag.var(0);
    let der_len = dag.var(1);
    let cert_len = dag.var(2);
    let issuer_start = dag.var(3);
    let issuer_end = dag.var(4);
    let v_iter = dag.var(5);

    let c1 = dag.const_u64(1);
    let c3 = dag.const_u64(3);
    let c27 = dag.const_u64(27);
    let c28 = dag.const_u64(28);
    let c81 = dag.const_u64(81);
    let c83 = dag.const_u64(83);
    let c84 = dag.const_u64(84);

    let sub_len = dag.alu_val(Width::W64, AluOp::Sub, issuer_end, issuer_start);
    let cf_sub = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Sub,
        w: Width::W64,
        a: issuer_end,
        b: issuer_start,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Cf,
    });
    let cc_jb = dag.intern(SymNode::CondCode {
        cc: 2,
        cf: AbsFlag::Sym(cf_sub),
        pf: AbsFlag::Const(false),
        zf: AbsFlag::Const(false),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
    });
    let set_jb = dag.intern(SymNode::SetccVal {
        cond: AbsFlagPub::Sym(cc_jb),
    });
    let cf_cmp = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: issuer_end,
        b: cert_len,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Cf,
    });
    let zf_cmp = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: issuer_end,
        b: cert_len,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    });
    let cc_ja = dag.intern(SymNode::CondCode {
        cc: 7,
        cf: AbsFlag::Sym(cf_cmp),
        pf: AbsFlag::Const(false),
        zf: AbsFlag::Sym(zf_cmp),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
    });
    let set_ja = dag.intern(SymNode::SetccVal {
        cond: AbsFlagPub::Sym(cc_ja),
    });
    let or_zf = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Or,
        w: Width::W8,
        a: set_ja,
        b: set_jb,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    });
    let f_range = dag.intern(SymNode::CondCode {
        cc: 5,
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Const(false),
        zf: AbsFlag::Sym(or_zf),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
    });
    let zf_eq81 = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: sub_len,
        b: c81,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Zf,
    });
    let f_eq81 = dag.intern(SymNode::CondCode {
        cc: 5,
        cf: AbsFlag::Const(false),
        pf: AbsFlag::Const(false),
        zf: AbsFlag::Sym(zf_eq81),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
    });

    let r15 = dag.alu_val(Width::W64, AluOp::Add, issuer_start, der_ptr);
    let m3 = dag.mul_lo(Width::W64, false, v_iter, c3);
    let rax = dag.addr_offset(m3, 2);
    let rax_p3 = dag.addr_offset(rax, 3);

    let assumps = vec![
        Constraint::RegionValid {
            base: der_ptr,
            len: der_len,
        },
        Constraint::NoOverflowAdd {
            a: der_ptr,
            b: der_len,
        },
        Constraint::Ule { a: c1, b: der_len },
        Constraint::Ule {
            a: cert_len,
            b: der_len,
        },
        Constraint::FlagEq {
            flag_node: f_range,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: f_eq81,
            val: false,
        },
        Constraint::Ult { a: v_iter, b: c83 },
        Constraint::Ult { a: v_iter, b: c84 },
        Constraint::Ult { a: rax, b: c83 },
        Constraint::Ule { a: rax_p3, b: c83 },
        Constraint::Ult { a: v_iter, b: c27 },
        Constraint::Ult { a: m3, b: c83 },
        Constraint::Ult { a: rax, b: c84 },
        Constraint::Ule { a: rax_p3, b: c84 },
        Constraint::Ult { a: v_iter, b: c28 },
        Constraint::Ult { a: m3, b: c84 },
    ];

    let mut regs = [AbsByte::Secret; 128];
    write_reg_local(&mut regs, 15, Width::W64, true, abs_word_from_node(r15));
    write_reg_local(&mut regs, 0, Width::W64, true, abs_word_from_node(rax));
    let regions = vec![MemRegionSpec {
        kind: RegionKind::BufferRw,
        base_node: der_ptr,
        len_node: der_len,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    for disp in [-2i64, -1i64, 0i64] {
        let mut dag_i = dag.clone();
        let mut ctx_i = ProofCtx::new(assumps.clone());
        ctx_i.import_premises_and_saturate(&mut dag_i);
        let addr = MemAddr {
            base: Some(15),
            index: Some((0, 1)),
            disp,
            rip_rel: false,
        };
        let mc = ctx_i.prove_mem_access(
            &mut dag_i,
            &regions,
            0,
            &[],
            &regs,
            addr,
            0x1000,
            Width::W8,
            true,
        );
        assert!(
            mc.is_some(),
            "expected disp={disp}(%r15,%rax,1) load to prove"
        );
        assert!(check_proof_steps(
            &dag_i.nodes,
            dag_i.num_vars,
            &assumps,
            &ctx_i.steps
        ));
    }
}

#[test]
fn test_decode_der_integer_32_neg_stack_store() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, MemAddr, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    // Exact `decode_der_integer_32 @ 0x1400458b9` stack store:
    // `%rsp = Sub(AddrVal(Var(1), 8176), 72)`, `1 <= val_len <= 32`,
    // iter 0: `%r10 = Neg(val_len)`, iter k: `%r10 = Add(Neg(val_len), v_iter)` (`v_iter < val_len`).
    let mut dag = SymDag::new(4);
    let _v0 = dag.var(0);
    let rsp_base = dag.var(1); // Var(1) = stack frame base
    let val_len = dag.var(2);
    let v_iter = dag.var(3);
    let c1 = dag.const_u64(1);
    let c32 = dag.const_u64(32);
    let c72 = dag.const_u64(72);
    let c8192 = dag.const_u64(8192);
    let rsp_hi = dag.addr_offset(rsp_base, 8176);
    let rsp_cur = dag.alu_val(Width::W64, AluOp::Sub, rsp_hi, c72);
    let neg_len = dag.unary_val(Width::W64, UnaryOp::Neg, val_len);
    let r10_iter = dag.alu_val(Width::W64, AluOp::Add, neg_len, v_iter);

    let assumps = vec![
        Constraint::NoOverflowAdd {
            a: rsp_base,
            b: c8192,
        },
        Constraint::Ule { a: c1, b: val_len },
        Constraint::Ule { a: val_len, b: c32 },
        Constraint::Ult {
            a: v_iter,
            b: val_len,
        },
    ];
    let regions = vec![MemRegionSpec {
        kind: RegionKind::StackFrame,
        base_node: rsp_base,
        len_node: c8192,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let addr = MemAddr {
        base: Some(4),
        index: Some((10, 1)),
        disp: 72,
        rip_rel: false,
    };

    for (label, r10_node) in [("iter0", neg_len), ("iterk", r10_iter)] {
        let mut dag_i = dag.clone();
        let mut ctx_i = ProofCtx::new(assumps.clone());
        ctx_i.import_premises_and_saturate(&mut dag_i);
        let mut regs = [AbsByte::Secret; 128];
        write_reg_local(&mut regs, 4, Width::W64, true, abs_word_from_node(rsp_cur));
        write_reg_local(
            &mut regs,
            10,
            Width::W64,
            true,
            abs_word_from_node(r10_node),
        );
        let mc = ctx_i.prove_mem_access(
            &mut dag_i,
            &regions,
            0,
            &[],
            &regs,
            addr,
            0x1000,
            Width::W8,
            false,
        );
        assert!(
            mc.is_some(),
            "expected {label} 0x48(%rsp,%r10,1) store to prove"
        );
        assert!(check_proof_steps(
            &dag_i.nodes,
            dag_i.num_vars,
            &assumps,
            &ctx_i.steps
        ));
    }
}

#[test]
fn test_sub_sub_telescoping_cancellation() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    // Exact `decode_der_integer_32 @ 0x1400458b4` bounds check:
    // `AddrVal(Sub(ilen, v_iter), Sub(31, ilen), 1, 0) < 32` when `v_iter < ilen - 1 <= 32`.
    let mut dag = SymDag::new(2);
    let ilen = dag.var(0);
    let v_iter = dag.var(1);
    let c31 = dag.const_u64(31);
    let c32 = dag.const_u64(32);
    let c33 = dag.const_u64(33);
    let sub_iv = dag.alu_val(Width::W64, AluOp::Sub, ilen, v_iter);
    let sub_31i = dag.alu_val(Width::W64, AluOp::Sub, c31, ilen);
    let av = dag.addr_val(Some(sub_iv), Some(sub_31i), 1, 0, u64::MAX);

    let assumps = vec![
        Constraint::Ule { a: ilen, b: c33 },
        Constraint::Ult { a: v_iter, b: c32 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    let (norm, eq_n) = ctx.normalize_node(&mut dag, av);
    let expected = dag.alu_val(Width::W64, AluOp::Sub, c31, v_iter);
    assert_eq!(norm, expected);
    assert!(eq_n.is_some());
    assert!(ctx.prove_ult(&mut dag, av, c32).is_some());
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_decode_der_integer_32_sym_pos_dec_bounds() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymNode, check_proof_steps,
    };

    // Exact `decode_der_integer_32 @ 0x1400458c7` with symbolic `pos`:
    // `pos + 2 <= total`, `ilen <= total - (pos + 2)`, `2 <= ilen <= 33`,
    // `v_iter < Dec(ilen)`, `r9 = Dec(AddrVal(Sub(ilen, v_iter), pos, 1, 2)) < total`.
    let mut dag = SymDag::new(4);
    let total = dag.var(0);
    let pos = dag.var(1);
    let ilen_raw = dag.var(2);
    let v_iter = dag.var(3);
    let c1 = dag.const_u64(1);
    let c2 = dag.const_u64(2);
    let c33 = dag.const_u64(33);
    let c255 = dag.const_u64(255);
    let c256 = dag.const_u64(256);
    let ilen = dag.alu_val(Width::W64, AluOp::And, ilen_raw, c255);
    let pos_p2 = dag.addr_offset(pos, 2);
    let rem = dag.alu_val(Width::W64, AluOp::Sub, total, pos_p2);
    let dec_ilen = dag.unary_val(Width::W64, UnaryOp::Dec, ilen);
    let sub_iv = dag.alu_val(Width::W64, AluOp::Sub, ilen, v_iter);
    let av = dag.addr_val(Some(sub_iv), Some(pos), 1, 2, u64::MAX);
    let r9 = dag.unary_val(Width::W64, UnaryOp::Dec, av);

    let cf_rem = dag.intern(SymNode::AluFlag {
        bin_op: AluOp::Cmp,
        w: Width::W64,
        a: rem,
        b: ilen,
        cf_in: AbsFlagPub::Const(false),
        which: FlagId::Cf,
    });
    let cc_jb = dag.intern(SymNode::CondCode {
        cc: 2,
        cf: AbsFlag::Sym(cf_rem),
        pf: AbsFlag::Const(false),
        zf: AbsFlag::Const(false),
        sf: AbsFlag::Const(false),
        of: AbsFlag::Const(false),
    });

    let assumps = vec![
        Constraint::Ule { a: pos, b: total },
        Constraint::Ule {
            a: pos_p2,
            b: total,
        },
        Constraint::Ule { a: total, b: c256 },
        Constraint::Ule { a: c2, b: ilen },
        Constraint::Ule { a: ilen, b: c33 },
        Constraint::FlagEq {
            flag_node: cc_jb,
            val: false,
        },
        Constraint::Ult {
            a: v_iter,
            b: dec_ilen,
        },
        Constraint::Ule { a: v_iter, b: ilen },
        Constraint::Ule { a: c1, b: sub_iv },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);

    assert!(
        ctx.prove_ult(&mut dag, r9, total).is_some(),
        "expected Dec(AddrVal(Sub(ilen, v_iter), pos, 1, 2)) < total"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_verify_cert_chain_dec_ncerts_loop_bounds() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    // Part (a): Iter-0 back-edge proving `Ule(1, Dec(n_certs))` from `Ule(1, n_certs)`,
    // `Ule(n_certs, 6)`, and `FlagEq(CondCode(cc=4, Cmp(W64, Dec(n_certs), 0)), false)`.
    let mut dag = SymDag::new(2);
    let n_certs = dag.var(0);
    let idx = dag.var(1);
    let c0 = dag.const_u64(0);
    let c1 = dag.const_u64(1);
    let c5 = dag.const_u64(5);
    let c6 = dag.const_u64(6);
    let c48 = dag.const_u64(48);
    let dec_n = dag.unary_val(Width::W64, UnaryOp::Dec, n_certs);
    let mk_cc_e = |d: &mut SymDag, a: u16, b: u16| -> u16 {
        let cf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Cf,
            a,
            b,
            AbsFlagPub::Const(false),
        );
        let pf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Pf,
            a,
            b,
            AbsFlagPub::Const(false),
        );
        let zf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Zf,
            a,
            b,
            AbsFlagPub::Const(false),
        );
        let sf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Sf,
            a,
            b,
            AbsFlagPub::Const(false),
        );
        let of = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Of,
            a,
            b,
            AbsFlagPub::Const(false),
        );
        d.cond_code(
            4,
            SymFlags {
                cf: AbsFlag::Sym(cf),
                pf: AbsFlag::Sym(pf),
                af: AbsFlag::Secret,
                zf: AbsFlag::Sym(zf),
                sf: AbsFlag::Sym(sf),
                of: AbsFlag::Sym(of),
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Secret,
            },
        )
    };
    let cc_ne0 = mk_cc_e(&mut dag, dec_n, c0);
    let assumps_a = vec![
        Constraint::Ule { a: c1, b: n_certs },
        Constraint::Ule { a: n_certs, b: c6 },
        Constraint::FlagEq {
            flag_node: cc_ne0,
            val: false,
        },
    ];
    let mut ctx_a = ProofCtx::new(assumps_a.clone());
    ctx_a.import_premises_and_saturate(&mut dag);
    assert!(
        ctx_a
            .tight_const_max_of(&dag, dec_n)
            .is_some_and(|m| m <= 65536),
        "Part (a): expected tight_const_max_of(Dec(n_certs)) <= 65536, got {:?}",
        ctx_a.tight_const_max_of(&dag, dec_n)
    );
    assert!(
        ctx_a.prove_ule(&mut dag, c1, dec_n).is_some(),
        "Part (a): expected Ule(1, Dec(n_certs)) from Ne(Dec(n_certs), 0)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps_a,
        &ctx_a.steps
    ));

    // Part (b): Widened loop body at `0x140053a44` (`c_starts[idx + 1]` = `8 + idx * 8`, 8 bytes <= 48)
    // given `Ule(1, n_certs)`, `Ule(n_certs, 6)`, `Ule(idx, Dec(n_certs))`, `Ne(Dec(n_certs), idx)`.
    let cc_nei = mk_cc_e(&mut dag, dec_n, idx);
    let assumps_b = vec![
        Constraint::Ule { a: c1, b: n_certs },
        Constraint::Ule { a: n_certs, b: c6 },
        Constraint::Ule { a: idx, b: dec_n },
        Constraint::FlagEq {
            flag_node: cc_nei,
            val: false,
        },
    ];
    let mut ctx_b = ProofCtx::new(assumps_b.clone());
    ctx_b.import_premises_and_saturate(&mut dag);
    assert!(
        ctx_b.prove_ult(&mut dag, idx, c5).is_some(),
        "Part (b): expected Ult(idx, 5) from Ule(idx, Dec(n_certs)) && Ne(Dec(n_certs), idx)"
    );
    let off_end = dag.addr_val(None, Some(idx), 8, 16, u64::MAX);
    assert!(
        ctx_b.prove_ule(&mut dag, off_end, c48).is_some(),
        "Part (b): expected Ule(idx * 8 + 16, 48)"
    );
    let bv = dag.alloc_var();
    let base_reg = dag.var(bv);
    let mem_regions = vec![uws_x86_ct::symbolic::domain::MemRegionSpec {
        kind: uws_x86_ct::symbolic::domain::RegionKind::BufferRw,
        base_node: base_reg,
        len_node: c48,
        default_class: uws_x86_ct::symbolic::domain::RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let mut assumps_m = assumps_b.clone();
    assumps_m.push(Constraint::RegionValid {
        base: base_reg,
        len: c48,
    });
    assumps_m.push(Constraint::NoOverflowAdd {
        a: base_reg,
        b: c48,
    });
    let mut ctx_m = ProofCtx::new(assumps_m.clone());
    ctx_m.import_premises_and_saturate(&mut dag);
    let mut regs = [uws_x86_ct::symbolic::domain::AbsByte::Secret; 128];
    uws_ct_dag::dag::write_reg_local(
        &mut regs,
        0,
        Width::W64,
        true,
        uws_ct_dag::dag::abs_word_from_node(base_reg),
    );
    uws_ct_dag::dag::write_reg_local(
        &mut regs,
        15,
        Width::W64,
        true,
        uws_ct_dag::dag::abs_word_from_node(idx),
    );
    let addr = uws_x86_ct::isa::model::MemAddr {
        base: Some(0),
        index: Some((15, 8)),
        disp: 8,
        rip_rel: false,
    };
    let mc = ctx_m.prove_mem_access(
        &mut dag,
        &mem_regions,
        0,
        &[],
        &regs,
        addr,
        0,
        Width::W64,
        true,
    );
    assert!(
        mc.is_some(),
        "Part (b): expected prove_mem_access for (base, idx, 8) + 8 width W64 in 48-byte region"
    );
    // Part (c): Fresh DAG (no pre-existing `Const(5)`), exact `verify_tls13_cert_chain @ 0x140053a44`
    // `prove_mem_access` on `(%rax, %r15, 8) + 8` (W64) in 48-byte region.
    let mut dag3 = SymDag::new(3);
    let n_certs3 = dag3.var(0);
    let idx3 = dag3.var(1);
    let base3 = dag3.var(2);
    let c1_3 = dag3.const_u64(1);
    let c6_3 = dag3.const_u64(6);
    let c48_3 = dag3.const_u64(48);
    let dec_n3 = dag3.unary_val(Width::W64, UnaryOp::Dec, n_certs3);
    let cc_nei3 = mk_cc_e(&mut dag3, dec_n3, idx3);
    let assumps3 = vec![
        Constraint::RegionValid {
            base: base3,
            len: c48_3,
        },
        Constraint::NoOverflowAdd { a: base3, b: c48_3 },
        Constraint::Ule {
            a: c1_3,
            b: n_certs3,
        },
        Constraint::Ule {
            a: n_certs3,
            b: c6_3,
        },
        Constraint::Ule { a: idx3, b: dec_n3 },
        Constraint::FlagEq {
            flag_node: cc_nei3,
            val: false,
        },
    ];
    let mem_regions3 = vec![uws_x86_ct::symbolic::domain::MemRegionSpec {
        kind: uws_x86_ct::symbolic::domain::RegionKind::BufferRw,
        base_node: base3,
        len_node: c48_3,
        default_class: uws_x86_ct::symbolic::domain::RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let mut ctx3 = ProofCtx::new(assumps3.clone());
    ctx3.import_premises_and_saturate(&mut dag3);
    let mut regs3 = [uws_x86_ct::symbolic::domain::AbsByte::Secret; 128];
    uws_ct_dag::dag::write_reg_local(
        &mut regs3,
        0,
        Width::W64,
        true,
        uws_ct_dag::dag::abs_word_from_node(base3),
    );
    uws_ct_dag::dag::write_reg_local(
        &mut regs3,
        15,
        Width::W64,
        true,
        uws_ct_dag::dag::abs_word_from_node(idx3),
    );
    let mc3 = ctx3.prove_mem_access(
        &mut dag3,
        &mem_regions3,
        0,
        &[],
        &regs3,
        addr,
        0,
        Width::W64,
        true,
    );
    assert!(
        mc3.is_some(),
        "Part (c): expected prove_mem_access on fresh DAG (without pre-existing Const(5))"
    );
    assert!(check_proof_steps(
        &dag3.nodes,
        dag3.num_vars,
        &assumps3,
        &ctx3.steps
    ));
}

#[test]
fn test_try_complete_finished_verify_data_dyn_subslice_lb32() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    // Exact `try_complete_client_handshake @ 0x140018415..0x1400184ea`:
    // `hs_len <= 12288`, `Add(m_off, 36) == hs_len`, `dyn_off = AddrVal(m_off, hs_off + 4)`,
    // `limit = Const(hs_off + 12288)` (or `hs_off + 12288 + 64`).
    // `calls.rs:2425` needs `Ule(32, Sub(limit, dyn_off))` at depth 2!
    let mut dag = SymDag::new(2);
    let m_off = dag.var(0);
    let hs_len = dag.var(1);
    let c1 = dag.const_u64(1);
    let c32 = dag.const_u64(32);
    let c36 = dag.const_u64(36);
    let c12288 = dag.const_u64(12288);
    // Exact M2 512 KiB stack offset: `524288 - 0x74d8 + 0x4498 = 511936`, `stack_param_floor = 524224`.
    let hs_off: u64 = 511936;
    let limit = dag.const_u64(hs_off + 12288);
    let m_plus_36 = dag.alu_val(Width::W64, AluOp::Add, m_off, c36);
    let dyn_off = dag.addr_offset(m_off, hs_off + 4);
    let cl_caller = dag.alu_val(Width::W64, AluOp::Sub, limit, dyn_off);

    let cf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Cf,
        m_plus_36,
        hs_len,
        AbsFlagPub::Const(false),
    );
    let pf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Pf,
        m_plus_36,
        hs_len,
        AbsFlagPub::Const(false),
    );
    let zf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Zf,
        m_plus_36,
        hs_len,
        AbsFlagPub::Const(false),
    );
    let sf = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Sf,
        m_plus_36,
        hs_len,
        AbsFlagPub::Const(false),
    );
    let of = dag.alu_flag(
        Width::W64,
        AluOp::Cmp,
        FlagId::Of,
        m_plus_36,
        hs_len,
        AbsFlagPub::Const(false),
    );
    let cc_ne = dag.cond_code(
        5,
        SymFlags {
            cf: AbsFlag::Sym(cf),
            pf: AbsFlag::Sym(pf),
            af: AbsFlag::Secret,
            zf: AbsFlag::Sym(zf),
            sf: AbsFlag::Sym(sf),
            of: AbsFlag::Sym(of),
            df: AbsFlag::Const(false),
            if_flag: AbsFlag::Secret,
        },
    );
    let assumps = vec![
        Constraint::Ule {
            a: hs_len,
            b: c12288,
        },
        Constraint::Ult {
            a: m_off,
            b: c12288,
        },
        Constraint::FlagEq {
            flag_node: cc_ne,
            val: false,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ule_depth(&mut dag, c1, cl_caller, 2).is_some(),
        "expected Ule(1, Sub(524224, AddrVal(m_off, 511940))) at depth 2"
    );
    assert!(
        ctx.prove_ule_depth(&mut dag, c32, cl_caller, 2).is_some(),
        "expected Ule(32, Sub(524224, AddrVal(m_off, 511940))) at depth 2"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // Part 2 (exact `try_complete_client_handshake @ 0x1400184ea`):
    // `hs_len = AddrVal(old_hs_len, pt_len, 1, 0)` (not a `Var`), with `Ule(hs_len, 12288)` from
    // `FlagEq(Cmp(hs_len, 12288), false)` (`ja`) and `Eq(Add(m_off, 36), hs_len)` from
    // `FlagEq(Cmp(Add(m_off, 36), hs_len), false)` (`jne`).
    let mut dag2 = SymDag::new(3);
    let m_off2 = dag2.var(0);
    let old_hs = dag2.var(1);
    let pt_len = dag2.var(2);
    let c1_2 = dag2.const_u64(1);
    let c32_2 = dag2.const_u64(32);
    let c36_2 = dag2.const_u64(36);
    let c12288_2 = dag2.const_u64(12288);
    let hs_len2 = dag2.addr_val(Some(old_hs), Some(pt_len), 1, 0, u64::MAX);
    let hs_off2: u64 = 511800;
    let limit2 = dag2.const_u64(hs_off2 + 12288);
    let m_plus_36_2 = dag2.alu_val(Width::W64, AluOp::Add, m_off2, c36_2);
    let dyn_off2 = dag2.addr_offset(m_off2, hs_off2 + 4);
    let cl_caller2 = dag2.alu_val(Width::W64, AluOp::Sub, limit2, dyn_off2);

    let mk_cc = |d: &mut SymDag, cc: u8, lhs: u16, rhs: u16| -> u16 {
        let cf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Cf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let pf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Pf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let zf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Zf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let sf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Sf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let of = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Of,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        d.cond_code(
            cc,
            SymFlags {
                cf: AbsFlag::Sym(cf),
                pf: AbsFlag::Sym(pf),
                af: AbsFlag::Secret,
                zf: AbsFlag::Sym(zf),
                sf: AbsFlag::Sym(sf),
                of: AbsFlag::Sym(of),
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Secret,
            },
        )
    };
    let cc_ja_hs = mk_cc(&mut dag2, 7, hs_len2, c12288_2); // ja -> hs_len2 <= 12288
    let cc_jae_m = mk_cc(&mut dag2, 3, m_off2, c12288_2); // jae -> m_off2 < 12288
    let cc_ne_fin = mk_cc(&mut dag2, 5, m_plus_36_2, hs_len2); // jne -> m_off2 + 36 == hs_len2
    let assumps2 = vec![
        Constraint::FlagEq {
            flag_node: cc_ja_hs,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: cc_jae_m,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: cc_ne_fin,
            val: false,
        },
    ];
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut dag2);
    assert!(
        ctx2.prove_ule_depth(&mut dag2, c1_2, cl_caller2, 2)
            .is_some(),
        "Part 2: expected Ule(1, Sub(524088, AddrVal(m_off, 511804))) with AddrVal hs_len"
    );
    assert!(
        ctx2.prove_ule_depth(&mut dag2, c32_2, cl_caller2, 2)
            .is_some(),
        "Part 2: expected Ule(32, Sub(524088, AddrVal(m_off, 511804))) with AddrVal hs_len"
    );
    assert!(check_proof_steps(
        &dag2.nodes,
        dag2.num_vars,
        &assumps2,
        &ctx2.steps
    ));
}

#[test]
fn test_try_complete_hs_stream_inner_loop_bounds() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    let mk_cc = |d: &mut SymDag, cc: u8, lhs: u16, rhs: u16| -> u16 {
        let cf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Cf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let pf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Pf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let zf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Zf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let sf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Sf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let of = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Of,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        d.cond_code(
            cc,
            SymFlags {
                cf: AbsFlag::Sym(cf),
                pf: AbsFlag::Sym(pf),
                af: AbsFlag::Secret,
                zf: AbsFlag::Sym(zf),
                sf: AbsFlag::Sym(sf),
                of: AbsFlag::Sym(of),
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Secret,
            },
        )
    };

    // Part 1: inner loop entry `0x1400180d2..0x1400180dc`:
    // `m_off_0 <= old_hs <= 805306368`, `pt_len <= 16640`, `hs_len = pt_len + old_hs <= 12288`,
    // `Sub(hs_len, m_off_0) >= 4` ==> `AddrVal(m_off_0, 4) <= hs_len`.
    let mut dag = SymDag::new(3);
    let old_hs = dag.var(0);
    let m_off_0 = dag.var(1);
    let pt_len = dag.var(2);
    let c4 = dag.const_u64(4);
    let c12288 = dag.const_u64(12288);
    let c16640 = dag.const_u64(16640);
    let c_big = dag.const_u64(805_306_368);
    let hs_len = dag.addr_val(Some(pt_len), Some(old_hs), 1, 0, u64::MAX);
    let sub_rem = dag.alu_val(Width::W64, AluOp::Sub, hs_len, m_off_0);
    let cc_ja_hs = mk_cc(&mut dag, 7, hs_len, c12288);
    let cc_jb_4 = mk_cc(&mut dag, 2, sub_rem, c4);
    let m_plus_4 = dag.addr_offset(m_off_0, 4);
    let assumps = vec![
        Constraint::Ule {
            a: old_hs,
            b: c_big,
        },
        Constraint::Ule {
            a: m_off_0,
            b: old_hs,
        },
        Constraint::Ule {
            a: pt_len,
            b: c16640,
        },
        Constraint::FlagEq {
            flag_node: cc_ja_hs,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: cc_jb_4,
            val: false,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ule(&mut dag, m_plus_4, hs_len).is_some(),
        "Part 1: expected Ule(AddrVal(m_off_0, 4), hs_len)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // Part 2: inner loop body `0x14001813d..0x14001816b` panic branches:
    // with `Ule(hs_len, 12288)`, `Ule(AddrVal(m_off, 4), hs_len)`, `Ult(m_off, hs_len)`,
    // all four `jae` panic branches (`m_off < 12288`, `m_off + 1..3 < hs_len`) must prove strict `Ult`!
    for check_kind in 0..4u64 {
        let mut d2 = SymDag::new(3);
        let old_hs2 = d2.var(0);
        let pt_len2 = d2.var(1);
        let m_off = d2.var(2);
        let c12288_2 = d2.const_u64(12288);
        let hs_len2 = d2.addr_val(Some(pt_len2), Some(old_hs2), 1, 0, u64::MAX);
        let m4 = d2.addr_offset(m_off, 4);
        let cc_ja_hs2 = mk_cc(&mut d2, 7, hs_len2, c12288_2);
        let (lhs, rhs) = if check_kind == 0 {
            (m_off, c12288_2)
        } else {
            (d2.addr_offset(m_off, check_kind), hs_len2)
        };
        let a2 = vec![
            Constraint::FlagEq {
                flag_node: cc_ja_hs2,
                val: false,
            },
            Constraint::Ule { a: m4, b: hs_len2 },
            Constraint::Ult {
                a: m_off,
                b: hs_len2,
            },
        ];
        let mut c2 = ProofCtx::new(a2.clone());
        c2.import_premises_and_saturate(&mut d2);
        assert!(
            c2.prove_ult(&mut d2, lhs, rhs).is_some(),
            "Part 2 (check_kind={check_kind}): expected Ult for jae panic branch"
        );
        assert!(check_proof_steps(&d2.nodes, d2.num_vars, &a2, &c2.steps));
    }
}

#[test]
fn test_try_complete_cv_body_commuted_add_subslice_bound() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsFlag, AbsFlagPub, Constraint, FlagId, SymFlags, check_proof_steps,
    };

    let mk_cc = |d: &mut SymDag, cc: u8, lhs: u16, rhs: u16| -> u16 {
        let cf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Cf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let pf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Pf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let zf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Zf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let sf = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Sf,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        let of = d.alu_flag(
            Width::W64,
            AluOp::Cmp,
            FlagId::Of,
            lhs,
            rhs,
            AbsFlagPub::Const(false),
        );
        d.cond_code(
            cc,
            SymFlags {
                cf: AbsFlag::Sym(cf),
                pf: AbsFlag::Sym(pf),
                af: AbsFlag::Secret,
                zf: AbsFlag::Sym(zf),
                sf: AbsFlag::Sym(sf),
                of: AbsFlag::Sym(of),
                df: AbsFlag::Const(false),
                if_flag: AbsFlag::Secret,
            },
        )
    };

    // Exact `try_complete_client_handshake @ 0x140018199..0x140018299`:
    // `body_len = AddrVal(r11, r8, 1, 0)` (`<= 12284`, `>= 4`),
    // `msg_len = Add(Add(r8, r11), 4)` (`<= Sub(hs_len, m_off)`),
    // `hs_len <= 12288`, `m_off <= hs_len`.
    // Need `Ule(body_len, Sub(524088, AddrVal(m_off, 511804)))` at depth 2!
    let mut dag = SymDag::new(4);
    let hs_len = dag.var(0);
    let m_off = dag.var(1);
    let r11 = dag.var(2);
    let r8 = dag.var(3);
    let c4 = dag.const_u64(4);
    let c12284 = dag.const_u64(12284);
    let c12288 = dag.const_u64(12288);
    let c524088 = dag.const_u64(524088);
    let body_len = dag.addr_val(Some(r11), Some(r8), 1, 0, u64::MAX);
    let add_r8_r11 = dag.alu_val(Width::W64, AluOp::Add, r8, r11);
    let msg_len = dag.alu_val(Width::W64, AluOp::Add, add_r8_r11, c4);
    let rem = dag.alu_val(Width::W64, AluOp::Sub, hs_len, m_off);
    let dyn_off = dag.addr_offset(m_off, 511804);
    let cv_cap = dag.alu_val(Width::W64, AluOp::Sub, c524088, dyn_off);

    let cc_ja_body = mk_cc(&mut dag, 7, body_len, c12284);
    let cc_jb_msg = mk_cc(&mut dag, 2, rem, msg_len);
    let cc_jb_4 = mk_cc(&mut dag, 2, body_len, c4);
    let assumps = vec![
        Constraint::Ule {
            a: hs_len,
            b: c12288,
        },
        Constraint::Ule {
            a: m_off,
            b: hs_len,
        },
        Constraint::Ule { a: c4, b: rem },
        Constraint::FlagEq {
            flag_node: cc_ja_body,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: cc_jb_msg,
            val: false,
        },
        Constraint::FlagEq {
            flag_node: cc_jb_4,
            val: false,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ule_depth(&mut dag, body_len, cv_cap, 2).is_some(),
        "expected Ule(body_len, Sub(524088, AddrVal(m_off, 511804))) with commuted Add(r8, r11)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_nested_icmp_echo_subslice_len_bound() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, check_proof_steps};

    // Exact `handle_frame_https @ 0x14002d943 -> write_icmp_echo_reply_frame`:
    // `ip_off = AddrVal(Sub(ip_ptr, eth_base), 14)`, `ip_cap = Sub(2048, ip_off)`,
    // `echo_rel = Sub(echo_ptr, ip_ptr)`, `Ule(Add(echo_rel, echo_len), ip_cap)`.
    // With `dyn_off = Add(ip_off, echo_rel)`, `calls.rs` needs:
    // `Ule(echo_len, Sub(2048, Add(ip_off, echo_rel)))` at depth 2!
    let mut dag = SymDag::new(4);
    let eth_base = dag.var(0);
    let ip_ptr = dag.var(1);
    let echo_ptr = dag.var(2);
    let echo_len = dag.var(3);
    let c2048 = dag.const_u64(2048);
    let eth_pay = dag.addr_offset(eth_base, 14);
    let ip_sub = dag.alu_val(Width::W64, AluOp::Sub, ip_ptr, eth_pay);
    let ip_off = dag.addr_offset(ip_sub, 14);
    let ip_cap = dag.alu_val(Width::W64, AluOp::Sub, c2048, ip_off);
    let echo_rel = dag.alu_val(Width::W64, AluOp::Sub, echo_ptr, ip_ptr);
    let echo_end = dag.alu_val(Width::W64, AluOp::Add, echo_rel, echo_len);
    let dyn_off = dag.alu_val(Width::W64, AluOp::Add, ip_off, echo_rel);
    let echo_cap = dag.alu_val(Width::W64, AluOp::Sub, c2048, dyn_off);
    let expected_echo_ptr = dag.alu_val(Width::W64, AluOp::Add, eth_base, dyn_off);

    let assumps = vec![
        Constraint::Ule {
            a: ip_off,
            b: c2048,
        },
        Constraint::Ule {
            a: echo_rel,
            b: ip_cap,
        },
        Constraint::NoOverflowAdd {
            a: echo_rel,
            b: echo_len,
        },
        Constraint::Ule {
            a: echo_end,
            b: ip_cap,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ule(&mut dag, dyn_off, c2048).is_some(),
        "expected Ule(Add(ip_off, echo_rel), 2048)"
    );
    assert!(
        ctx.prove_eq(&mut dag, echo_ptr, expected_echo_ptr)
            .is_some(),
        "expected Eq(echo_ptr, Add(eth_base, Add(ip_off, echo_rel)))"
    );
    assert!(
        ctx.prove_ule_depth(&mut dag, echo_len, echo_cap, 2)
            .is_some(),
        "expected Ule(echo_len, Sub(2048, Add(ip_off, echo_rel))) at depth 2"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn test_unrolled_inc_succ_pred_ult_with_disp_rhs_and_sub_range_slack() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, MemAddr, UnaryOp, Width};
    use uws_x86_ct::symbolic::domain::{
        AbsByte, Constraint, MemRegionSpec, RegionDefault, RegionKind, check_proof_steps,
    };

    // 1) 2x-unrolled ServerHello copy loop back-edge (`build_server_handshake_flight_resumable @ 0x14003af50`):
    //    `Ult(MulLo(v_iter, 2), Add(sid_exts, 44))`, `Ne(AddrVal(MulLo(v_iter, 2), 1), rhs)`,
    //    `Ne(Inc(AddrVal(MulLo(v_iter, 2), 1)), rhs)` ==> `Ult(MulLo(AddrVal(v_iter, 1), 2), rhs)`!
    let mut dag = SymDag::new(2);
    let v_iter = dag.var(0);
    let sid_exts = dag.var(1);
    let c2 = dag.const_u64(2);
    let c44 = dag.const_u64(44);
    let m = dag.mul_lo(Width::W64, false, v_iter, c2);
    let v_iter_p1 = dag.addr_offset(v_iter, 1);
    let m_next_mul = dag.mul_lo(Width::W64, false, v_iter_p1, c2);
    let rhs = dag.alu_val(Width::W64, AluOp::Add, sid_exts, c44);
    let m_p1 = dag.addr_offset(m, 1);
    let m_p2 = dag.unary_val(Width::W64, UnaryOp::Inc, m_p1);

    let assumps = vec![
        Constraint::Ult { a: m, b: rhs },
        Constraint::Ne { a: m_p1, b: rhs },
        Constraint::Ne { a: m_p2, b: rhs },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ult(&mut dag, m_p2, rhs).is_some(),
        "expected Ult(Inc(AddrVal(MulLo(v_iter, 2), 1)), Add(sid_exts, 44))"
    );
    assert!(
        ctx.prove_ult(&mut dag, m_next_mul, rhs).is_some(),
        "expected Ult(MulLo(AddrVal(v_iter, 1), 2), Add(sid_exts, 44))"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));

    // 2) `try_infer_mem_sub_range` slack fallback: when a symbolic 1-byte store to `StackFrame`
    //    has an unprovable heuristic `tight_const_max_of` (e.g. from `Sub`), it must still infer
    //    a tight `hi <= rl - 64` (preserving saved Win64 callee-saved registers in `[rl - 64, rl)`)
    //    instead of widening `hi` all the way to `rl`.
    let mut d2 = SymDag::new(3);
    let sbase = d2.var(0);
    let rcx = d2.var(1);
    let clen = d2.var(2);
    let c53248 = d2.const_u64(53248);
    let c6144 = d2.const_u64(6144);
    let c6156 = d2.const_u64(6156);
    let c12 = d2.const_u64(12);
    let rsp_n = d2.addr_offset(sbase, 45336);
    let rcx_m12 = d2.alu_val(Width::W64, AluOp::Sub, rcx, c12);
    let assumps2 = vec![
        Constraint::NoOverflowAdd {
            a: sbase,
            b: c53248,
        },
        Constraint::Ule { a: clen, b: c6144 },
        Constraint::Ule { a: rcx, b: c6156 },
        Constraint::Ule { a: c12, b: rcx },
        Constraint::Ult {
            a: rcx_m12,
            b: clen,
        },
    ];
    let mut ctx2 = ProofCtx::new(assumps2.clone());
    ctx2.import_premises_and_saturate(&mut d2);
    let regions = vec![MemRegionSpec {
        kind: RegionKind::StackFrame,
        base_node: sbase,
        len_node: c53248,
        default_class: RegionDefault::PubUnknown,
        is_sink: false,
        is_dma: false,
    }];
    let mut regs = [AbsByte::Secret; 128];
    for k in 0..8 {
        regs[4 * 8 + k] = AbsByte::PubExpr {
            node: rsp_n,
            byte_idx: k as u8,
        };
        regs[8 + k] = AbsByte::PubExpr {
            node: rcx,
            byte_idx: k as u8,
        };
    }
    let addr = MemAddr {
        base: Some(4),
        index: Some((1, 1)),
        disp: 1559,
        rip_rel: false,
    };
    let mc = ctx2
        .prove_mem_access(&mut d2, &regions, 0, &[], &regs, addr, 0, Width::W8, false)
        .expect("expected 1-byte dynamic stack store to prove");
    let sr = mc.sub_range.expect("expected tight MemSubRangeCert");
    assert!(
        sr.hi <= 53248 - 64,
        "expected sub_range.hi <= rl - 64 (preserving saved regs), got {:?}",
        sr
    );
    assert!(check_proof_steps(
        &d2.nodes,
        d2.num_vars,
        &assumps2,
        &ctx2.steps
    ));
}

#[test]
fn test_http_extract_body_shifted_ne_back_edge_ult() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::{AluOp, Width};
    use uws_x86_ct::symbolic::domain::{Constraint, ProofRule, check_proof_steps};

    // Exact `uws_gcp_codecs::http_extract_body` `+4` shifted-`Ne` back-edge pattern:
    //   `hdr_limit <= 12288`, `i_next <= 12288`,
    //   `hdr_p4 = Add(hdr_limit, 4) == AddrVal(hdr_limit, 4)` (constant shift `+4`, no symbolic
    //   `Add(x, y)` in `eq_adj`), `Add(i_next, 4) <= hdr_p4`, and `Add(i_next, 4) != hdr_p4`.
    // Must prove `Ult(i_next, hdr_limit)` via `+4` shift cancellation (`ProofRule::AddSubOrder`)
    // in `order_ult.rs` (which requires `has_add_eq` to accept nodes constrained by
    // `Constraint::Ne` / `ult_by_rhs`), and the proof must check without `.rdata`.
    let mut dag = SymDag::new(2);
    let hdr_limit = dag.var(0);
    let i_next = dag.var(1);
    let c4 = dag.const_u64(4);
    let c12288 = dag.const_u64(12288);
    let i_next_p4 = dag.alu_val(Width::W64, AluOp::Add, i_next, c4);
    let hdr_p4 = dag.alu_val(Width::W64, AluOp::Add, hdr_limit, c4);
    let hdr_p4_av = dag.addr_offset(hdr_limit, 4);

    let assumps = vec![
        Constraint::Ule {
            a: hdr_limit,
            b: c12288,
        },
        Constraint::Ule {
            a: i_next,
            b: c12288,
        },
        Constraint::Eq {
            a: hdr_p4,
            b: hdr_p4_av,
        },
        Constraint::Ule {
            a: i_next_p4,
            b: hdr_p4,
        },
        Constraint::Ne {
            a: i_next_p4,
            b: hdr_p4,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ult(&mut dag, i_next, hdr_limit).is_some(),
        "expected Ult(i_next, hdr_limit) via shifted-Ne +4 cancellation"
    );
    assert!(
        ctx.steps
            .iter()
            .any(|st| matches!(st.rule, ProofRule::AddSubOrder { .. })),
        "expected +4 shift cancellation via ProofRule::AddSubOrder"
    );
    assert!(
        check_proof_steps(&dag.nodes, dag.num_vars, &assumps, &ctx.steps),
        "proof must pass frozen check_proof_steps (without rdata / RdataFiniteCheck)"
    );
}

#[test]
fn add_mono_across_smaller_const_ub() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::AluOp;
    let mut dag = SymDag::new(3);
    let pos = dag.var(0);
    let src_len = dag.var(1);
    let inner = dag.var(2);
    let c320 = dag.const_u64(320);
    let c360 = dag.const_u64(360);
    let c8 = dag.const_u64(8);
    let pos_plus_len = dag.alu_val(Width::W64, AluOp::Add, pos, src_len);
    let inner_plus_8 = dag.alu_val(Width::W64, AluOp::Add, inner, c8);
    let pos_plus_inner = dag.alu_val(Width::W64, AluOp::Add, pos, inner);
    let target = dag.alu_val(Width::W64, AluOp::Add, pos_plus_inner, c8);
    let assumps = vec![
        Constraint::NoOverflowAdd { a: pos, b: src_len },
        Constraint::Ule {
            a: pos_plus_len,
            b: c320,
        },
        Constraint::Ule {
            a: inner_plus_8,
            b: src_len,
        },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ule(&mut dag, target, c360).is_some(),
        "AddMono should chain Ule(pos + src_len, 320) <= 360"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}

#[test]
fn wb1_ule_to_ult_succ_pred() {
    use uws_ct_dag::dag::ProofCtx;
    use uws_x86_ct::isa::model::AluOp;
    let mut dag = SymDag::new(2);
    let pos = dag.var(0);
    let k = dag.var(1);
    let c320 = dag.const_u64(320);
    let c1 = dag.const_u64(1);
    let off = dag.alu_val(Width::W64, AluOp::Add, pos, k);
    let wb_add = dag.alu_val(Width::W64, AluOp::Add, off, c1);
    let assumps = vec![
        Constraint::NoOverflowAdd { a: off, b: c1 },
        Constraint::Ule { a: wb_add, b: c320 },
    ];
    let mut ctx = ProofCtx::new(assumps.clone());
    ctx.import_premises_and_saturate(&mut dag);
    assert!(
        ctx.prove_ult(&mut dag, off, c320).is_some(),
        "Ule(off + 1, 320) + NoOverflowAdd(off, 1) should imply Ult(off, 320)"
    );
    assert!(check_proof_steps(
        &dag.nodes,
        dag.num_vars,
        &assumps,
        &ctx.steps
    ));
}
