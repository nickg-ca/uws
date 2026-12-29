//! Symbolic expression DAG, local abstract state helpers, and self-validating
//! proof-step tactics for certificate generation (`uws_x86_ct::symbolic::bundle`).

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hash, Hasher};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

/// Fast non-cryptographic hasher (FxHash) for internal DAG / proof-step lookup tables.
/// Never exposed to untrusted input; replaces SipHash on hot `u16`/`StepKey`/`SymNode` maps.
#[derive(Default, Clone, Copy)]
pub struct FxHasher(u64);

impl FxHasher {
    const K: u64 = 0x517cc1b727220a95;
    #[inline]
    fn add_word(&mut self, w: u64) {
        self.0 = (self.0.rotate_left(5) ^ w).wrapping_mul(Self::K);
    }
}

impl Hasher for FxHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, mut bytes: &[u8]) {
        while bytes.len() >= 8 {
            let w = u64::from_ne_bytes([
                bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
            ]);
            self.add_word(w);
            bytes = &bytes[8..];
        }
        if bytes.len() >= 4 {
            let w = u32::from_ne_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as u64;
            self.add_word(w);
            bytes = &bytes[4..];
        }
        if bytes.len() >= 2 {
            let w = u16::from_ne_bytes([bytes[0], bytes[1]]) as u64;
            self.add_word(w);
            bytes = &bytes[2..];
        }
        if let Some(&b) = bytes.first() {
            self.add_word(b as u64);
        }
    }
    #[inline]
    fn write_u8(&mut self, i: u8) {
        self.add_word(i as u64);
    }
    #[inline]
    fn write_u16(&mut self, i: u16) {
        self.add_word(i as u64);
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.add_word(i as u64);
    }
    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.add_word(i);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.add_word(i as u64);
    }
}

pub type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;

/// Bijective avalanche hasher for packed `u64` step keys (`tag | a<<8 | b<<24`).
/// Unlike raw `FxHasher::write_u64`, ensures full bit dispersion in both low bits (`h1`)
/// and high 7 bits (`h2`) of `hashbrown` SwissTable control bytes.
#[derive(Default, Clone, Copy)]
struct MixHasher(u64);

impl Hasher for MixHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let mut h = FxHasher(self.0);
        h.write(bytes);
        self.0 = h.finish();
    }
    #[inline]
    fn write_u64(&mut self, x: u64) {
        let z = x.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let z = (z ^ (z >> 27)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        self.0 = z ^ (z >> 31);
    }
}

type BinStepMap = HashMap<u64, u16, BuildHasherDefault<MixHasher>>;

pub mod prof {
    use super::*;
    pub static TRY_EMIT_NS: AtomicU64 = AtomicU64::new(0);
    pub static TRY_EMIT_CNT: AtomicU64 = AtomicU64::new(0);
    pub static SAT_NS: AtomicU64 = AtomicU64::new(0);
    pub static SAT_CNT: AtomicU64 = AtomicU64::new(0);
    pub static NORM_NS: AtomicU64 = AtomicU64::new(0);
    pub static NORM_CNT: AtomicU64 = AtomicU64::new(0);
    pub static EQ_NS: AtomicU64 = AtomicU64::new(0);
    pub static EQ_CNT: AtomicU64 = AtomicU64::new(0);
    pub static ULE_NS: AtomicU64 = AtomicU64::new(0);
    pub static ULE_CNT: AtomicU64 = AtomicU64::new(0);
    pub static ULT_NS: AtomicU64 = AtomicU64::new(0);
    pub static ULT_CNT: AtomicU64 = AtomicU64::new(0);
    pub static MAX_NS: AtomicU64 = AtomicU64::new(0);
    pub static MAX_CNT: AtomicU64 = AtomicU64::new(0);
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    #[inline]
    pub fn enabled() -> bool {
        *ENABLED.get_or_init(|| std::env::var_os("M2_PROF").is_some())
    }
    #[allow(dead_code)]
    pub fn reset() {
        if !enabled() {
            return;
        }
        for a in [
            &TRY_EMIT_NS,
            &TRY_EMIT_CNT,
            &SAT_NS,
            &SAT_CNT,
            &NORM_NS,
            &NORM_CNT,
            &EQ_NS,
            &EQ_CNT,
            &ULE_NS,
            &ULE_CNT,
            &ULT_NS,
            &ULT_CNT,
            &MAX_NS,
            &MAX_CNT,
        ] {
            a.store(0, Ordering::Relaxed);
        }
    }
    #[allow(dead_code)]
    pub fn dump(label: &str) {
        if !enabled() {
            return;
        }
        eprintln!(
            "[PROF] {label}: emit={}ms({}) sat={}ms({}) norm={}ms({}) eq={}ms({}) ule={}ms({}) ult={}ms({}) max={}ms({})",
            TRY_EMIT_NS.load(Ordering::Relaxed) / 1_000_000,
            TRY_EMIT_CNT.load(Ordering::Relaxed),
            SAT_NS.load(Ordering::Relaxed) / 1_000_000,
            SAT_CNT.load(Ordering::Relaxed),
            NORM_NS.load(Ordering::Relaxed) / 1_000_000,
            NORM_CNT.load(Ordering::Relaxed),
            EQ_NS.load(Ordering::Relaxed) / 1_000_000,
            EQ_CNT.load(Ordering::Relaxed),
            ULE_NS.load(Ordering::Relaxed) / 1_000_000,
            ULE_CNT.load(Ordering::Relaxed),
            ULT_NS.load(Ordering::Relaxed) / 1_000_000,
            ULT_CNT.load(Ordering::Relaxed),
            MAX_NS.load(Ordering::Relaxed) / 1_000_000,
            MAX_CNT.load(Ordering::Relaxed),
        );
    }
    pub struct Guard<'a>(Option<(&'a AtomicU64, std::time::Instant)>);
    impl<'a> Guard<'a> {
        #[inline]
        pub fn new(ns: &'a AtomicU64, cnt: &'a AtomicU64) -> Self {
            if enabled() {
                cnt.fetch_add(1, Ordering::Relaxed);
                Self(Some((ns, std::time::Instant::now())))
            } else {
                Self(None)
            }
        }
    }
    impl<'a> Drop for Guard<'a> {
        #[inline]
        fn drop(&mut self) {
            if let Some((ns, t0)) = self.0 {
                ns.fetch_add(t0.elapsed().as_nanos() as u64, Ordering::Relaxed);
            }
        }
    }
}

mod codec_tactics;
mod range_bridge;
pub use range_bridge::*;
mod bounds;
mod disjoint;
mod eq;
mod eq_algebra;
mod flags;
mod mem_cert;
mod normalize;
mod normalize_alu;
mod order_ule;
mod order_ule_arith;
mod order_ule_helpers;
mod order_ule_mul_div;
mod order_ule_sub;
mod order_ule_sum;
mod order_ult;
mod order_ult_arith;
mod overflow;
mod saturate;
mod saturate_derive;
mod saturate_eq_ne;
mod saturate_ule;
mod saturate_ule_bounds;

use uws_x86_ct::isa::model::{AluOp, ShiftOp, UnaryOp, Width};
use uws_x86_ct::symbolic::domain::{
    AbsByte, AbsBytePub, AbsFlag, AbsFlagPub, AbsWord, Constraint, FlagId, ProofRule, SymFlags,
    SymNode, TrackedMemByte, VerifiedStep, check_constraints_wf, check_single_proof_step,
    check_single_proof_step_rdata,
};

#[inline]
fn width_tag(w: Width) -> u64 {
    match w {
        Width::W8 => 0,
        Width::W16 => 1,
        Width::W32 => 2,
        Width::W64 => 3,
    }
}

#[inline]
fn alu_op_tag(op: AluOp) -> u64 {
    match op {
        AluOp::Add => 0,
        AluOp::Or => 1,
        AluOp::Adc => 2,
        AluOp::Sbb => 3,
        AluOp::And => 4,
        AluOp::Sub => 5,
        AluOp::Xor => 6,
        AluOp::Cmp => 7,
        AluOp::Test => 8,
    }
}

#[inline]
fn unary_op_tag(op: UnaryOp) -> u64 {
    match op {
        UnaryOp::Inc => 0,
        UnaryOp::Dec => 1,
        UnaryOp::Not => 2,
        UnaryOp::Neg => 3,
    }
}

#[inline]
fn shift_op_tag(op: ShiftOp) -> u64 {
    match op {
        ShiftOp::Rol => 0,
        ShiftOp::Ror => 1,
        ShiftOp::Shl => 2,
        ShiftOp::Shr => 3,
        ShiftOp::Sar => 4,
    }
}

#[inline]
fn flag_id_tag(f: FlagId) -> u64 {
    match f {
        FlagId::Cf => 0,
        FlagId::Pf => 1,
        FlagId::Af => 2,
        FlagId::Zf => 3,
        FlagId::Sf => 4,
        FlagId::Of => 5,
    }
}

#[inline]
fn abs_flag_pub_tag(f: AbsFlagPub) -> u64 {
    match f {
        AbsFlagPub::Const(false) => 0,
        AbsFlagPub::Const(true) => 1,
        AbsFlagPub::Sym(n) => 2 | ((n as u64) << 2),
    }
}

#[inline]
fn abs_flag_tag(f: AbsFlag) -> u64 {
    match f {
        AbsFlag::Secret => 0,
        AbsFlag::Const(false) => 1,
        AbsFlag::Const(true) => 2,
        AbsFlag::Sym(n) => 3 | ((n as u64) << 2),
    }
}

#[inline]
fn abs_byte_pub_tag(b: AbsBytePub) -> u64 {
    match b {
        AbsBytePub::Const(v) => v as u64,
        AbsBytePub::SymByte { node, byte_idx } => {
            0x100 | ((byte_idx as u64) << 9) | ((node as u64) << 12)
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct SymNodeKey(SymNode);

impl Hash for SymNodeKey {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self.0 {
            SymNode::Const(v) => {
                state.write_u64(0);
                state.write_u64(v);
            }
            SymNode::Var(v) => {
                state.write_u64(1 | ((v as u64) << 8));
            }
            SymNode::AluVal {
                bin_op,
                w,
                a,
                b,
                cf_in,
            } => {
                state.write_u64(
                    2 | (alu_op_tag(bin_op) << 8)
                        | (width_tag(w) << 16)
                        | ((a as u64) << 20)
                        | ((b as u64) << 36),
                );
                state.write_u64(abs_flag_pub_tag(cf_in));
            }
            SymNode::UnaryVal { un_op, w, a } => {
                state.write_u64(
                    3 | (unary_op_tag(un_op) << 8) | (width_tag(w) << 16) | ((a as u64) << 20),
                );
            }
            SymNode::ShiftVal { sh_op, w, a, cnt } => {
                state.write_u64(
                    4 | (shift_op_tag(sh_op) << 8)
                        | (width_tag(w) << 16)
                        | ((a as u64) << 20)
                        | ((cnt as u64) << 36),
                );
            }
            SymNode::DoubleShiftVal {
                left,
                w,
                dst,
                src,
                cnt,
            } => {
                state.write_u64(
                    5 | ((left as u64) << 8)
                        | (width_tag(w) << 10)
                        | ((dst as u64) << 16)
                        | ((src as u64) << 32)
                        | ((cnt as u64) << 48),
                );
            }
            SymNode::SignExt { src_w, dst_w, a } => {
                state.write_u64(
                    6 | (width_tag(src_w) << 8) | (width_tag(dst_w) << 12) | ((a as u64) << 16),
                );
            }
            SymNode::CqoVal { w, a } => {
                state.write_u64(7 | (width_tag(w) << 8) | ((a as u64) << 16));
            }
            SymNode::AddrVal {
                base,
                index,
                scale,
                disp,
                mask,
            } => {
                let b_enc = base.map_or(u32::MAX, |x| x as u32) as u64;
                let i_enc = index.map_or(u32::MAX, |x| x as u32) as u64;
                state.write_u64(8 | ((scale as u64) << 8) | (b_enc << 16));
                state.write_u64(i_enc);
                state.write_u64(disp);
                state.write_u64(mask);
            }
            SymNode::MulLo { signed, w, a, b } => {
                state.write_u64(
                    9 | ((signed as u64) << 8)
                        | (width_tag(w) << 10)
                        | ((a as u64) << 16)
                        | ((b as u64) << 32),
                );
            }
            SymNode::MulHi { signed, w, a, b } => {
                state.write_u64(
                    10 | ((signed as u64) << 8)
                        | (width_tag(w) << 10)
                        | ((a as u64) << 16)
                        | ((b as u64) << 32),
                );
            }
            SymNode::DivQuot {
                signed,
                w,
                lo,
                hi,
                div,
            } => {
                state.write_u64(
                    11 | ((signed as u64) << 8)
                        | (width_tag(w) << 10)
                        | ((lo as u64) << 16)
                        | ((hi as u64) << 32)
                        | ((div as u64) << 48),
                );
            }
            SymNode::DivRem {
                signed,
                w,
                lo,
                hi,
                div,
            } => {
                state.write_u64(
                    12 | ((signed as u64) << 8)
                        | (width_tag(w) << 10)
                        | ((lo as u64) << 16)
                        | ((hi as u64) << 32)
                        | ((div as u64) << 48),
                );
            }
            SymNode::BitSetVal { w, a, bit_off } => {
                state.write_u64(
                    13 | (width_tag(w) << 8) | ((a as u64) << 16) | ((bit_off as u64) << 32),
                );
            }
            SymNode::Ite { cond, t_val, f_val } => {
                state.write_u64(14 | ((t_val as u64) << 16) | ((f_val as u64) << 32));
                state.write_u64(abs_flag_pub_tag(cond));
            }
            SymNode::SetccVal { cond } => {
                state.write_u64(15 | (abs_flag_pub_tag(cond) << 8));
            }
            SymNode::LoadPub { addr, w } => {
                state.write_u64(16 | (width_tag(w) << 8) | ((addr as u64) << 16));
            }
            SymNode::PackBytes {
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
            } => {
                state.write_u64(17 | (abs_byte_pub_tag(b0) << 8) ^ (abs_byte_pub_tag(b1) << 36));
                state.write_u64(abs_byte_pub_tag(b2) ^ (abs_byte_pub_tag(b3) << 32));
                state.write_u64(abs_byte_pub_tag(b4) ^ (abs_byte_pub_tag(b5) << 32));
                state.write_u64(abs_byte_pub_tag(b6) ^ (abs_byte_pub_tag(b7) << 32));
            }
            SymNode::AluFlag {
                bin_op,
                w,
                a,
                b,
                cf_in,
                which,
            } => {
                state.write_u64(
                    18 | (alu_op_tag(bin_op) << 8)
                        | (width_tag(w) << 14)
                        | (flag_id_tag(which) << 18)
                        | ((a as u64) << 24)
                        | ((b as u64) << 40),
                );
                state.write_u64(abs_flag_pub_tag(cf_in));
            }
            SymNode::UnaryFlag { un_op, w, a, which } => {
                state.write_u64(
                    19 | (unary_op_tag(un_op) << 8)
                        | (width_tag(w) << 14)
                        | (flag_id_tag(which) << 18)
                        | ((a as u64) << 24),
                );
            }
            SymNode::ShiftFlag {
                sh_op,
                w,
                a,
                cnt,
                which,
            } => {
                state.write_u64(
                    20 | (shift_op_tag(sh_op) << 8)
                        | (width_tag(w) << 14)
                        | (flag_id_tag(which) << 18)
                        | ((a as u64) << 24)
                        | ((cnt as u64) << 40),
                );
            }
            SymNode::DoubleShiftFlag {
                left,
                w,
                dst,
                src,
                cnt,
                which,
            } => {
                state.write_u64(
                    21 | ((left as u64) << 8)
                        | (width_tag(w) << 10)
                        | (flag_id_tag(which) << 14)
                        | ((dst as u64) << 20)
                        | ((src as u64) << 36),
                );
                state.write_u64(cnt as u64);
            }
            SymNode::MulOvf { signed, w, a, b } => {
                state.write_u64(
                    22 | ((signed as u64) << 8)
                        | (width_tag(w) << 10)
                        | ((a as u64) << 16)
                        | ((b as u64) << 32),
                );
            }
            SymNode::BtCf { w, a, bit_off } => {
                state.write_u64(
                    23 | (width_tag(w) << 8) | ((a as u64) << 16) | ((bit_off as u64) << 32),
                );
            }
            SymNode::CondCode {
                cc,
                cf,
                pf,
                zf,
                sf,
                of,
            } => {
                state.write_u64(24 | ((cc as u64) << 8) | (abs_flag_tag(cf) << 16));
                state.write_u64(abs_flag_tag(pf) ^ (abs_flag_tag(zf) << 32));
                state.write_u64(abs_flag_tag(sf) ^ (abs_flag_tag(of) << 32));
            }
        }
    }
}

/// Hash-consed symbolic expression DAG over `num_vars` universally quantified `u64` inputs.
#[derive(Clone, Debug)]
struct SymDagIndex {
    synced_len: usize,
    map: FxHashMap<SymNodeKey, u16>,
    /// `rhs -> indices of SymNode::AluVal { bin_op: Sub, w: W64, b: rhs, cf_in: Const(false) }`
    sub_w64_by_rhs: FxHashMap<u16, Vec<u16>>,
}

#[derive(Clone, Debug)]
pub struct SymDag {
    pub num_vars: u16,
    pub nodes: Vec<SymNode>,
    /// O(1) hash-cons lookup table (`SymNodeKey -> first node index`), synchronized with `nodes`.
    intern_map: std::cell::RefCell<SymDagIndex>,
}

#[inline]
fn record_node_aux(sub_w64_by_rhs: &mut FxHashMap<u16, Vec<u16>>, idx: u16, node: SymNode) {
    if let SymNode::AluVal {
        bin_op: AluOp::Sub,
        w: Width::W64,
        b: rhs,
        cf_in: AbsFlagPub::Const(false),
        ..
    } = node
    {
        sub_w64_by_rhs.entry(rhs).or_default().push(idx);
    }
}

#[inline]
fn unrecord_node_aux(sub_w64_by_rhs: &mut FxHashMap<u16, Vec<u16>>, idx: u16, node: SymNode) {
    if let SymNode::AluVal {
        bin_op: AluOp::Sub,
        w: Width::W64,
        b: rhs,
        cf_in: AbsFlagPub::Const(false),
        ..
    } = node
    {
        if let Some(v) = sub_w64_by_rhs.get_mut(&rhs) {
            if v.last().copied() == Some(idx) {
                v.pop();
            }
        }
    }
}

impl SymDag {
    pub fn new(num_vars: u16) -> Self {
        let mut nodes = Vec::with_capacity(256.max(num_vars as usize));
        let mut map =
            FxHashMap::with_capacity_and_hasher(256.max(num_vars as usize), Default::default());
        for v in 0..num_vars {
            let n = SymNode::Var(v);
            nodes.push(n);
            map.insert(SymNodeKey(n), v);
        }
        Self {
            num_vars,
            nodes,
            intern_map: std::cell::RefCell::new(SymDagIndex {
                synced_len: num_vars as usize,
                map,
                sub_w64_by_rhs: FxHashMap::default(),
            }),
        }
    }

    pub fn from_nodes(num_vars: u16, nodes: Vec<SymNode>) -> Self {
        let len = nodes.len();
        let mut map = FxHashMap::with_capacity_and_hasher(
            len.next_power_of_two().max(64),
            Default::default(),
        );
        let mut sub_w64_by_rhs: FxHashMap<u16, Vec<u16>> = FxHashMap::default();
        for (idx, &n) in nodes.iter().enumerate() {
            if *map.entry(SymNodeKey(n)).or_insert(idx as u16) == idx as u16 {
                record_node_aux(&mut sub_w64_by_rhs, idx as u16, n);
            }
        }
        Self {
            num_vars,
            nodes,
            intern_map: std::cell::RefCell::new(SymDagIndex {
                synced_len: len,
                map,
                sub_w64_by_rhs,
            }),
        }
    }

    #[inline]
    fn sync_index(&self, st: &mut SymDagIndex) {
        let cur = self.nodes.len();
        if st.synced_len == cur {
            return;
        }
        if st.synced_len < cur {
            for idx in st.synced_len..cur {
                let n = self.nodes[idx];
                if *st.map.entry(SymNodeKey(n)).or_insert(idx as u16) == idx as u16 {
                    record_node_aux(&mut st.sub_w64_by_rhs, idx as u16, n);
                }
            }
            st.synced_len = cur;
        } else {
            st.map.clear();
            st.sub_w64_by_rhs.clear();
            for (idx, &n) in self.nodes.iter().enumerate() {
                if *st.map.entry(SymNodeKey(n)).or_insert(idx as u16) == idx as u16 {
                    record_node_aux(&mut st.sub_w64_by_rhs, idx as u16, n);
                }
            }
            st.synced_len = cur;
        }
    }

    #[inline]
    pub fn truncate(&mut self, saved_len: usize) {
        let cur = self.nodes.len();
        if saved_len >= cur {
            return;
        }
        let st = self.intern_map.get_mut();
        if st.synced_len == cur {
            for idx in (saved_len..cur).rev() {
                let n = self.nodes[idx];
                let k = SymNodeKey(n);
                if st.map.get(&k).copied() == Some(idx as u16) {
                    st.map.remove(&k);
                    unrecord_node_aux(&mut st.sub_w64_by_rhs, idx as u16, n);
                }
            }
            st.synced_len = saved_len;
        }
        self.nodes.truncate(saved_len);
    }

    #[inline]
    pub fn truncate_vars(&mut self, saved_nodes_len: usize, saved_num_vars: u16) {
        self.truncate(saved_nodes_len);
        self.num_vars = saved_num_vars;
    }

    pub fn alloc_var(&mut self) -> u16 {
        let v = self.num_vars;
        self.num_vars = self.num_vars.checked_add(1).expect("SymDag var overflow");
        let _ = self.intern(SymNode::Var(v));
        v
    }

    #[inline]
    pub fn find(&self, node: SymNode) -> Option<u16> {
        let mut st = self.intern_map.borrow_mut();
        self.sync_index(&mut st);
        st.map.get(&SymNodeKey(node)).copied()
    }

    #[inline]
    pub(super) fn collect_sub_w64_lhs_by_rhs(
        &self,
        rhs: u16,
        exclude_lhs: u16,
        out: &mut Vec<u16>,
    ) {
        let mut st = self.intern_map.borrow_mut();
        self.sync_index(&mut st);
        if let Some(indices) = st.sub_w64_by_rhs.get(&rhs) {
            for &idx in indices {
                if let Some(SymNode::AluVal { a: cand, .. }) = self.nodes.get(idx as usize).copied()
                {
                    if cand != exclude_lhs && !out.contains(&cand) {
                        out.push(cand);
                    }
                }
            }
        }
    }

    #[inline]
    pub fn intern(&mut self, node: SymNode) -> u16 {
        let cur = self.nodes.len();
        let st = self.intern_map.get_mut();
        if st.synced_len != cur {
            if st.synced_len < cur {
                for idx in st.synced_len..cur {
                    let n = self.nodes[idx];
                    if *st.map.entry(SymNodeKey(n)).or_insert(idx as u16) == idx as u16 {
                        record_node_aux(&mut st.sub_w64_by_rhs, idx as u16, n);
                    }
                }
                st.synced_len = cur;
            } else {
                st.map.clear();
                st.sub_w64_by_rhs.clear();
                for (idx, &n) in self.nodes.iter().enumerate() {
                    if *st.map.entry(SymNodeKey(n)).or_insert(idx as u16) == idx as u16 {
                        record_node_aux(&mut st.sub_w64_by_rhs, idx as u16, n);
                    }
                }
                st.synced_len = cur;
            }
        }
        let key = SymNodeKey(node);
        if let Some(&idx) = st.map.get(&key) {
            return idx;
        }
        let idx = u16::try_from(cur).expect("SymDag node count exceeded u16::MAX");
        assert!(
            uws_x86_ct::symbolic::domain::check_node_wf(node, idx as usize, self.num_vars),
            "attempted to intern ill-formed SymNode at idx={idx} (num_vars={}): {node:?}",
            self.num_vars
        );
        self.nodes.push(node);
        st.map.insert(key, idx);
        record_node_aux(&mut st.sub_w64_by_rhs, idx, node);
        st.synced_len = cur + 1;
        idx
    }

    #[inline]
    pub fn var(&mut self, idx: u16) -> u16 {
        assert!(idx < self.num_vars, "var index out of range");
        if (idx as usize) < self.nodes.len() && self.nodes[idx as usize] == SymNode::Var(idx) {
            return idx;
        }
        self.intern(SymNode::Var(idx))
    }

    pub fn const_u64(&mut self, val: u64) -> u16 {
        self.intern(SymNode::Const(val))
    }

    pub fn alu_val(&mut self, w: Width, bin_op: AluOp, a: u16, b: u16) -> u16 {
        self.intern(SymNode::AluVal {
            bin_op,
            w,
            a,
            b,
            cf_in: AbsFlagPub::Const(false),
        })
    }

    pub fn alu_val_cf(
        &mut self,
        w: Width,
        bin_op: AluOp,
        a: u16,
        b: u16,
        cf_in: AbsFlagPub,
    ) -> u16 {
        self.intern(SymNode::AluVal {
            bin_op,
            w,
            a,
            b,
            cf_in,
        })
    }

    pub fn unary_val(&mut self, w: Width, un_op: UnaryOp, a: u16) -> u16 {
        self.intern(SymNode::UnaryVal { un_op, w, a })
    }

    pub fn shift_val(&mut self, w: Width, sh_op: ShiftOp, a: u16, cnt: u16) -> u16 {
        self.intern(SymNode::ShiftVal { sh_op, w, a, cnt })
    }

    pub fn dshift_val(&mut self, left: bool, w: Width, dst: u16, src: u16, cnt: u16) -> u16 {
        self.intern(SymNode::DoubleShiftVal {
            left,
            w,
            dst,
            src,
            cnt,
        })
    }

    pub fn sign_ext(&mut self, src_w: Width, dst_w: Width, a: u16) -> u16 {
        self.intern(SymNode::SignExt { src_w, dst_w, a })
    }

    pub fn cqo_val(&mut self, w: Width, a: u16) -> u16 {
        self.intern(SymNode::CqoVal { w, a })
    }

    pub fn mul_lo(&mut self, w: Width, signed: bool, a: u16, b: u16) -> u16 {
        self.intern(SymNode::MulLo { signed, w, a, b })
    }

    pub fn mul_hi(&mut self, w: Width, signed: bool, a: u16, b: u16) -> u16 {
        self.intern(SymNode::MulHi { signed, w, a, b })
    }

    pub fn div_quot(&mut self, signed: bool, w: Width, lo: u16, hi: u16, div: u16) -> u16 {
        self.intern(SymNode::DivQuot {
            signed,
            w,
            lo,
            hi,
            div,
        })
    }

    pub fn div_rem(&mut self, signed: bool, w: Width, lo: u16, hi: u16, div: u16) -> u16 {
        self.intern(SymNode::DivRem {
            signed,
            w,
            lo,
            hi,
            div,
        })
    }

    pub fn bit_set_val(&mut self, w: Width, a: u16, bit_off: u16) -> u16 {
        self.intern(SymNode::BitSetVal { w, a, bit_off })
    }

    pub fn setcc_val(&mut self, cond: AbsFlagPub) -> u16 {
        self.intern(SymNode::SetccVal { cond })
    }

    pub fn load_pub(&mut self, addr: u16, w: Width) -> u16 {
        self.intern(SymNode::LoadPub { addr, w })
    }

    pub fn addr_val(
        &mut self,
        base: Option<u16>,
        index: Option<u16>,
        scale: u8,
        disp: u64,
        mask: u64,
    ) -> u16 {
        let _ = self.const_u64(disp);
        if disp != 0 {
            let _ = self.const_u64(0u64.wrapping_sub(disp));
        }
        if index.is_some() {
            let _ = self.const_u64(scale as u64);
        }
        self.intern(SymNode::AddrVal {
            base,
            index,
            scale,
            disp,
            mask,
        })
    }

    pub fn addr_offset(&mut self, base: u16, disp: u64) -> u16 {
        self.addr_val(Some(base), None, 1, disp, u64::MAX)
    }

    pub fn pack_bytes(&mut self, bytes: [AbsBytePub; 8]) -> u16 {
        self.intern(SymNode::PackBytes {
            b0: bytes[0],
            b1: bytes[1],
            b2: bytes[2],
            b3: bytes[3],
            b4: bytes[4],
            b5: bytes[5],
            b6: bytes[6],
            b7: bytes[7],
        })
    }

    pub fn ite(&mut self, cond: AbsFlagPub, t_val: u16, f_val: u16) -> u16 {
        self.intern(SymNode::Ite { cond, t_val, f_val })
    }

    pub fn alu_flag(
        &mut self,
        w: Width,
        bin_op: AluOp,
        which: FlagId,
        a: u16,
        b: u16,
        cf_in: AbsFlagPub,
    ) -> u16 {
        self.intern(SymNode::AluFlag {
            bin_op,
            w,
            a,
            b,
            cf_in,
            which,
        })
    }

    pub fn unary_flag(&mut self, w: Width, un_op: UnaryOp, which: FlagId, a: u16) -> u16 {
        self.intern(SymNode::UnaryFlag { un_op, w, a, which })
    }

    pub fn shift_flag(&mut self, w: Width, sh_op: ShiftOp, which: FlagId, a: u16, cnt: u16) -> u16 {
        self.intern(SymNode::ShiftFlag {
            sh_op,
            w,
            a,
            cnt,
            which,
        })
    }

    pub fn dshift_flag(
        &mut self,
        left: bool,
        w: Width,
        which: FlagId,
        dst: u16,
        src: u16,
        cnt: u16,
    ) -> u16 {
        self.intern(SymNode::DoubleShiftFlag {
            left,
            w,
            dst,
            src,
            cnt,
            which,
        })
    }

    pub fn mul_ovf(&mut self, signed: bool, w: Width, a: u16, b: u16) -> u16 {
        self.intern(SymNode::MulOvf { signed, w, a, b })
    }

    pub fn bt_cf(&mut self, w: Width, a: u16, bit_off: u16) -> u16 {
        self.intern(SymNode::BtCf { w, a, bit_off })
    }

    pub fn cond_code(&mut self, cc: u8, sf: SymFlags) -> u16 {
        self.intern(SymNode::CondCode {
            cc,
            cf: sf.cf,
            pf: sf.pf,
            zf: sf.zf,
            sf: sf.sf,
            of: sf.of,
        })
    }

    pub fn const_of(&self, node: u16) -> Option<u64> {
        match self.nodes.get(node as usize)? {
            SymNode::Const(v) => Some(*v),
            _ => None,
        }
    }

    /// Evaluate a ground constant value if `node` is purely constant-foldable.
    pub fn eval_ground_u64(&self, node: u16) -> Option<u64> {
        match *self.nodes.get(node as usize)? {
            SymNode::Const(v) => Some(v),
            SymNode::Var(_) => None,
            SymNode::AddrVal {
                base,
                index,
                scale,
                disp,
                mask,
            } => {
                let b = match base {
                    Some(bn) => self.eval_ground_u64(bn)?,
                    None => 0,
                };
                let ix = match index {
                    Some(in_) => self.eval_ground_u64(in_)?,
                    None => 0,
                };
                let raw = b
                    .wrapping_add(ix.wrapping_mul(scale as u64))
                    .wrapping_add(disp);
                Some(raw & mask)
            }
            SymNode::AluVal {
                bin_op,
                w,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            } => {
                let m = width_mask(w);
                let va = self.eval_ground_u64(a)? & m;
                let vb = self.eval_ground_u64(b)? & m;
                match bin_op {
                    AluOp::Add => Some(va.wrapping_add(vb) & m),
                    AluOp::Sub | AluOp::Cmp => Some(va.wrapping_sub(vb) & m),
                    AluOp::And | AluOp::Test => Some((va & vb) & m),
                    AluOp::Or => Some((va | vb) & m),
                    AluOp::Xor => Some((va ^ vb) & m),
                    _ => None,
                }
            }
            SymNode::UnaryVal { un_op, w, a } => {
                let m = width_mask(w);
                let va = self.eval_ground_u64(a)? & m;
                match un_op {
                    UnaryOp::Inc => Some(va.wrapping_add(1) & m),
                    UnaryOp::Dec => Some(va.wrapping_sub(1) & m),
                    UnaryOp::Not => Some((!va) & m),
                    UnaryOp::Neg => Some(0u64.wrapping_sub(va) & m),
                }
            }
            SymNode::ShiftVal {
                sh_op,
                w: Width::W64,
                a,
                cnt,
            } => {
                let va = self.eval_ground_u64(a)?;
                let vc = (self.eval_ground_u64(cnt)? & 63) as u32;
                match sh_op {
                    ShiftOp::Shl => Some(va.wrapping_shl(vc)),
                    ShiftOp::Shr => Some(va.wrapping_shr(vc)),
                    ShiftOp::Sar => Some(((va as i64).wrapping_shr(vc)) as u64),
                    ShiftOp::Rol => Some(va.rotate_left(vc)),
                    ShiftOp::Ror => Some(va.rotate_right(vc)),
                }
            }
            SymNode::MulLo {
                w: Width::W64,
                a,
                b,
                ..
            } => Some(
                self.eval_ground_u64(a)?
                    .wrapping_mul(self.eval_ground_u64(b)?),
            ),
            SymNode::PackBytes {
                b0,
                b1,
                b2,
                b3,
                b4,
                b5,
                b6,
                b7,
            } => {
                let arr = [b0, b1, b2, b3, b4, b5, b6, b7];
                let mut acc = 0u64;
                for (i, b) in arr.iter().enumerate() {
                    match *b {
                        AbsBytePub::Const(v) => acc |= (v as u64) << (i * 8),
                        AbsBytePub::SymByte { node: n, byte_idx } => {
                            let vn = self.eval_ground_u64(n)?;
                            let bv = (vn >> ((byte_idx as usize) * 8)) & 0xff;
                            acc |= bv << (i * 8);
                        }
                    }
                }
                Some(acc)
            }
            _ => None,
        }
    }

    /// Extract `(base_node, disp)` if `node` syntactically represents `base + disp` (mod 2^64).
    pub fn as_base_plus_disp(&self, node: u16) -> (u16, u64) {
        match self.nodes.get(node as usize) {
            Some(SymNode::AddrVal {
                base: Some(b),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            }) => {
                let (root, d0) = self.as_base_plus_disp(*b);
                (root, d0.wrapping_add(*disp))
            }
            Some(SymNode::AddrVal {
                base: None,
                index: Some(ix),
                scale: 1,
                disp,
                mask: u64::MAX,
            }) => {
                let (root, d0) = self.as_base_plus_disp(*ix);
                (root, d0.wrapping_add(*disp))
            }
            Some(SymNode::AluVal {
                bin_op: AluOp::Add,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            }) => {
                if let Some(cb) = self.const_of(*b) {
                    let (root, d0) = self.as_base_plus_disp(*a);
                    return (root, d0.wrapping_add(cb));
                }
                if let Some(ca) = self.const_of(*a) {
                    let (root, d0) = self.as_base_plus_disp(*b);
                    return (root, d0.wrapping_add(ca));
                }
                (node, 0)
            }
            Some(SymNode::AluVal {
                bin_op: AluOp::Sub,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            }) => {
                if let Some(cb) = self.const_of(*b) {
                    let (root, d0) = self.as_base_plus_disp(*a);
                    return (root, d0.wrapping_sub(cb));
                }
                (node, 0)
            }
            Some(SymNode::UnaryVal {
                un_op: UnaryOp::Inc,
                w: Width::W64,
                a,
            }) => {
                let (root, d0) = self.as_base_plus_disp(*a);
                (root, d0.wrapping_add(1))
            }
            Some(SymNode::UnaryVal {
                un_op: UnaryOp::Dec,
                w: Width::W64,
                a,
            }) => {
                let (root, d0) = self.as_base_plus_disp(*a);
                (root, d0.wrapping_sub(1))
            }
            _ => (node, 0),
        }
    }
}

// ============================================================================
// Pure-Rust Local Abstract State Helpers (matching cert_step.rs without Ghost)
// ============================================================================

pub const REG_RAX: u8 = 0;
pub const REG_RCX: u8 = 1;
pub const REG_RDX: u8 = 2;
#[allow(dead_code)]
pub const REG_RBX: u8 = 3;
pub const REG_RSP: u8 = 4;
pub const REG_RBP: u8 = 5;
pub const REG_RSI: u8 = 6;
pub const REG_RDI: u8 = 7;
pub const REG_R8: u8 = 8;
pub const REG_R9: u8 = 9;
#[allow(dead_code)]
pub const REG_R10: u8 = 10;
#[allow(dead_code)]
pub const REG_R11: u8 = 11;
#[allow(dead_code)]
pub const REG_R12: u8 = 12;
#[allow(dead_code)]
pub const REG_R13: u8 = 13;
#[allow(dead_code)]
pub const REG_R14: u8 = 14;
#[allow(dead_code)]
pub const REG_R15: u8 = 15;

pub fn abs_word_const(val: u64) -> AbsWord {
    let mut bytes = [AbsByte::Const(0); 8];
    for (i, b) in bytes.iter_mut().enumerate() {
        *b = AbsByte::Const(((val >> (i * 8)) & 0xff) as u8);
    }
    AbsWord { bytes }
}

pub fn abs_word_secret() -> AbsWord {
    AbsWord {
        bytes: [AbsByte::Secret; 8],
    }
}

pub fn abs_word_from_node(node: u16) -> AbsWord {
    let mut bytes = [AbsByte::Const(0); 8];
    for (i, b) in bytes.iter_mut().enumerate() {
        *b = AbsByte::PubExpr {
            node,
            byte_idx: i as u8,
        };
    }
    AbsWord { bytes }
}

pub fn abs_word_from_node_width(node: u16, w: Width) -> AbsWord {
    let wb = w.byte_len();
    let mut bytes = [AbsByte::Const(0); 8];
    for (i, b) in bytes.iter_mut().enumerate().take(wb) {
        *b = AbsByte::PubExpr {
            node,
            byte_idx: i as u8,
        };
    }
    AbsWord { bytes }
}

/// Construct a node `n` accepted by `check_word_raw_node(..., Width::W64, n)`
/// with `eq_step: None` directly from an `AbsWord`.
pub fn raw_word_node_w64_from_word(dag: &mut SymDag, aw: AbsWord) -> Option<u16> {
    if let AbsByte::PubExpr {
        node: n,
        byte_idx: 0,
    } = aw.bytes[0]
    {
        let mut all_match = true;
        for i in 1..8 {
            if aw.bytes[i]
                != (AbsByte::PubExpr {
                    node: n,
                    byte_idx: i as u8,
                })
            {
                all_match = false;
                break;
            }
        }
        if all_match {
            return Some(n);
        }
    }
    let mut all_const = true;
    let mut packed: u64 = 0;
    let mut pub_bytes = [AbsBytePub::Const(0); 8];
    for i in 0..8 {
        match aw.bytes[i] {
            AbsByte::Secret | AbsByte::Param(_) | AbsByte::CallerXmm(_) => return None,
            AbsByte::Const(c) => {
                packed |= (c as u64) << (i * 8);
                pub_bytes[i] = AbsBytePub::Const(c);
            }
            AbsByte::PubExpr { node, byte_idx } => {
                all_const = false;
                pub_bytes[i] = AbsBytePub::SymByte { node, byte_idx };
            }
        }
    }
    if all_const {
        Some(dag.const_u64(packed))
    } else {
        Some(dag.pack_bytes(pub_bytes))
    }
}

/// Construct a node `n` accepted by `check_word_raw_node(..., Width::W64, n)`
/// with `eq_step: None` (used for `MemAddr` base/index in `prove_mem_access` and `Lea`).
pub fn raw_word_node_w64(dag: &mut SymDag, regs: &[AbsByte; 128], reg: u8) -> Option<u16> {
    raw_word_node_w64_from_word(dag, read_reg_local(regs, reg, Width::W64, true))
}

/// Extract a zero-extended 32-bit public register word iff bytes `4..8` are all `Const(0)`
/// and bytes `0..4` are all public (`Const` or `PubExpr`).
pub fn raw_word_node_w32(dag: &mut SymDag, regs: &[AbsByte; 128], reg: u8) -> Option<u16> {
    let base = (reg as usize) * 8;
    for k in 4..8 {
        if regs[base + k] != AbsByte::Const(0) {
            return None;
        }
    }
    if let AbsByte::PubExpr {
        node: n,
        byte_idx: 0,
    } = regs[base]
    {
        if (1..4).all(|i| {
            regs[base + i]
                == (AbsByte::PubExpr {
                    node: n,
                    byte_idx: i as u8,
                })
        }) {
            return Some(n);
        }
    }
    let mut all_const = true;
    let mut packed: u64 = 0;
    let mut pub_bytes = [AbsBytePub::Const(0); 8];
    for i in 0..4 {
        match regs[base + i] {
            AbsByte::Secret | AbsByte::Param(_) | AbsByte::CallerXmm(_) => return None,
            AbsByte::Const(c) => {
                packed |= (c as u64) << (i * 8);
                pub_bytes[i] = AbsBytePub::Const(c);
            }
            AbsByte::PubExpr { node, byte_idx } => {
                all_const = false;
                pub_bytes[i] = AbsBytePub::SymByte { node, byte_idx };
            }
        }
    }
    if all_const {
        Some(dag.const_u64(packed))
    } else {
        Some(dag.pack_bytes(pub_bytes))
    }
}

pub fn read_reg_local(regs: &[AbsByte; 128], reg: u8, w: Width, has_rex: bool) -> AbsWord {
    let mut bytes = [AbsByte::Const(0); 8];
    match w {
        Width::W8 => {
            if !has_rex && (4..8).contains(&reg) {
                let base = ((reg - 4) as usize) * 8;
                bytes[0] = regs[base + 1];
            } else {
                let base = (reg as usize) * 8;
                bytes[0] = regs[base];
            }
        }
        Width::W16 => {
            let base = (reg as usize) * 8;
            bytes[0] = regs[base];
            bytes[1] = regs[base + 1];
        }
        Width::W32 => {
            let base = (reg as usize) * 8;
            bytes[..4].copy_from_slice(&regs[base..base + 4]);
        }
        Width::W64 => {
            let base = (reg as usize) * 8;
            bytes.copy_from_slice(&regs[base..base + 8]);
        }
    }
    AbsWord { bytes }
}

pub fn write_reg_local(regs: &mut [AbsByte; 128], reg: u8, w: Width, has_rex: bool, val: AbsWord) {
    match w {
        Width::W8 => {
            if !has_rex && (4..8).contains(&reg) {
                let base = ((reg - 4) as usize) * 8;
                regs[base + 1] = val.bytes[0];
            } else {
                let base = (reg as usize) * 8;
                regs[base] = val.bytes[0];
            }
        }
        Width::W16 => {
            let base = (reg as usize) * 8;
            regs[base] = val.bytes[0];
            regs[base + 1] = val.bytes[1];
        }
        Width::W32 => {
            let base = (reg as usize) * 8;
            regs[base..base + 4].copy_from_slice(&val.bytes[..4]);
            for i in 4..8 {
                regs[base + i] = AbsByte::Const(0);
            }
        }
        Width::W64 => {
            let base = (reg as usize) * 8;
            regs[base..base + 8].copy_from_slice(&val.bytes);
        }
    }
}

/// Entry register state preserving MS x64 non-volatile registers via `AbsByte::Param(slot)`
/// (`RBX`, `RBP`, `RDI`, `RSI`, `R12..R15`) and setting volatile registers to `Secret` by default,
/// with `RSP` initialized to `rsp_node`.
#[allow(dead_code)]
pub fn ms_x64_entry_regs(rsp_node: u16) -> [AbsByte; 128] {
    let mut regs = [AbsByte::Secret; 128];
    for &nv_reg in &[
        REG_RBX, REG_RBP, REG_RSI, REG_RDI, REG_R12, REG_R13, REG_R14, REG_R15,
    ] {
        let base = (nv_reg as usize) * 8;
        for b in 0..8usize {
            regs[base + b] = AbsByte::Param((base + b) as u8);
        }
    }
    write_reg_local(
        &mut regs,
        REG_RSP,
        Width::W64,
        true,
        abs_word_from_node(rsp_node),
    );
    regs
}

#[allow(dead_code)]
pub fn default_entry_flags() -> SymFlags {
    SymFlags {
        cf: AbsFlag::Secret,
        pf: AbsFlag::Secret,
        af: AbsFlag::Secret,
        zf: AbsFlag::Secret,
        sf: AbsFlag::Secret,
        of: AbsFlag::Secret,
        df: AbsFlag::Const(false),
        if_flag: AbsFlag::Secret,
    }
}

pub fn lookup_override_local(overrides: &[TrackedMemByte], r_idx: u8, off: u32) -> Option<AbsByte> {
    for item in overrides.iter().rev() {
        if item.region_idx == r_idx && item.off == off {
            return Some(item.val);
        }
    }
    None
}

pub fn set_override_local(overrides: &mut Vec<TrackedMemByte>, r_idx: u8, off: u32, val: AbsByte) {
    for item in overrides.iter_mut() {
        if item.region_idx == r_idx && item.off == off {
            item.val = val;
            return;
        }
    }
    overrides.push(TrackedMemByte {
        region_idx: r_idx,
        off,
        val,
    });
}

pub fn wipe_subrange_local(overrides: &mut Vec<TrackedMemByte>, r_idx: u8, start: u32, len: u32) {
    let end = start.saturating_add(len);
    overrides.retain(|ov| !(ov.region_idx == r_idx && ov.off >= start && ov.off < end));
}

pub fn width_mask(w: Width) -> u64 {
    match w {
        Width::W8 => 0xff,
        Width::W16 => 0xffff,
        Width::W32 => 0xffff_ffff,
        Width::W64 => u64::MAX,
    }
}

// ============================================================================
// Self-Validating Proof Context & Automated Tactics
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct StepKey(u64, u16);

#[inline]
fn pack_step_key(tag: u8, a: u16, b: u16, c: u16, d: u16) -> StepKey {
    StepKey(
        (tag as u64) | ((a as u64) << 8) | ((b as u64) << 24) | ((c as u64) << 40),
        d,
    )
}

#[inline]
fn constraint_key(c: Constraint) -> StepKey {
    match c {
        Constraint::Eq { a, b } => pack_step_key(0, a, b, 0, 0),
        Constraint::Ule { a, b } => pack_step_key(1, a, b, 0, 0),
        Constraint::Ult { a, b } => pack_step_key(2, a, b, 0, 0),
        Constraint::Ne { a, b } => pack_step_key(3, a, b, 0, 0),
        Constraint::NoOverflowAdd { a, b } => pack_step_key(4, a, b, 0, 0),
        Constraint::RegionValid { base, len } => pack_step_key(5, base, len, 0, 0),
        Constraint::Disjoint { b1, l1, b2, l2 } => pack_step_key(6, b1, l1, b2, l2),
        Constraint::FlagEq { flag_node, val } => pack_step_key(7, flag_node, val as u16, 0, 0),
        Constraint::DivValid {
            signed,
            w,
            lo,
            hi,
            div,
        } => {
            let wt: u8 = match w {
                Width::W8 => 0,
                Width::W16 => 1,
                Width::W32 => 2,
                Width::W64 => 3,
            };
            pack_step_key(8 + (wt * 2) + (signed as u8), lo, hi, div, 0)
        }
    }
}

#[inline]
fn slot_gen(gens: &[u32], idx: u16) -> u32 {
    gens.get(idx as usize).copied().unwrap_or(0)
}

#[inline]
fn constraint_bin_key(c: Constraint) -> Option<u64> {
    let (tag, a, b) = match c {
        Constraint::Eq { a, b } => (0u64, a, b),
        Constraint::Ule { a, b } => (1u64, a, b),
        Constraint::Ult { a, b } => (2u64, a, b),
        Constraint::Ne { a, b } => (3u64, a, b),
        Constraint::NoOverflowAdd { a, b } => (4u64, a, b),
        Constraint::RegionValid { base, len } => (5u64, base, len),
        Constraint::FlagEq { flag_node, val } => (7u64, flag_node, val as u16),
        Constraint::Disjoint { .. } | Constraint::DivValid { .. } => return None,
    };
    Some(tag | ((a as u64) << 8) | ((b as u64) << 24))
}

#[derive(Clone, Debug)]
pub struct ProofCtx {
    pub assumptions: Vec<Constraint>,
    pub steps: Vec<VerifiedStep>,
    bin_step_index: BinStepMap,
    ext_step_index: FxHashMap<StepKey, u16>,
    ule_by_lhs: FxHashMap<u16, Vec<u16>>,
    ule_by_rhs: FxHashMap<u16, Vec<u16>>,
    ult_by_lhs: FxHashMap<u16, Vec<u16>>,
    ult_by_rhs: FxHashMap<u16, Vec<u16>>,
    eq_adj: FxHashMap<u16, Vec<(u16, u16, bool)>>,
    ne_counts: FxHashMap<u16, u32>,
    ule_indices: Vec<u16>,
    /// `(norm_cache_gen, canon, eq_opt, canon_node_gen, eq_step_gen)`
    norm_cache: Vec<(u32, u16, Option<u16>, u32, u32)>,
    norm_cache_gen: u32,
    /// Per-node and per-step slot generations bumped on `rollback_to` so invalidation is O(delta).
    node_gens: Vec<u32>,
    node_gen_counter: u32,
    step_gens: Vec<u32>,
    step_gen_counter: u32,
    /// Incremented whenever new premises are imported or `saturate_from` derives new facts.
    /// Speculative helper steps emitted inside `prove_*` do NOT bump this epoch, so negative
    /// proof cache entries stay warm across recursive proof search instead of thrashing.
    sat_epoch: u32,
    /// Negative cache: `(goal kind, a, b) -> ((assumptions.len(), sat_epoch), depth, gen_a, gen_b)`.
    /// Affects only speed/completeness; every emitted step is still checked by `check_single_proof_step`.
    fail_cache: FxHashMap<(u8, u16, u16), ((usize, u32), u8, u32, u32)>,
    fail_cache_gc_at: usize,
    /// Active recursive proof goals `(kind, a, b)` to avoid re-entrant cycles.
    active_goals: Vec<(u8, u16, u16)>,
    /// Epoch incremented only when `Ule`, `Ult`, or `Eq` steps are added/removed (or DAG truncated).
    /// Starts at 1; 0 is reserved as the empty sentinel in `max_cache`.
    max_epoch: u32,
    /// Flat generation-stamped cache for `tight_const_max_of`: `entry[n] = (epoch, val)`.
    max_cache: std::cell::RefCell<Vec<(u32, Option<u64>)>>,
    /// Flat generation-stamped recursion scratch table for `tight_const_max_of_depth`:
    /// indexed by `(n as usize) * 3 + (depth as usize)`. Zero per-call heap allocations.
    max_memo: std::cell::RefCell<(u32, Vec<(u32, Option<u64>)>)>,
    /// Optional `.rdata` backing for `ProofRule::RdataFiniteCheck`.
    rdata_base: u64,
    rdata: Option<Arc<Vec<u8>>>,
}

impl ProofCtx {
    pub fn new(assumptions: Vec<Constraint>) -> Self {
        Self {
            assumptions,
            steps: Vec::new(),
            bin_step_index: BinStepMap::default(),
            ext_step_index: FxHashMap::default(),
            ule_by_lhs: FxHashMap::default(),
            ule_by_rhs: FxHashMap::default(),
            ult_by_lhs: FxHashMap::default(),
            ult_by_rhs: FxHashMap::default(),
            eq_adj: FxHashMap::default(),
            ne_counts: FxHashMap::default(),
            ule_indices: Vec::new(),
            norm_cache: Vec::new(),
            norm_cache_gen: 1,
            node_gens: Vec::new(),
            node_gen_counter: 1,
            step_gens: Vec::new(),
            step_gen_counter: 1,
            sat_epoch: 0,
            fail_cache: FxHashMap::default(),
            fail_cache_gc_at: 16_384,
            active_goals: Vec::new(),
            max_epoch: 1,
            max_cache: std::cell::RefCell::new(Vec::new()),
            max_memo: std::cell::RefCell::new((1, Vec::new())),
            rdata_base: 0,
            rdata: None,
        }
    }
    #[cfg_attr(not(test), allow(dead_code))]
    pub fn set_rdata(&mut self, rdata_base: u64, rdata: Arc<Vec<u8>>) {
        self.rdata_base = rdata_base;
        self.rdata = Some(rdata);
    }
    pub fn with_existing_steps(assumptions: Vec<Constraint>, steps: Vec<VerifiedStep>) -> Self {
        let mut ctx = Self {
            assumptions,
            steps: Vec::with_capacity(steps.len()),
            bin_step_index: BinStepMap::with_capacity_and_hasher(steps.len(), Default::default()),
            ext_step_index: FxHashMap::default(),
            ule_by_lhs: FxHashMap::default(),
            ule_by_rhs: FxHashMap::default(),
            ult_by_lhs: FxHashMap::default(),
            ult_by_rhs: FxHashMap::default(),
            eq_adj: FxHashMap::default(),
            ne_counts: FxHashMap::default(),
            ule_indices: Vec::new(),
            norm_cache: Vec::new(),
            norm_cache_gen: 1,
            node_gens: Vec::new(),
            node_gen_counter: 1,
            step_gens: Vec::new(),
            step_gen_counter: 1,
            sat_epoch: 0,
            fail_cache: FxHashMap::default(),
            fail_cache_gc_at: 16_384,
            active_goals: Vec::new(),
            max_epoch: 1,
            max_cache: std::cell::RefCell::new(Vec::new()),
            max_memo: std::cell::RefCell::new((1, Vec::new())),
            rdata_base: 0,
            rdata: None,
        };
        for st in steps {
            let idx = ctx.steps.len() as u16;
            ctx.index_step(idx, st.out);
            ctx.steps.push(st);
        }
        ctx
    }
    #[inline]
    pub(super) fn fail_cache_hit(&self, key: (u8, u16, u16), d: u8) -> bool {
        if let Some(&(ep, fd, ga, gb)) = self.fail_cache.get(&key) {
            if ep == self.fail_epoch()
                && d <= fd
                && ga == slot_gen(&self.node_gens, key.1)
                && gb == slot_gen(&self.node_gens, key.2)
            {
                return true;
            }
        }
        false
    }
    #[inline]
    pub(super) fn fail_cache_insert(&mut self, key: (u8, u16, u16), d: u8) {
        if self.fail_cache.len() > self.fail_cache_gc_at {
            let ng = &self.node_gens;
            let ep = self.fail_epoch();
            self.fail_cache
                .retain(|&(_, fa, fb), &mut (cep, _, ga, gb)| {
                    cep == ep && ga == slot_gen(ng, fa) && gb == slot_gen(ng, fb)
                });
            self.fail_cache_gc_at = (self.fail_cache.len().saturating_mul(2)).max(16_384);
        }
        let ga = slot_gen(&self.node_gens, key.1);
        let gb = slot_gen(&self.node_gens, key.2);
        self.fail_cache.insert(key, (self.fail_epoch(), d, ga, gb));
    }
    #[inline]
    pub(super) fn norm_cache_get(&self, node: u16) -> Option<(u16, Option<u16>)> {
        let &(g, canon, eq_opt, cg, eg) = self.norm_cache.get(node as usize)?;
        if g == self.norm_cache_gen
            && cg == slot_gen(&self.node_gens, canon)
            && match eq_opt {
                Some(si) => eg == slot_gen(&self.step_gens, si),
                None => true,
            }
        {
            Some((canon, eq_opt))
        } else {
            None
        }
    }
    #[inline]
    pub(super) fn norm_cache_set(&mut self, node: u16, canon: u16, eq_opt: Option<u16>) {
        let idx = node as usize;
        if idx >= self.norm_cache.len() {
            self.norm_cache.resize(idx + 1, (0, 0, None, 0, 0));
        }
        let cg = slot_gen(&self.node_gens, canon);
        let eg = eq_opt.map_or(0, |si| slot_gen(&self.step_gens, si));
        self.norm_cache[idx] = (self.norm_cache_gen, canon, eq_opt, cg, eg);
    }
    #[inline]
    pub(super) fn has_ne_on(&self, node: u16) -> bool {
        self.ne_counts.get(&node).copied().unwrap_or(0) > 0
    }
    #[inline]
    fn bump_max_epoch(&mut self) {
        self.max_epoch = self.max_epoch.wrapping_add(1);
        if self.max_epoch == 0 {
            self.max_epoch = 1;
            self.max_cache.get_mut().clear();
        }
    }
    #[inline]
    fn index_step(&mut self, idx: u16, out: Constraint) {
        if let Some(bk) = constraint_bin_key(out) {
            self.bin_step_index.entry(bk).or_insert(idx);
        } else {
            self.ext_step_index
                .entry(constraint_key(out))
                .or_insert(idx);
        }
        match out {
            Constraint::Ule { a, b } => {
                self.ule_by_lhs.entry(a).or_default().push(idx);
                self.ule_by_rhs.entry(b).or_default().push(idx);
                self.ule_indices.push(idx);
                self.bump_max_epoch();
            }
            Constraint::Ult { a, b } => {
                self.ult_by_lhs.entry(a).or_default().push(idx);
                self.ult_by_rhs.entry(b).or_default().push(idx);
                self.bump_max_epoch();
            }
            Constraint::Eq { a, b } if a != b => {
                self.eq_adj.entry(a).or_default().push((b, idx, true));
                self.eq_adj.entry(b).or_default().push((a, idx, false));
                self.bump_max_epoch();
            }
            Constraint::Ne { a, b } => {
                *self.ne_counts.entry(a).or_insert(0) += 1;
                if b != a {
                    *self.ne_counts.entry(b).or_insert(0) += 1;
                }
            }
            _ => {}
        }
    }
    #[inline]
    fn fail_epoch(&self) -> (usize, u32) {
        (self.assumptions.len(), self.sat_epoch)
    }
    pub fn eq_neighbors(&self, n: u16) -> Vec<u16> {
        let mut out = Vec::new();
        if let Some(edges) = self.eq_adj.get(&n) {
            for &(peer, _, _) in edges {
                if peer != n && !out.contains(&peer) {
                    out.push(peer);
                }
            }
        }
        out
    }
    pub fn rollback_to(&mut self, dag: &mut SymDag, saved_steps: usize, saved_nodes: usize) {
        if self.steps.len() <= saved_steps && dag.nodes.len() <= saved_nodes {
            return;
        }
        let old_steps = self.steps.len();
        let old_nodes = dag.nodes.len();
        let steps_popped = old_steps > saved_steps;
        let mut order_or_eq_popped = false;
        while self.steps.len() > saved_steps {
            let idx = (self.steps.len() - 1) as u16;
            let st = self.steps.pop().unwrap();
            if let Some(bk) = constraint_bin_key(st.out) {
                if self.bin_step_index.get(&bk).copied() == Some(idx) {
                    self.bin_step_index.remove(&bk);
                }
            } else {
                let k = constraint_key(st.out);
                if self.ext_step_index.get(&k).copied() == Some(idx) {
                    self.ext_step_index.remove(&k);
                }
            }
            match st.out {
                Constraint::Ule { a, b } => {
                    order_or_eq_popped = true;
                    if let Some(v) = self.ule_by_lhs.get_mut(&a) {
                        if v.last().copied() == Some(idx) {
                            v.pop();
                        }
                    }
                    if let Some(v) = self.ule_by_rhs.get_mut(&b) {
                        if v.last().copied() == Some(idx) {
                            v.pop();
                        }
                    }
                    if self.ule_indices.last().copied() == Some(idx) {
                        self.ule_indices.pop();
                    }
                }
                Constraint::Ult { a, b } => {
                    order_or_eq_popped = true;
                    if let Some(v) = self.ult_by_lhs.get_mut(&a) {
                        if v.last().copied() == Some(idx) {
                            v.pop();
                        }
                    }
                    if let Some(v) = self.ult_by_rhs.get_mut(&b) {
                        if v.last().copied() == Some(idx) {
                            v.pop();
                        }
                    }
                }
                Constraint::Eq { a, b } if a != b => {
                    order_or_eq_popped = true;
                    if let Some(v) = self.eq_adj.get_mut(&a) {
                        if v.last().is_some_and(|&(_, si, _)| si == idx) {
                            v.pop();
                        }
                    }
                    if let Some(v) = self.eq_adj.get_mut(&b) {
                        if v.last().is_some_and(|&(_, si, _)| si == idx) {
                            v.pop();
                        }
                    }
                }
                Constraint::Ne { a, b } => {
                    if let Some(c) = self.ne_counts.get_mut(&a) {
                        *c = c.saturating_sub(1);
                    }
                    if b != a {
                        if let Some(c) = self.ne_counts.get_mut(&b) {
                            *c = c.saturating_sub(1);
                        }
                    }
                }
                _ => {}
            }
        }
        if steps_popped {
            self.step_gen_counter = self.step_gen_counter.wrapping_add(1);
            if self.step_gen_counter == 0 {
                self.step_gen_counter = 1;
                self.step_gens.clear();
                self.norm_cache_gen = self.norm_cache_gen.wrapping_add(1);
                if self.norm_cache_gen == 0 {
                    self.norm_cache.clear();
                    self.norm_cache_gen = 1;
                }
            }
            if self.step_gens.len() < old_steps {
                self.step_gens.resize(old_steps, 0);
            }
            self.step_gens[saved_steps..old_steps].fill(self.step_gen_counter);
        }
        let nodes_truncated = old_nodes > saved_nodes;
        if nodes_truncated {
            dag.truncate(saved_nodes);
            self.node_gen_counter = self.node_gen_counter.wrapping_add(1);
            if self.node_gen_counter == 0 {
                self.node_gen_counter = 1;
                self.node_gens.clear();
                self.fail_cache.clear();
                self.fail_cache_gc_at = 16_384;
                self.norm_cache.clear();
            }
            if self.node_gens.len() < old_nodes {
                self.node_gens.resize(old_nodes, 0);
            }
            self.node_gens[saved_nodes..old_nodes].fill(self.node_gen_counter);
        }
        if self.norm_cache.len() > saved_nodes {
            self.norm_cache.truncate(saved_nodes);
        }
        if order_or_eq_popped || nodes_truncated {
            self.bump_max_epoch();
        }
    }
    #[inline]
    pub fn find_step(&self, target: &Constraint) -> Option<u16> {
        if let Some(bk) = constraint_bin_key(*target) {
            self.bin_step_index.get(&bk).copied()
        } else {
            self.ext_step_index.get(&constraint_key(*target)).copied()
        }
    }
    /// Prove `Eq(n, Const(val))` using known `Eq(x, Const(c))` facts in `eq_adj` plus `Congruence`
    /// and `EvalConst`. Returns `(val, eq_step_idx)` where `steps[eq_step_idx].out == Eq(n, Const(val))`.
    pub fn prove_const_under_eq(
        &mut self,
        dag: &mut SymDag,
        n: u16,
        depth: u8,
    ) -> Option<(u64, u16)> {
        if let Some(c) = dag.const_of(n) {
            return Some((c, self.emit_eq_refl(dag, n)));
        }
        if let Some(c) = dag.eval_ground_u64(n) {
            let cn = dag.const_u64(c);
            if let Some(s) = self.try_emit_ring_or_const_eq(dag, n, cn) {
                return Some((c, s));
            }
        }
        if let Some(nbrs) = self.eq_adj.get(&n).cloned() {
            for (m, step, fwd) in nbrs {
                if let Some(c) = dag.const_of(m) {
                    let s = if fwd {
                        step
                    } else {
                        self.emit_eq_sym(dag, step)?
                    };
                    return Some((c, s));
                }
            }
        }
        if depth == 0 {
            return None;
        }
        match *dag.nodes.get(n as usize)? {
            SymNode::AluVal {
                bin_op,
                w: Width::W64,
                a,
                b,
                cf_in: AbsFlagPub::Const(false),
            } => {
                let (va, eqa) = self.prove_const_under_eq(dag, a, depth - 1)?;
                let (vb, eqb) = self.prove_const_under_eq(dag, b, depth - 1)?;
                let ca = dag.const_u64(va);
                let cb = dag.const_u64(vb);
                let res = match bin_op {
                    AluOp::Add => va.wrapping_add(vb),
                    AluOp::Sub => va.wrapping_sub(vb),
                    AluOp::And => va & vb,
                    AluOp::Or => va | vb,
                    AluOp::Xor => va ^ vb,
                    _ => return None,
                };
                let rebuilt = dag.alu_val(Width::W64, bin_op, ca, cb);
                let eq_cong = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: rebuilt },
                    ProofRule::Congruence {
                        eq1: Some(eqa),
                        eq2: Some(eqb),
                        eq3: None,
                        feq: None,
                    },
                )?;
                let cres = dag.const_u64(res);
                let eq_fold = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: rebuilt,
                        b: cres,
                    },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                )?;
                let eq_tot = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: cres },
                    ProofRule::EqTrans {
                        idx1: eq_cong,
                        idx2: eq_fold,
                    },
                )?;
                Some((res, eq_tot))
            }
            SymNode::UnaryVal {
                un_op,
                w: Width::W64,
                a,
            } => {
                let (va, eqa) = self.prove_const_under_eq(dag, a, depth - 1)?;
                let ca = dag.const_u64(va);
                let res = match un_op {
                    UnaryOp::Inc => va.wrapping_add(1),
                    UnaryOp::Dec => va.wrapping_sub(1),
                    UnaryOp::Neg => 0u64.wrapping_sub(va),
                    UnaryOp::Not => !va,
                };
                let rebuilt = dag.unary_val(Width::W64, un_op, ca);
                let eq_cong = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: rebuilt },
                    ProofRule::Congruence {
                        eq1: Some(eqa),
                        eq2: None,
                        eq3: None,
                        feq: None,
                    },
                )?;
                let cres = dag.const_u64(res);
                let eq_fold = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: rebuilt,
                        b: cres,
                    },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                )?;
                let eq_tot = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: cres },
                    ProofRule::EqTrans {
                        idx1: eq_cong,
                        idx2: eq_fold,
                    },
                )?;
                Some((res, eq_tot))
            }
            SymNode::ShiftVal {
                sh_op,
                w: Width::W64,
                a,
                cnt,
            } => {
                let (va, eqa) = self.prove_const_under_eq(dag, a, depth - 1)?;
                let (vc, eqc) = self.prove_const_under_eq(dag, cnt, depth - 1)?;
                let ca = dag.const_u64(va);
                let cc = dag.const_u64(vc);
                let sc = (vc & 63) as u32;
                let res = match sh_op {
                    ShiftOp::Shl => va.wrapping_shl(sc),
                    ShiftOp::Shr => va.wrapping_shr(sc),
                    ShiftOp::Sar => ((va as i64).wrapping_shr(sc)) as u64,
                    ShiftOp::Rol => va.rotate_left(sc),
                    ShiftOp::Ror => va.rotate_right(sc),
                };
                let rebuilt = dag.shift_val(Width::W64, sh_op, ca, cc);
                let eq_cong = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: rebuilt },
                    ProofRule::Congruence {
                        eq1: Some(eqa),
                        eq2: Some(eqc),
                        eq3: None,
                        feq: None,
                    },
                )?;
                let cres = dag.const_u64(res);
                let eq_fold = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: rebuilt,
                        b: cres,
                    },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                )?;
                let eq_tot = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: cres },
                    ProofRule::EqTrans {
                        idx1: eq_cong,
                        idx2: eq_fold,
                    },
                )?;
                Some((res, eq_tot))
            }
            SymNode::MulLo {
                signed,
                w: Width::W64,
                a,
                b,
            } => {
                let (va, eqa) = self.prove_const_under_eq(dag, a, depth - 1)?;
                let (vb, eqb) = self.prove_const_under_eq(dag, b, depth - 1)?;
                let ca = dag.const_u64(va);
                let cb = dag.const_u64(vb);
                let res = va.wrapping_mul(vb);
                let rebuilt = dag.mul_lo(Width::W64, signed, ca, cb);
                let eq_cong = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: rebuilt },
                    ProofRule::Congruence {
                        eq1: Some(eqa),
                        eq2: Some(eqb),
                        eq3: None,
                        feq: None,
                    },
                )?;
                let cres = dag.const_u64(res);
                let eq_fold = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: rebuilt,
                        b: cres,
                    },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                )?;
                let eq_tot = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: cres },
                    ProofRule::EqTrans {
                        idx1: eq_cong,
                        idx2: eq_fold,
                    },
                )?;
                Some((res, eq_tot))
            }
            SymNode::AddrVal {
                base,
                index,
                scale,
                disp,
                mask,
            } => {
                let (vb, cb_opt, eqb) = match base {
                    Some(b) => {
                        let (v, eq) = self.prove_const_under_eq(dag, b, depth - 1)?;
                        (v, Some(dag.const_u64(v)), Some(eq))
                    }
                    None => (0u64, None, None),
                };
                let (vi, ci_opt, eqi) = match index {
                    Some(ix) => {
                        let (v, eq) = self.prove_const_under_eq(dag, ix, depth - 1)?;
                        (v, Some(dag.const_u64(v)), Some(eq))
                    }
                    None => (0u64, None, None),
                };
                let res = vb
                    .wrapping_add(vi.wrapping_mul(scale as u64))
                    .wrapping_add(disp)
                    & mask;
                let rebuilt = dag.addr_val(cb_opt, ci_opt, scale, disp, mask);
                let eq_cong = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: rebuilt },
                    ProofRule::Congruence {
                        eq1: eqb,
                        eq2: eqi,
                        eq3: None,
                        feq: None,
                    },
                )?;
                let cres = dag.const_u64(res);
                let eq_fold = self.try_emit(
                    dag,
                    Constraint::Eq {
                        a: rebuilt,
                        b: cres,
                    },
                    ProofRule::EvalConst {
                        eq1: None,
                        eq2: None,
                        eq3: None,
                    },
                )?;
                let eq_tot = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: cres },
                    ProofRule::EqTrans {
                        idx1: eq_cong,
                        idx2: eq_fold,
                    },
                )?;
                Some((res, eq_tot))
            }
            _ => None,
        }
    }
    /// If `n` is `AluVal(Add, rb, off)`, `UnaryVal(Inc, AluVal(Add, rb, off))`, or
    /// `AddrVal(AluVal(Add, rb, off), disp)` where `off` simplifies to a concrete constant under
    /// `eq_adj`, prove `Eq(n, AddrOffset(rb, tot))` and return `(cand, eq_step)`.
    pub fn simplify_base_off_eq(&mut self, dag: &mut SymDag, n: u16) -> Option<(u16, u16)> {
        enum Wrap {
            None,
            Inc,
            AddrDisp(u64),
        }
        let (wrap, inner) = match *dag.nodes.get(n as usize)? {
            SymNode::UnaryVal {
                un_op: UnaryOp::Inc,
                w: Width::W64,
                a,
            } => (Wrap::Inc, a),
            SymNode::AddrVal {
                base: Some(a),
                index: None,
                disp,
                mask: u64::MAX,
                ..
            } => (Wrap::AddrDisp(disp), a),
            _ => (Wrap::None, n),
        };
        let SymNode::AluVal {
            bin_op: AluOp::Add,
            w: Width::W64,
            a: rb0,
            b: off0,
            cf_in: AbsFlagPub::Const(false),
        } = *dag.nodes.get(inner as usize)?
        else {
            return None;
        };
        if dag.const_of(off0).is_some() {
            return None;
        }
        let (c_off, eq_off) = self.prove_const_under_eq(dag, off0, 4)?;
        let extra = match wrap {
            Wrap::None => 0,
            Wrap::Inc => 1,
            Wrap::AddrDisp(d) => d,
        };
        let tot = c_off.wrapping_add(extra);
        if tot >= (1u64 << 32) {
            return None;
        }
        let c_off_n = dag.const_u64(c_off);
        let add_c = dag.alu_val(Width::W64, AluOp::Add, rb0, c_off_n);
        let eq_rb = self.emit_eq_refl(dag, rb0);
        let eq_inner = self.try_emit(
            dag,
            Constraint::Eq { a: inner, b: add_c },
            ProofRule::Congruence {
                eq1: Some(eq_rb),
                eq2: Some(eq_off),
                eq3: None,
                feq: None,
            },
        )?;
        let (mid_node, eq_mid) = match wrap {
            Wrap::None => (add_c, eq_inner),
            Wrap::Inc => {
                let inc_c = dag.unary_val(Width::W64, UnaryOp::Inc, add_c);
                let eq_i = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: inc_c },
                    ProofRule::Congruence {
                        eq1: Some(eq_inner),
                        eq2: None,
                        eq3: None,
                        feq: None,
                    },
                )?;
                (inc_c, eq_i)
            }
            Wrap::AddrDisp(d) => {
                let addr_c = dag.addr_offset(add_c, d);
                let eq_i = self.try_emit(
                    dag,
                    Constraint::Eq { a: n, b: addr_c },
                    ProofRule::Congruence {
                        eq1: Some(eq_inner),
                        eq2: None,
                        eq3: None,
                        feq: None,
                    },
                )?;
                (addr_c, eq_i)
            }
        };
        let cand = if tot == 0 {
            rb0
        } else {
            dag.addr_offset(rb0, tot)
        };
        let eq_tail = self.prove_eq(dag, mid_node, cand)?;
        let eq_tot = self.chain_eq(dag, Some(eq_mid), Some(eq_tail))?;
        Some((cand, eq_tot))
    }
    pub fn try_emit(&mut self, dag: &SymDag, out: Constraint, rule: ProofRule) -> Option<u16> {
        let _g = prof::Guard::new(&prof::TRY_EMIT_NS, &prof::TRY_EMIT_CNT);
        if let Some(existing) = self.find_step(&out) {
            return Some(existing);
        }
        const MAX_PROOF_STEPS: usize = 16_384;
        if self.steps.len() >= MAX_PROOF_STEPS || self.steps.len() >= 65535 {
            return None;
        }
        if self.steps.is_empty() && !check_constraints_wf(&self.assumptions, dag.nodes.len()) {
            return None;
        }
        let idx = u16::try_from(self.steps.len()).ok()?;
        self.steps.push(VerifiedStep { out, rule });
        let accepted = if let Some(rdata) = self.rdata.as_ref() {
            check_single_proof_step_rdata(
                &dag.nodes,
                dag.num_vars,
                &self.assumptions,
                &self.steps,
                idx as usize,
                self.rdata_base,
                rdata.as_slice(),
            )
        } else {
            check_single_proof_step(
                &dag.nodes,
                dag.num_vars,
                &self.assumptions,
                &self.steps,
                idx as usize,
            )
        };
        if accepted {
            let invalidate_norm = if let Constraint::Eq { a, b } = out {
                let sym_n = match (dag.nodes.get(a as usize), dag.nodes.get(b as usize)) {
                    (Some(SymNode::Var(_) | SymNode::ShiftVal { .. }), Some(SymNode::Const(_))) => {
                        Some(a)
                    }
                    (Some(SymNode::Const(_)), Some(SymNode::Var(_) | SymNode::ShiftVal { .. })) => {
                        Some(b)
                    }
                    _ => None,
                };
                sym_n.is_some_and(|sn| {
                    dag.eval_ground_u64(sn).is_none()
                        && !self.eq_adj.get(&sn).is_some_and(|nbrs| {
                            nbrs.iter().any(|&(m, _, _)| dag.const_of(m).is_some())
                        })
                })
            } else {
                false
            };
            self.index_step(idx, out);
            if invalidate_norm {
                self.norm_cache_gen = self.norm_cache_gen.wrapping_add(1);
                if self.norm_cache_gen == 0 {
                    self.norm_cache.clear();
                    self.norm_cache_gen = 1;
                }
            }
            Some(idx)
        } else {
            self.steps.pop();
            None
        }
    }
    /// Attempts to prove `Ule`/`Ult`/`NoOverflowAdd` via `ProofRule::RdataFiniteCheck`
    /// by enumerating any bounded symbolic variable `Ult(Var(v), Const(N))` (`1 <= N <= 64`)
    /// or `Ule(Var(v), Const(M))` (`M < 64`) referenced in `out` when `out` involves `.rdata`
    /// loads or bitwise `Or`/`Xor` combinations.
    pub fn try_prove_rdata_finite(&mut self, dag: &mut SymDag, out: Constraint) -> Option<u16> {
        if self.rdata.is_none() {
            return None;
        }
        let (a, b) = match out {
            Constraint::Ule { a, b }
            | Constraint::Ult { a, b }
            | Constraint::NoOverflowAdd { a, b } => (a, b),
            _ => return None,
        };
        if let Some(existing) = self.find_step(&out) {
            return Some(existing);
        }
        let mut stack = vec![a, b];
        let mut seen = vec![false; dag.nodes.len()];
        let mut uses_finite_trigger = false;
        while let Some(idx) = stack.pop() {
            let iu = idx as usize;
            if iu >= seen.len() || seen[iu] {
                continue;
            }
            seen[iu] = true;
            match dag.nodes[iu] {
                SymNode::LoadPub { addr, .. } => {
                    uses_finite_trigger = true;
                    stack.push(addr);
                }
                SymNode::AluVal { bin_op, a, b, .. } => {
                    if matches!(bin_op, AluOp::Or | AluOp::Xor) {
                        uses_finite_trigger = true;
                    }
                    stack.push(a);
                    stack.push(b);
                }
                SymNode::MulLo { a, b, .. }
                | SymNode::MulHi { a, b, .. }
                | SymNode::AluFlag { a, b, .. } => {
                    stack.push(a);
                    stack.push(b);
                }
                SymNode::UnaryVal { a, .. }
                | SymNode::UnaryFlag { a, .. }
                | SymNode::SignExt { a, .. }
                | SymNode::CqoVal { a, .. } => {
                    stack.push(a);
                }
                SymNode::ShiftVal { a, cnt, .. } | SymNode::ShiftFlag { a, cnt, .. } => {
                    stack.push(a);
                    stack.push(cnt);
                }
                SymNode::DoubleShiftVal { dst, src, cnt, .. } => {
                    stack.push(dst);
                    stack.push(src);
                    stack.push(cnt);
                }
                SymNode::DivQuot { lo, hi, div, .. } | SymNode::DivRem { lo, hi, div, .. } => {
                    stack.push(lo);
                    stack.push(hi);
                    stack.push(div);
                }
                SymNode::AddrVal { base, index, .. } => {
                    if let Some(x) = base {
                        stack.push(x);
                    }
                    if let Some(x) = index {
                        stack.push(x);
                    }
                }
                SymNode::Ite { t_val, f_val, .. } => {
                    stack.push(t_val);
                    stack.push(f_val);
                }
                SymNode::PackBytes {
                    b0,
                    b1,
                    b2,
                    b3,
                    b4,
                    b5,
                    b6,
                    b7,
                } => {
                    for bp in [b0, b1, b2, b3, b4, b5, b6, b7] {
                        if let AbsBytePub::SymByte { node, .. } = bp {
                            stack.push(node);
                        }
                    }
                }
                _ => {}
            }
        }
        if !uses_finite_trigger {
            return None;
        }
        let mut cands: Vec<(u16, u16)> = Vec::new();
        let mut ule_cands: Vec<(u16, u16, u64)> = Vec::new();
        for (si, st) in self.steps.iter().enumerate() {
            match st.out {
                Constraint::Ult {
                    a: var_node,
                    b: lim_node,
                } => {
                    if (var_node as usize) < seen.len()
                        && seen[var_node as usize]
                        && matches!(dag.nodes.get(var_node as usize), Some(SymNode::Var(_)))
                    {
                        if let Some(SymNode::Const(n)) = dag.nodes.get(lim_node as usize) {
                            if (1..=64).contains(n) {
                                cands.push((var_node, si as u16));
                            }
                        }
                    }
                }
                Constraint::Ule {
                    a: var_node,
                    b: lim_node,
                } => {
                    if (var_node as usize) < seen.len()
                        && seen[var_node as usize]
                        && matches!(dag.nodes.get(var_node as usize), Some(SymNode::Var(_)))
                    {
                        if let Some(SymNode::Const(m)) = dag.nodes.get(lim_node as usize) {
                            if *m < 64 {
                                ule_cands.push((var_node, si as u16, *m));
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        for (var_node, limit_step) in cands {
            if let Some(s) = self.try_emit(
                dag,
                out,
                ProofRule::RdataFiniteCheck {
                    var_node,
                    limit_step,
                },
            ) {
                return Some(s);
            }
        }
        for (var_node, ule_step, m) in ule_cands {
            let cm = dag.const_u64(m);
            let cmp1 = dag.const_u64(m + 1);
            let Some(ult_c) = self.try_emit(
                dag,
                Constraint::Ult { a: cm, b: cmp1 },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            ) else {
                continue;
            };
            let Some(limit_step) = self.try_emit(
                dag,
                Constraint::Ult {
                    a: var_node,
                    b: cmp1,
                },
                ProofRule::OrderBasic {
                    p1: Some(ule_step),
                    p2: Some(ult_c),
                },
            ) else {
                continue;
            };
            if let Some(s) = self.try_emit(
                dag,
                out,
                ProofRule::RdataFiniteCheck {
                    var_node,
                    limit_step,
                },
            ) {
                return Some(s);
            }
        }
        None
    }
    /// Proves `Eq(adc_n, ax)` for the LLVM bottom-tested loop trip-count idiom
    /// `adc_n = Adc(W64, ax, Const(0), Sym(Cf(Cmp(W64, ax, Const(1)))))` whenever `1 <= ax`.
    pub fn try_prove_adc_zero_eq(&mut self, dag: &mut SymDag, adc_n: u16) -> Option<(u16, u16)> {
        let Some(SymNode::AluVal {
            bin_op: AluOp::Adc,
            w: Width::W64,
            a: ax,
            b: az,
            cf_in: AbsFlagPub::Sym(fn_c),
        }) = dag.nodes.get(adc_n as usize).copied()
        else {
            return None;
        };
        if dag.const_of(az) != Some(0) {
            return None;
        }
        if let Some(eq_s) = self.find_step(&Constraint::Eq { a: adc_n, b: ax }) {
            return Some((ax, eq_s));
        }
        let Some(SymNode::AluFlag {
            bin_op: AluOp::Cmp,
            w: Width::W64,
            a: cx,
            b: c1,
            which: FlagId::Cf,
            ..
        }) = dag.nodes.get(fn_c as usize).copied()
        else {
            return None;
        };
        if cx != ax || dag.const_of(c1) != Some(1) {
            return None;
        }
        let u_1_ax = self.prove_ule_depth(dag, c1, ax, 3).or_else(|| {
            let const_0 = dag.const_u64(0);
            let ult_0_ax = self.prove_ult_depth(dag, const_0, ax, 3)?;
            let add_0_1 = dag.alu_val(Width::W64, AluOp::Add, const_0, c1);
            let u_add_ax = self.try_emit(
                dag,
                Constraint::Ule { a: add_0_1, b: ax },
                ProofRule::SuccPredOrder {
                    p_idx: ult_0_ax,
                    const_node: c1,
                },
            )?;
            let eq_add_1 = self.try_emit(
                dag,
                Constraint::Eq { a: add_0_1, b: c1 },
                ProofRule::EvalConst {
                    eq1: None,
                    eq2: None,
                    eq3: None,
                },
            )?;
            self.try_emit(
                dag,
                Constraint::Ule { a: c1, b: ax },
                ProofRule::SubstConstraint {
                    c_idx: u_add_ax,
                    eq_idx: eq_add_1,
                },
            )
        })?;
        let feq_s = self.try_emit(
            dag,
            Constraint::FlagEq {
                flag_node: fn_c,
                val: false,
            },
            ProofRule::FlagBridge {
                p_idx: Some(u_1_ax),
                ule_a: None,
                ule_b: None,
            },
        )?;
        let eq_s = self.try_emit(
            dag,
            Constraint::Eq { a: adc_n, b: ax },
            ProofRule::FlagBridge {
                p_idx: Some(feq_s),
                ule_a: None,
                ule_b: None,
            },
        )?;
        Some((ax, eq_s))
    }

    pub fn has_direct_upper_bound(&self, n: u16) -> bool {
        self.ule_by_lhs.contains_key(&n) || self.ult_by_lhs.contains_key(&n)
    }
}
