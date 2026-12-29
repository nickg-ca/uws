//! Declarative `@ct_contract(...)` source-of-truth contract parser and builder.
//!
//! Scans `crates/{tls,net,http,gcp-codecs,kernel}/src/**/*.rs` for `/// @ct_contract(...)`
//! doc-comment declarations immediately preceding Rust `fn` items, parses the Rust
//! signature (including `Secret<T>` / `Pub<T>` wrappers and Win64 ABI slots), and
//! builds `BoundaryModuleContract` via `ContractSpecBuilder`.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use uws_ct_dag::dag::{REG_R8, REG_R9, REG_RAX, REG_RCX, REG_RDX};
use uws_ct_explorer::contracts::layout::ContractSpecBuilder;
use uws_ct_explorer::contracts::types::{
    BoundaryModuleContract, BoundaryModuleId, DeclaredFnSpec, register_source_module,
};
use uws_x86_ct::symbolic::domain::{Constraint, RegionDefault, RegionKind};

use super::super::secrecy_policy::{
    LIVE_NET_TLS_CONN_STRIDE, LIVE_TLS_CFG_BYTES, strided_secret_default_for_parent,
};
use super::registry::KernelContractEnv;

// ============================================================================
// Public Registry & Loader
// ============================================================================

#[derive(Clone, Debug)]
pub struct SourceContractRegistry {
    pub by_id: BTreeMap<BoundaryModuleId, ParsedContractDecl>,
}

static SOURCE_REGISTRY: OnceLock<Result<SourceContractRegistry, String>> = OnceLock::new();

pub fn load_source_contracts() -> Result<&'static SourceContractRegistry, String> {
    SOURCE_REGISTRY
        .get_or_init(scan_workspace_contracts)
        .as_ref()
        .map_err(|e| e.clone())
}

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("ct-contracts CARGO_MANIFEST_DIR must be <ws>/crates/ct-contracts")
        .to_path_buf()
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>) -> Result<(), String> {
    if !dir.exists() {
        return Ok(());
    }
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("read_dir {}: {e}", dir.display()))?
        .filter_map(|e| e.ok().map(|x| x.path()))
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            collect_rs_files(&p, out)?;
        } else if p.extension().is_some_and(|e| e == "rs") {
            out.push(p);
        }
    }
    Ok(())
}

fn scan_workspace_contracts() -> Result<SourceContractRegistry, String> {
    let root = workspace_root();
    let mut files = Vec::new();
    for krate in ["tls", "net", "http", "gcp-codecs", "kernel"] {
        collect_rs_files(&root.join("crates").join(krate).join("src"), &mut files)?;
    }
    let mut by_id: BTreeMap<BoundaryModuleId, ParsedContractDecl> = BTreeMap::new();
    let mut seen_names: HashSet<String> = HashSet::new();

    for path in files {
        let src = fs::read_to_string(&path).map_err(|e| format!("read {}: {e}", path.display()))?;
        let decls = scan_file_contracts(&path, &src)?;
        for decl in decls {
            if !seen_names.insert(decl.module_id.name().to_string()) {
                return Err(format!(
                    "{}:{}: duplicate @ct_contract module `{}`",
                    path.display(),
                    decl.line,
                    decl.module_id.name()
                ));
            }
            if by_id.insert(decl.module_id, decl.clone()).is_some() {
                return Err(format!(
                    "{}:{}: duplicate @ct_contract id `{}`",
                    path.display(),
                    decl.line,
                    decl.module_id.name()
                ));
            }
        }
    }
    Ok(SourceContractRegistry { by_id })
}

// ============================================================================
// Parsed Representation
// ============================================================================

#[derive(Clone, Debug)]
pub struct ParsedContractDecl {
    pub file: String,
    pub line: usize,
    pub module_id: BoundaryModuleId,
    pub spec_name: String,
    pub fn_suffix: String,
    pub sig: ParsedFnSig,
    pub dirs: ContractDirectives,
}

#[derive(Clone, Debug)]
pub struct ParsedFnSig {
    pub fn_name: String,
    pub impl_type: Option<String>,
    pub params: Vec<ParsedParam>,
    pub ret_ty: String,
}

#[derive(Clone, Debug)]
pub struct ParsedParam {
    pub name: String,
    pub ty: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BoundExpr {
    Const(u64),
    Range(u64, u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PubRangeSpec {
    Full,
    Const(u64, u64),
    ToRet(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RetDirective {
    Void,
    Bool,
    BoolM2,
    BoolU8M3,
    BoolSplit,
    U32,
    U32M3,
    U64,
    U64M3,
    Usize(u64, u64),
    OptUsize(u64, u64, bool),
    OptIpv4,
    SretNone {
        off: u32,
        width: u64,
        tag: u8,
        m3_only: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NonvolDirective {
    Default,
    Param,
    M3Param,
    Smart(u16),
    M3SecretParam,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TxModeKind {
    SinkPubSecret,
    SinkSecret,
}

#[derive(Clone, Debug, Default)]
pub struct ContractDirectives {
    pub id_name: Option<String>,
    pub name_override: Option<String>,
    pub sym_override: Option<String>,
    pub layer: Option<String>,
    pub in_m3: bool,
    pub public_only: bool,
    pub allow_out_buf: Vec<String>,
    pub no_rdata: bool,
    pub nic: bool,
    pub content: bool,
    pub globals: Vec<String>,
    pub static_args: HashMap<String, String>,
    pub secret_params: HashSet<String>,
    pub m3_secret_params: HashSet<String>,
    pub m2_secret_params: HashSet<String>,
    pub m3_stack_secret_params: HashSet<String>,
    pub pub_buf_params: HashSet<String>,
    pub secret_scalars: HashSet<String>,
    pub dae_params: HashSet<String>,
    pub dae_len: HashMap<String, BoundExpr>,
    pub len_bounds: HashMap<String, BoundExpr>,
    pub cap_overrides: HashMap<String, u64>,
    pub m3_cap_overrides: HashMap<String, u64>,
    pub range_bounds: HashMap<String, (u64, u64)>,
    pub raw_reg_params: HashSet<String>,
    pub m3_raw_reg_params: HashSet<String>,
    pub w32_params: HashSet<String>,
    pub stack_win: Option<u64>,
    pub sret_size: Option<u64>,
    pub entry_pub: Vec<(String, PubRangeSpec)>,
    pub exit_pub: Vec<(String, PubRangeSpec)>,
    pub alt_exit_pub: Vec<(String, PubRangeSpec)>,
    pub alt_untouched: Vec<String>,
    pub entry_override_u16: Vec<(String, u32)>,
    pub exit_override_u64: Vec<(String, u32)>,
    pub ret: Option<RetDirective>,
    pub nonvol: Option<NonvolDirective>,
    pub pub_alt: Option<Vec<String>>,
    pub pub_alt_m2_pub: bool,
    pub pub_out_alt: Option<String>,
    pub alias: Option<(String, String)>,
    pub rdata_alt: Vec<(String, Option<u64>)>,
    pub rdata_primary: Option<String>,
    pub opt_ptr: Option<String>,
    pub tx_modes: Option<(String, TxModeKind)>,
}

// ============================================================================
// File & Signature Scanner
// ============================================================================

fn scan_file_contracts(path: &Path, src: &str) -> Result<Vec<ParsedContractDecl>, String> {
    let lines: Vec<&str> = src.lines().collect();
    let mut out = Vec::new();
    let mut brace_depth: i32 = 0;
    let mut impl_stack: Vec<(i32, String)> = Vec::new();
    let mut in_test_mod_depth: Option<i32> = None;

    let mut i = 0;
    while i < lines.len() {
        let trimmed = lines[i].trim();

        // Track #[cfg(test)] mod tests { ... }
        if trimmed.starts_with("#[cfg(test)]") {
            let mut j = i + 1;
            while j < lines.len() && lines[j].trim().starts_with('#') {
                j += 1;
            }
            if j < lines.len() && lines[j].trim().contains("mod ") && lines[j].contains('{') {
                in_test_mod_depth = Some(brace_depth);
            }
        }

        // Track `impl ... TypeName {`
        if in_test_mod_depth.is_none()
            && !trimmed.starts_with("//")
            && (trimmed.starts_with("impl ") || trimmed.starts_with("impl<"))
            && let Some(ty) = extract_impl_type(trimmed)
        {
            let opens = count_braces(trimmed);
            if opens > 0 {
                impl_stack.push((brace_depth, ty));
            }
        }

        if let Some(attr_start) = trimmed.find("@ct_contract(")
            && trimmed.starts_with("///")
        {
            // Collect multi-line @ct_contract(...) if parens span lines.
            let mut attr_buf = trimmed[attr_start..].to_string();
            let mut k = i;
            while !parens_balanced(&attr_buf) && k + 1 < lines.len() {
                k += 1;
                let next_t = lines[k].trim().trim_start_matches("///").trim();
                attr_buf.push(' ');
                attr_buf.push_str(next_t);
            }
            let inner = extract_paren_body(&attr_buf, "@ct_contract").ok_or_else(|| {
                format!("{}:{}: malformed @ct_contract(...)", path.display(), i + 1)
            })?;

            // Advance past attributes/comments to `fn`
            let mut fn_line = k + 1;
            while fn_line < lines.len() {
                let t = lines[fn_line].trim();
                if t.is_empty() || t.starts_with("///") || t.starts_with("#[") {
                    fn_line += 1;
                } else {
                    break;
                }
            }
            if fn_line >= lines.len() {
                return Err(format!(
                    "{}:{}: @ct_contract not followed by fn",
                    path.display(),
                    i + 1
                ));
            }
            let mut sig_buf = String::new();
            let mut m = fn_line;
            while m < lines.len() {
                let t = lines[m].trim();
                sig_buf.push_str(t);
                sig_buf.push(' ');
                if t.contains('{')
                    || t.ends_with(';')
                    || t.starts_with("requires")
                    || t.starts_with("ensures")
                    || t.starts_with("where ")
                {
                    break;
                }
                m += 1;
            }

            let impl_ty = impl_stack.last().map(|(_, t)| t.as_str());
            let mut decl = parse_contract_attr(inner, &sig_buf, impl_ty)
                .map_err(|e| format!("{}:{}: {e}", path.display(), i + 1))?;
            decl.file = path.display().to_string();
            decl.line = i + 1;
            out.push(decl);
        }

        brace_depth += count_braces(lines[i]);
        while let Some((d, _)) = impl_stack.last() {
            if brace_depth <= *d {
                impl_stack.pop();
            } else {
                break;
            }
        }
        if let Some(td) = in_test_mod_depth
            && brace_depth <= td
        {
            in_test_mod_depth = None;
        }
        i += 1;
    }
    Ok(out)
}

fn count_braces(line: &str) -> i32 {
    let mut delta = 0i32;
    let mut in_str = false;
    let mut prev = '\0';
    for ch in line.chars() {
        if ch == '"' && prev != '\\' {
            in_str = !in_str;
        } else if !in_str {
            if ch == '{' {
                delta += 1;
            } else if ch == '}' {
                delta -= 1;
            }
        }
        prev = ch;
    }
    delta
}

fn parens_balanced(s: &str) -> bool {
    let mut depth = 0i32;
    let mut seen_open = false;
    for ch in s.chars() {
        if ch == '(' {
            depth += 1;
            seen_open = true;
        } else if ch == ')' {
            depth -= 1;
        }
    }
    seen_open && depth <= 0
}

fn extract_paren_body<'a>(s: &'a str, prefix: &str) -> Option<&'a str> {
    let rest = s.strip_prefix(prefix)?.trim_start();
    let rest = rest.strip_prefix('(')?;
    let mut depth = 1i32;
    for (idx, ch) in rest.char_indices() {
        if ch == '(' {
            depth += 1;
        } else if ch == ')' {
            depth -= 1;
            if depth == 0 {
                return Some(&rest[..idx]);
            }
        }
    }
    None
}

fn extract_impl_type(line: &str) -> Option<String> {
    let without_brace = line.split('{').next()?.trim();
    // Handle `impl<'a> TypeName<'a>` or `impl TypeName`
    let after_impl = without_brace.strip_prefix("impl")?.trim();
    let after_gen = if after_impl.starts_with('<') {
        skip_angle_brackets(after_impl)?
    } else {
        after_impl
    };
    let last = after_gen.split_whitespace().last()?;
    let base = last.split('<').next()?.trim();
    if base.is_empty() {
        None
    } else {
        Some(base.to_string())
    }
}

fn skip_angle_brackets(s: &str) -> Option<&str> {
    let mut depth = 0i32;
    for (idx, ch) in s.char_indices() {
        if ch == '<' {
            depth += 1;
        } else if ch == '>' {
            depth -= 1;
            if depth == 0 {
                return Some(s[idx + 1..].trim_start());
            }
        }
    }
    None
}

pub fn parse_contract_attr(
    attr_inner: &str,
    sig_src: &str,
    impl_type: Option<&str>,
) -> Result<ParsedContractDecl, String> {
    let sig = parse_fn_sig(sig_src, impl_type)?;
    let dirs = parse_directives(attr_inner)?;

    let default_suffix = if let Some(ref ty) = sig.impl_type {
        format!("{ty}::{}", sig.fn_name)
    } else {
        sig.fn_name.clone()
    };
    let fn_suffix = dirs.sym_override.clone().unwrap_or(default_suffix);
    let module_id = if let Some(ref id_name) = dirs.id_name {
        BoundaryModuleId::from_name(id_name)
            .ok_or_else(|| format!("unknown BoundaryModuleId `{id_name}`"))?
    } else {
        let mod_name = dirs.name_override.as_deref().unwrap_or(&sig.fn_name);
        let layer = dirs.layer.as_deref().unwrap_or("L1/L2");
        register_source_module(mod_name, &fn_suffix, layer, dirs.in_m3)
    };

    let spec_name = dirs
        .name_override
        .clone()
        .unwrap_or_else(|| module_id.fn_suffix().to_string());

    Ok(ParsedContractDecl {
        file: String::new(),
        line: 0,
        module_id,
        spec_name,
        fn_suffix,
        sig,
        dirs,
    })
}

fn parse_fn_sig(sig_src: &str, impl_type: Option<&str>) -> Result<ParsedFnSig, String> {
    let fn_pos = sig_src
        .find("fn ")
        .ok_or_else(|| format!("expected `fn ` in signature `{sig_src}`"))?;
    let after_fn = sig_src[fn_pos + 3..].trim_start();
    let name_end = after_fn
        .find(|c: char| c == '(' || c == '<' || c.is_whitespace())
        .ok_or_else(|| format!("cannot find fn name in `{sig_src}`"))?;
    let fn_name = after_fn[..name_end].trim().to_string();
    let mut rest = after_fn[name_end..].trim_start();
    if rest.starts_with('<') {
        rest = skip_angle_brackets(rest)
            .ok_or_else(|| format!("unbalanced generic `<...>` in `{sig_src}`"))?;
    }
    if !rest.starts_with('(') {
        return Err(format!("expected `(` after fn name `{fn_name}`"));
    }
    let params_str =
        extract_paren_body(rest, "").ok_or_else(|| format!("unbalanced `(...)` in `{fn_name}`"))?;
    let after_params = rest[params_str.len() + 2..].trim_start();

    let mut params = Vec::new();
    for raw_p in split_top_level_commas(params_str) {
        let p = raw_p.trim();
        if p.is_empty() {
            continue;
        }
        if p == "&self" || p == "self" {
            let ty = impl_type.unwrap_or("Self");
            params.push(ParsedParam {
                name: "self".to_string(),
                ty: format!("&{ty}"),
            });
            continue;
        }
        if p == "&mut self" || p == "mut self" {
            let ty = impl_type.unwrap_or("Self");
            params.push(ParsedParam {
                name: "self".to_string(),
                ty: format!("&mut {ty}"),
            });
            continue;
        }
        let colon = p
            .find(':')
            .ok_or_else(|| format!("param `{p}` missing `:` in `{fn_name}`"))?;
        let pname = p[..colon]
            .trim()
            .trim_start_matches("mut ")
            .trim()
            .to_string();
        let pty = p[colon + 1..].trim().to_string();
        if pty.starts_with("Ghost<") || pty.starts_with("Tracked<") {
            continue;
        }
        params.push(ParsedParam {
            name: pname,
            ty: pty,
        });
    }

    let ret_ty = if let Some(after_arrow) = after_params.strip_prefix("->") {
        let mut end = after_arrow.len();
        for kw in ["requires", "ensures", "decreases", "where", "{", ";"] {
            if let Some(pos) = find_top_level_keyword(after_arrow, kw) {
                end = end.min(pos);
            }
        }
        let raw_ret = after_arrow[..end].trim();
        strip_verus_named_ret(raw_ret)
    } else {
        "()".to_string()
    };

    Ok(ParsedFnSig {
        fn_name,
        impl_type: impl_type.map(|s| s.to_string()),
        params,
        ret_ty,
    })
}

fn find_top_level_keyword(s: &str, kw: &str) -> Option<usize> {
    let bytes = s.as_bytes();
    let kb = kw.as_bytes();
    let mut depth_paren = 0i32;
    let mut depth_brack = 0i32;
    let mut i = 0;
    while i + kb.len() <= bytes.len() {
        if depth_paren == 0 && depth_brack == 0 && &bytes[i..i + kb.len()] == kb {
            if kw == "{" || kw == ";" {
                return Some(i);
            }
            let left_ok = i == 0 || bytes[i - 1].is_ascii_whitespace();
            let right_ok = i + kb.len() == bytes.len()
                || bytes[i + kb.len()].is_ascii_whitespace()
                || bytes[i + kb.len()] == b'(';
            if left_ok && right_ok {
                return Some(i);
            }
        }
        match bytes[i] {
            b'(' => depth_paren += 1,
            b')' => depth_paren -= 1,
            b'[' => depth_brack += 1,
            b']' => depth_brack -= 1,
            _ => {}
        }
        i += 1;
    }
    None
}

fn strip_verus_named_ret(raw: &str) -> String {
    let t = raw.trim();
    if t.starts_with('(') && t.ends_with(')') {
        let inner = &t[1..t.len() - 1];
        if let Some(colon) = inner.find(':') {
            let lhs = inner[..colon].trim();
            if !lhs.is_empty() && lhs.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
                return inner[colon + 1..].trim().to_string();
            }
        }
    }
    t.to_string()
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth_paren = 0i32;
    let mut depth_angle = 0i32;
    let mut depth_brack = 0i32;
    let mut start = 0usize;
    let mut in_str = false;
    let mut prev = '\0';
    for (idx, ch) in s.char_indices() {
        if ch == '"' && prev != '\\' {
            in_str = !in_str;
        } else if !in_str {
            match ch {
                '(' => depth_paren += 1,
                ')' => depth_paren -= 1,
                '<' => depth_angle += 1,
                '>' if prev != '=' && prev != '-' => depth_angle -= 1,
                '[' => depth_brack += 1,
                ']' => depth_brack -= 1,
                ',' if depth_paren == 0 && depth_angle == 0 && depth_brack == 0 => {
                    out.push(&s[start..idx]);
                    start = idx + 1;
                }
                _ => {}
            }
        }
        prev = ch;
    }
    if start <= s.len() {
        out.push(&s[start..]);
    }
    out
}

// ============================================================================
// Directive Parser
// ============================================================================

fn parse_directives(inner: &str) -> Result<ContractDirectives, String> {
    let mut d = ContractDirectives::default();
    for raw_tok in split_top_level_commas(inner) {
        let tok = raw_tok.trim();
        if tok.is_empty() {
            continue;
        }
        let eq_pos = tok.find('=');
        let paren_pos = tok.find('(');
        if eq_pos.is_some() && (paren_pos.is_none() || eq_pos < paren_pos) {
            let (k, v) = tok.split_once('=').unwrap();
            let k = k.trim();
            let v = v.trim();
            match k {
                "id" => d.id_name = Some(strip_quotes(v)),
                "name" => d.name_override = Some(strip_quotes(v)),
                "sym" => d.sym_override = Some(strip_quotes(v)),
                "layer" => d.layer = Some(strip_quotes(v)),
                "stack_win" => d.stack_win = Some(parse_u64(v)?),
                "sret_size" => d.sret_size = Some(parse_u64(v)?),
                "ret" => d.ret = Some(parse_ret_directive(v)?),
                "nonvol" => d.nonvol = Some(parse_nonvol_directive(v)?),
                _ => return Err(format!("unknown @ct_contract key `{k}` in `{tok}`")),
            }
        } else if let Some(paren_pos) = tok.find('(') {
            let name = tok[..paren_pos].trim();
            let body = extract_paren_body(&tok[paren_pos..], "")
                .ok_or_else(|| format!("malformed call directive `{tok}`"))?;
            let args: Vec<&str> = split_top_level_commas(body)
                .into_iter()
                .map(|s| s.trim())
                .filter(|s| !s.is_empty())
                .collect();
            match name {
                "allow_out_buf" => d.allow_out_buf.extend(args.into_iter().map(str::to_string)),
                "globals" => d.globals.extend(args.into_iter().map(str::to_string)),
                "static_arg" => {
                    for a in args {
                        let (p, g) = a.split_once('=').ok_or_else(|| {
                            format!("static_arg expects `param = target` in `{a}`")
                        })?;
                        d.static_args
                            .insert(p.trim().to_string(), g.trim().to_string());
                    }
                }
                "secret" => d.secret_params.extend(args.into_iter().map(str::to_string)),
                "m3_secret" => d
                    .m3_secret_params
                    .extend(args.into_iter().map(str::to_string)),
                "m2_secret" => d
                    .m2_secret_params
                    .extend(args.into_iter().map(str::to_string)),
                "m3_stack_secret" => d
                    .m3_stack_secret_params
                    .extend(args.into_iter().map(str::to_string)),
                "pub_buf" => d
                    .pub_buf_params
                    .extend(args.into_iter().map(str::to_string)),
                "secret_scalar" => d
                    .secret_scalars
                    .extend(args.into_iter().map(str::to_string)),
                "dae" => d.dae_params.extend(args.into_iter().map(str::to_string)),
                "dae_len" => {
                    for a in args {
                        let (p, b) = a
                            .split_once('=')
                            .ok_or_else(|| format!("dae_len expects `param = bound` in `{a}`"))?;
                        d.dae_len
                            .insert(p.trim().to_string(), parse_bound_expr(b.trim())?);
                    }
                }
                "len" => {
                    for a in args {
                        let (p, b) = a
                            .split_once('=')
                            .ok_or_else(|| format!("len expects `param = bound` in `{a}`"))?;
                        d.len_bounds
                            .insert(p.trim().to_string(), parse_bound_expr(b.trim())?);
                    }
                }
                "cap" => {
                    for a in args {
                        let (p, b) = a
                            .split_once('=')
                            .ok_or_else(|| format!("cap expects `param = N` in `{a}`"))?;
                        d.cap_overrides
                            .insert(p.trim().to_string(), eval_const_size(b.trim())?);
                    }
                }
                "m3_cap" => {
                    for a in args {
                        let (p, b) = a
                            .split_once('=')
                            .ok_or_else(|| format!("m3_cap expects `param = N` in `{a}`"))?;
                        d.m3_cap_overrides
                            .insert(p.trim().to_string(), eval_const_size(b.trim())?);
                    }
                }
                "range" => {
                    for a in args {
                        let (p, b) = a
                            .split_once('=')
                            .ok_or_else(|| format!("range expects `param = lo..=hi` in `{a}`"))?;
                        let BoundExpr::Range(lo, hi) = parse_bound_expr(b.trim())? else {
                            return Err(format!("range expects `lo..=hi` in `{a}`"));
                        };
                        d.range_bounds.insert(p.trim().to_string(), (lo, hi));
                    }
                }
                "raw_reg" => d
                    .raw_reg_params
                    .extend(args.into_iter().map(str::to_string)),
                "m3_raw_reg" => d
                    .m3_raw_reg_params
                    .extend(args.into_iter().map(str::to_string)),
                "w32" => d.w32_params.extend(args.into_iter().map(str::to_string)),
                "entry_pub" => d.entry_pub.extend(parse_pub_range_args(&args)?),
                "exit_pub" => d.exit_pub.extend(parse_pub_range_args(&args)?),
                "alt_exit_pub" => d.alt_exit_pub.extend(parse_pub_range_args(&args)?),
                "alt_untouched" => d.alt_untouched.extend(args.into_iter().map(str::to_string)),
                "entry_override_u16" => {
                    if args.len() != 2 {
                        return Err(format!("entry_override_u16 expects 2 args in `{tok}`"));
                    }
                    d.entry_override_u16
                        .push((args[0].to_string(), parse_u64(args[1])? as u32));
                }
                "exit_override_u64" => {
                    if args.len() != 2 {
                        return Err(format!("exit_override_u64 expects 2 args in `{tok}`"));
                    }
                    d.exit_override_u64
                        .push((args[0].to_string(), parse_u64(args[1])? as u32));
                }
                "pub_alt" => d.pub_alt = Some(args.into_iter().map(str::to_string).collect()),
                "pub_out_alt" => {
                    if args.len() != 1 {
                        return Err(format!("pub_out_alt expects 1 arg in `{tok}`"));
                    }
                    d.pub_out_alt = Some(args[0].to_string());
                }
                "alias" => {
                    if args.len() != 2 {
                        return Err(format!("alias expects 2 args in `{tok}`"));
                    }
                    d.alias = Some((args[0].to_string(), args[1].to_string()));
                }
                "rdata_alt" => {
                    if args.is_empty() || args.len() > 2 {
                        return Err(format!("rdata_alt expects 1 or 2 args in `{tok}`"));
                    }
                    let max = if args.len() == 2 {
                        let (_, v) = args[1]
                            .split_once('=')
                            .ok_or_else(|| format!("rdata_alt expects `max = N` in `{tok}`"))?;
                        Some(parse_u64(v.trim())?)
                    } else {
                        None
                    };
                    d.rdata_alt.push((args[0].to_string(), max));
                }
                "rdata_primary" => {
                    if args.len() != 1 {
                        return Err(format!("rdata_primary expects 1 arg in `{tok}`"));
                    }
                    d.rdata_primary = Some(args[0].to_string());
                }
                "opt_ptr" => {
                    if args.len() != 1 {
                        return Err(format!("opt_ptr expects 1 arg in `{tok}`"));
                    }
                    d.opt_ptr = Some(args[0].to_string());
                }
                "tx_modes" => {
                    if args.len() != 2 {
                        return Err(format!("tx_modes expects 2 args in `{tok}`"));
                    }
                    let kind = match args[1] {
                        "sink_pub_secret" => TxModeKind::SinkPubSecret,
                        "sink_secret" => TxModeKind::SinkSecret,
                        other => return Err(format!("unknown tx_modes kind `{other}`")),
                    };
                    d.tx_modes = Some((args[0].to_string(), kind));
                }
                _ => return Err(format!("unknown @ct_contract directive `{name}`")),
            }
        } else {
            match tok {
                "m3" => d.in_m3 = true,
                "public_only" => d.public_only = true,
                "pub_alt_m2_pub" => d.pub_alt_m2_pub = true,
                "no_rdata" => d.no_rdata = true,
                "nic" => d.nic = true,
                "content" => d.content = true,
                _ => return Err(format!("unknown @ct_contract flag `{tok}`")),
            }
        }
    }
    Ok(d)
}

fn strip_quotes(s: &str) -> String {
    s.trim().trim_matches('"').to_string()
}

fn parse_u64(s: &str) -> Result<u64, String> {
    let t = s.trim().replace('_', "");
    if let Some(hex) = t.strip_prefix("0x") {
        u64::from_str_radix(hex, 16).map_err(|e| format!("bad hex `{s}`: {e}"))
    } else if t == "u32::MAX" {
        Ok(u32::MAX as u64)
    } else if t == "u64::MAX" {
        Ok(u64::MAX)
    } else {
        t.parse::<u64>().map_err(|e| format!("bad int `{s}`: {e}"))
    }
}

fn parse_bound_expr(s: &str) -> Result<BoundExpr, String> {
    if let Some((a, b)) = s.split_once("..=") {
        Ok(BoundExpr::Range(eval_const_size(a)?, eval_const_size(b)?))
    } else {
        Ok(BoundExpr::Const(eval_const_size(s)?))
    }
}

fn parse_pub_range_args(args: &[&str]) -> Result<Vec<(String, PubRangeSpec)>, String> {
    if args.is_empty() {
        return Err("pub range expects at least 1 arg".to_string());
    }
    if !args.iter().any(|a| a.contains("..")) {
        return Ok(args
            .iter()
            .map(|a| ((*a).to_string(), PubRangeSpec::Full))
            .collect());
    }
    if args.len() != 2 {
        return Err(format!(
            "pub range with `..` expects 2 args, got {}",
            args.len()
        ));
    }
    let param = args[0].to_string();
    let r = args[1];
    let spec = if let Some((a, b)) = r.split_once("..") {
        let off = parse_u64(a)?;
        if b.trim() == "ret" {
            PubRangeSpec::ToRet(off)
        } else {
            PubRangeSpec::Const(off, parse_u64(b)?)
        }
    } else {
        return Err(format!(
            "pub range expects `off..len` or `off..ret`, got `{r}`"
        ));
    };
    Ok(vec![(param, spec)])
}

fn parse_ret_directive(v: &str) -> Result<RetDirective, String> {
    match v {
        "void" => Ok(RetDirective::Void),
        "bool" => Ok(RetDirective::Bool),
        "bool_m2" => Ok(RetDirective::BoolM2),
        "bool_u8_m3" => Ok(RetDirective::BoolU8M3),
        "bool_split" => Ok(RetDirective::BoolSplit),
        "u32" => Ok(RetDirective::U32),
        "u32_m3" => Ok(RetDirective::U32M3),
        "u64" => Ok(RetDirective::U64),
        "u64_m3" => Ok(RetDirective::U64M3),
        "opt_ipv4" => Ok(RetDirective::OptIpv4),
        _ if v.starts_with("usize(") => {
            let body = extract_paren_body(v, "usize").ok_or("bad usize(...)")?;
            let BoundExpr::Range(lo, hi) = parse_bound_expr(body)? else {
                return Err("usize(...) expects lo..=hi".to_string());
            };
            Ok(RetDirective::Usize(lo, hi))
        }
        _ if v.starts_with("opt_usize(") => {
            let body = extract_paren_body(v, "opt_usize").ok_or("bad opt_usize(...)")?;
            let BoundExpr::Range(lo, hi) = parse_bound_expr(body)? else {
                return Err("opt_usize(...) expects lo..=hi".to_string());
            };
            Ok(RetDirective::OptUsize(lo, hi, false))
        }
        _ if v.starts_with("opt_usize_split(") => {
            let body =
                extract_paren_body(v, "opt_usize_split").ok_or("bad opt_usize_split(...)")?;
            let BoundExpr::Range(lo, hi) = parse_bound_expr(body)? else {
                return Err("opt_usize_split(...) expects lo..=hi".to_string());
            };
            Ok(RetDirective::OptUsize(lo, hi, true))
        }
        _ if v.starts_with("sret_none(") || v.starts_with("m3_sret_none(") => {
            let m3_only = v.starts_with("m3_");
            let prefix = if m3_only { "m3_sret_none" } else { "sret_none" };
            let body = extract_paren_body(v, prefix).ok_or("bad sret_none(...)")?;
            let parts: Vec<&str> = split_top_level_commas(body)
                .into_iter()
                .map(|s| s.trim())
                .collect();
            if parts.len() != 3 {
                return Err(format!("sret_none expects 3 args in `{v}`"));
            }
            Ok(RetDirective::SretNone {
                off: parse_u64(parts[0])? as u32,
                width: parse_u64(parts[1])?,
                tag: parse_u64(parts[2])? as u8,
                m3_only,
            })
        }
        _ => Err(format!("unknown ret directive `{v}`")),
    }
}

fn parse_nonvol_directive(v: &str) -> Result<NonvolDirective, String> {
    match v {
        "param" => Ok(NonvolDirective::Param),
        "m3_param" => Ok(NonvolDirective::M3Param),
        "m3_secret_param" => Ok(NonvolDirective::M3SecretParam),
        _ if v.starts_with("smart(") => {
            let body = extract_paren_body(v, "smart").ok_or("bad smart(...)")?;
            Ok(NonvolDirective::Smart(parse_u64(body)? as u16))
        }
        _ => Err(format!("unknown nonvol directive `{v}`")),
    }
}

// ============================================================================
// Type-to-ABI & Builder Interpreter
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParamKind {
    StaticNic,
    StaticContent,
    StaticTlsCfg,
    Dae,
    Scalar {
        width_bits: u8,
    },
    FixedPtr {
        len: u64,
        is_mut: bool,
        is_secret_wrapper: bool,
        is_pub_wrapper: bool,
        is_tls_conn: bool,
        is_tls_cfg: bool,
    },
    OptFixedPtr {
        len: u64,
    },
    Slice {
        is_mut: bool,
    },
}

fn strip_lifetimes(ty: &str) -> String {
    let mut s = ty.trim().to_string();
    // Normalize `&'a mut ` -> `&mut ` and `&'a ` -> `&`
    while let Some(pos) = s.find("&'") {
        let after = &s[pos + 2..];
        let end = after
            .find(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .unwrap_or(after.len());
        let rest = after[end..].trim_start();
        s = format!(
            "{}&{}{}",
            &s[..pos],
            if rest.is_empty() { "" } else { " " },
            rest
        );
        s = s.replace("& mut ", "&mut ");
    }
    // Strip `<'a>` / `<'_>` / `<'static>`
    s.replace("<'a>", "")
        .replace("<'_>", "")
        .replace("<'static>", "")
        .trim()
        .to_string()
}

fn classify_type(ty: &str) -> Result<ParamKind, String> {
    let normalized = strip_lifetimes(ty);
    let t = normalized.as_str();
    let base_ref = t
        .strip_prefix("&mut ")
        .map(|s| (true, s.trim()))
        .or_else(|| t.strip_prefix('&').map(|s| (false, s.trim())));
    if let Some((is_mut, inner)) = base_ref {
        let short = inner.rsplit("::").next().unwrap_or(inner);
        if short == "NetState" {
            return Ok(ParamKind::Dae);
        }
        if is_mut && short == "TlsServerConfig" {
            return Ok(ParamKind::Dae);
        }
        if is_mut && short == "VirtioNet" {
            return Ok(ParamKind::StaticNic);
        }
        if !is_mut && (short == "Content" || short == "ContentRef") {
            return Ok(ParamKind::StaticContent);
        }
        if !is_mut && short == "TlsServerConfig" {
            return Ok(ParamKind::FixedPtr {
                len: LIVE_TLS_CFG_BYTES,
                is_mut: false,
                is_secret_wrapper: false,
                is_pub_wrapper: false,
                is_tls_conn: false,
                is_tls_cfg: true,
            });
        }
        if is_mut && short == "TlsTcpConn" {
            return Ok(ParamKind::FixedPtr {
                len: LIVE_NET_TLS_CONN_STRIDE as u64,
                is_mut: true,
                is_secret_wrapper: false,
                is_pub_wrapper: false,
                is_tls_conn: true,
                is_tls_cfg: false,
            });
        }
    }
    if matches!(t, "u8" | "bool") {
        return Ok(ParamKind::Scalar { width_bits: 8 });
    }
    if t == "u16" {
        return Ok(ParamKind::Scalar { width_bits: 16 });
    }
    if t == "u32" || t == "[u8; 4]" {
        return Ok(ParamKind::Scalar { width_bits: 32 });
    }
    if matches!(t, "u64" | "usize") {
        return Ok(ParamKind::Scalar { width_bits: 64 });
    }
    if t == "&[u8]" {
        return Ok(ParamKind::Slice { is_mut: false });
    }
    if t == "&mut [u8]" {
        return Ok(ParamKind::Slice { is_mut: true });
    }
    if let Some(inner) = t.strip_prefix("Option<&").and_then(|s| s.strip_suffix('>')) {
        let len = known_pointee_size(inner.trim())?;
        return Ok(ParamKind::OptFixedPtr { len });
    }
    if let Some(inner) = t.strip_prefix("&mut ") {
        let inner = inner.trim();
        if let Some(w) = inner
            .strip_prefix("Secret<")
            .and_then(|s| s.strip_suffix('>'))
        {
            return Ok(ParamKind::FixedPtr {
                len: known_pointee_size(w.trim())?,
                is_mut: true,
                is_secret_wrapper: true,
                is_pub_wrapper: false,
                is_tls_conn: false,
                is_tls_cfg: false,
            });
        }
        if let Some(w) = inner.strip_prefix("Pub<").and_then(|s| s.strip_suffix('>')) {
            return Ok(ParamKind::FixedPtr {
                len: known_pointee_size(w.trim())?,
                is_mut: true,
                is_secret_wrapper: false,
                is_pub_wrapper: true,
                is_tls_conn: false,
                is_tls_cfg: false,
            });
        }
        return Ok(ParamKind::FixedPtr {
            len: known_pointee_size(inner)?,
            is_mut: true,
            is_secret_wrapper: false,
            is_pub_wrapper: false,
            is_tls_conn: false,
            is_tls_cfg: false,
        });
    }
    if let Some(inner) = t.strip_prefix('&') {
        let inner = inner.trim();
        if let Some(w) = inner
            .strip_prefix("Secret<")
            .and_then(|s| s.strip_suffix('>'))
        {
            return Ok(ParamKind::FixedPtr {
                len: known_pointee_size(w.trim())?,
                is_mut: false,
                is_secret_wrapper: true,
                is_pub_wrapper: false,
                is_tls_conn: false,
                is_tls_cfg: false,
            });
        }
        if let Some(w) = inner.strip_prefix("Pub<").and_then(|s| s.strip_suffix('>')) {
            return Ok(ParamKind::FixedPtr {
                len: known_pointee_size(w.trim())?,
                is_mut: false,
                is_secret_wrapper: false,
                is_pub_wrapper: true,
                is_tls_conn: false,
                is_tls_cfg: false,
            });
        }
        return Ok(ParamKind::FixedPtr {
            len: known_pointee_size(inner)?,
            is_mut: false,
            is_secret_wrapper: false,
            is_pub_wrapper: false,
            is_tls_conn: false,
            is_tls_cfg: false,
        });
    }
    Err(format!("unsupported @ct_contract parameter type `{t}`"))
}

fn known_pointee_size(ty: &str) -> Result<u64, String> {
    let t = ty.trim();
    if let Some(inner) = t.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
        && let Some((elem, count_str)) = inner.split_once(';')
    {
        let elem_sz = match elem.trim() {
            "u8" => 1u64,
            "u16" => 2,
            "u32" => 4,
            "u64" | "usize" => 8,
            "P256Point64" => 96,
            other => return Err(format!("unknown array element `{other}` in `{t}`")),
        };
        let count = eval_const_size(count_str.trim())?;
        return Ok(elem_sz * count);
    }
    let short = t.rsplit("::").next().unwrap_or(t);
    let sz = match short {
        "u32" => 4,
        "usize" | "u64" => 8,
        "bool" | "u8" => 1,
        "TcpSegHdr" => std::mem::size_of::<uws_net::TcpSegHdr>() as u64,
        "ClientTcpAssembler" => std::mem::size_of::<uws_net::ClientTcpAssembler>() as u64,
        "MlKemScratch" | "mlkem::MlKemScratch" => {
            std::mem::size_of::<uws_tls::mlkem::MlKemScratch>() as u64
        }
        "TrafficKeys" => std::mem::size_of::<uws_tls::TrafficKeys>() as u64,
        "Tls13ResumableSessionKeys" => {
            std::mem::size_of::<uws_tls::Tls13ResumableSessionKeys>() as u64
        }
        "ClientHelloParsed" => std::mem::size_of::<uws_tls::ClientHelloParsed>() as u64,
        "P256JacPoint" | "P256Point64" | "P256Point" => 96,
        "KeccakState" => 200,
        "P384JacPoint" | "P384Point" => 144,
        "U256x64" | "U256" => 32,
        "U384" => 48,
        "X509Spki" => 696,
        "X509Cert" => 800,
        "X509CertParsed" => std::mem::size_of::<uws_tls::x509::X509CertParsed>() as u64,
        "ClientHsPollStatus" | "HsPoll" => 184,
        "ClientHsLoopState" | "HsLoopState" => 40,
        "HttpPlainInfo" | "HttpRetxInfo" => 40,
        "HttpLoopState" => 48,
        "ServerHsFlightMeta" => 32,
        "TxMeta" => std::mem::size_of::<uws_net::TxMeta>() as u64,
        other => return Err(format!("unknown pointee type `{other}`")),
    };
    Ok(sz)
}

fn eval_const_size(expr: &str) -> Result<u64, String> {
    let e = expr.trim();
    if let Some((lhs, rhs)) = e.split_once('+') {
        return Ok(eval_const_size(lhs)? + eval_const_size(rhs)?);
    }
    match e {
        "TLS_RX_CAP" => Ok(uws_net::TLS_RX_CAP as u64),
        "STATELESS_TICKET_LEN" => Ok(70),
        "MIN_TX_BUF_LEN" => Ok(1514),
        "MAX_TX_FRAME_LEN" => Ok(16_352),
        _ => parse_u64(e),
    }
}

fn sret_size_for_ret(ret_ty: &str, override_sz: Option<u64>) -> Result<Option<u64>, String> {
    if let Some(sz) = override_sz {
        return Ok(Some(sz));
    }
    let t = ret_ty.trim();
    if matches!(
        t,
        "()" | "bool"
            | "u8"
            | "u16"
            | "u32"
            | "u64"
            | "usize"
            | "Option<usize>"
            | "Option<[u8; 4]>"
    ) {
        return Ok(None);
    }
    if t == "Option<(u8, usize, usize)>" {
        return Ok(Some(
            std::mem::size_of::<Option<(u8, usize, usize)>>() as u64
        ));
    }
    if t == "Option<X509Spki>" || t == "Option<X509PubKey>" {
        return Ok(Some(696));
    }
    if t == "Option<X509Cert>" || t == "Option<X509CertParsed>" {
        return Ok(Some(800));
    }
    if t == "(U256x64, U256x64)" || t == "(U256, U256)" {
        return Ok(Some(64));
    }
    if t.starts_with('[')
        || matches!(
            t,
            "U256x64"
                | "U256"
                | "U384"
                | "P256Point64"
                | "P384Point"
                | "TrafficKeys"
                | "HsPoll"
                | "HsLoopState"
        )
    {
        return Ok(Some(known_pointee_size(t)?));
    }
    Ok(None)
}

impl<'a> KernelContractEnv<'a> {
    pub fn build_dsl_contract(
        &self,
        decl: &ParsedContractDecl,
        entry_rip: u64,
    ) -> Result<BoundaryModuleContract, String> {
        let variants = expand_variants(decl, self.m3_mode);
        let mut specs = Vec::with_capacity(variants.len());
        for v in &variants {
            specs.push(self.build_single_dsl_spec(decl, entry_rip, v)?);
        }
        let mut contract = BoundaryModuleContract::new(decl.module_id, specs.remove(0));
        contract.alt_specs = specs;
        Ok(contract)
    }

    fn build_single_dsl_spec(
        &self,
        decl: &ParsedContractDecl,
        entry_rip: u64,
        v: &VariantOpts,
    ) -> Result<DeclaredFnSpec, String> {
        let budget = self.stack_budget(decl.module_id, entry_rip);
        let rb = self.pe.rdata_base;
        let rd = &self.pe.rdata;
        let cb = self.pe.code_base;
        let cd = &self.pe.code;
        let irq = Some(self.isr_entry_rip);

        let sret_sz = sret_size_for_ret(&decl.sig.ret_ty, decl.dirs.sret_size)?;
        let has_sret = sret_sz.is_some();

        // Compute Win64 slot count (ignoring DAE'd params)
        let mut num_slots = usize::from(has_sret);
        for p in &decl.sig.params {
            if decl.dirs.dae_params.contains(&p.name) {
                continue;
            }
            let kind = classify_type(&p.ty)?;
            match kind {
                ParamKind::Slice { .. } if !decl.dirs.dae_len.contains_key(&p.name) => {
                    num_slots += 2;
                }
                _ => num_slots += 1,
            }
        }
        let default_win = if num_slots > 4 {
            0x20 + ((num_slots - 4) as u64) * 8
        } else {
            0
        };
        let stack_win = decl.dirs.stack_win.unwrap_or(default_win);

        let refs_tls_simd_caps = !decl.dirs.no_rdata
            && self.func_static_refs.get(&entry_rip).is_some_and(|s| {
                self.globals
                    .iter()
                    .any(|g| g.name == "TLS_SIMD_CAPS" && s.contains(&g.base))
            });
        // M2 AEAD tag contracts that reach `uses_simd` leaves pass local stack buffers (e.g. Poly1305
        // OTK) where SIMD stores write `Secret` vector bytes; give their `StackFrame` `Secret` default
        // (matching M1/M3) so `spec_overrides_default_compat` accepts the callee's stores.
        let use_secret_stack = self.m3_mode
            || decl.spec_name == "zeroize_64"
            || matches!(
                decl.module_id,
                BoundaryModuleId::AeadChacha20Poly1305Tag
                    | BoundaryModuleId::AeadAes128GcmTag
                    | BoundaryModuleId::AeadAes128EncryptBlock
                    | BoundaryModuleId::AeadChacha20Block
                    | BoundaryModuleId::TlsSealTicket
            );
        let mut b = if use_secret_stack && !self.m3_mode {
            ContractSpecBuilder::new_with_mode(
                &v.spec_name,
                entry_rip,
                irq,
                self.placement.stack_top,
                budget,
                stack_win,
                true,
            )
        } else {
            self.new_builder(&v.spec_name, entry_rip, irq, budget, stack_win)
        };

        let needs_nic = decl.dirs.nic
            || decl
                .sig
                .params
                .iter()
                .any(|p| matches!(classify_type(&p.ty), Ok(ParamKind::StaticNic)));
        let needs_content = decl.dirs.content
            || decl
                .sig
                .params
                .iter()
                .any(|p| matches!(classify_type(&p.ty), Ok(ParamKind::StaticContent)));
        let globals_refs: Vec<&str> = decl.dirs.globals.iter().map(String::as_str).collect();

        if decl.dirs.public_only {
            self.add_public_only_regions(
                &mut b,
                entry_rip,
                needs_nic,
                needs_content,
                &globals_refs,
            )?;
        } else if !decl.dirs.no_rdata {
            if needs_nic || needs_content || !globals_refs.is_empty() || refs_tls_simd_caps {
                self.add_steady_state_regions(
                    &mut b,
                    entry_rip,
                    needs_nic,
                    needs_content,
                    &globals_refs,
                )?;
            } else {
                self.add_rdata(&mut b);
            }
        }

        let mut slot_idx = 0usize;
        let mut ridx_by_name: HashMap<String, u8> = HashMap::new();
        let mut ptr_by_name: HashMap<String, u16> = HashMap::new();
        let mut len_by_name: HashMap<String, u16> = HashMap::new();
        let mut allow_out_buf_ridxs: Vec<u8> = Vec::new();
        let mut entry_pub_nodes: Vec<(u8, u16, u16)> = Vec::new();

        if let Some(sz) = sret_sz {
            let sret_def = if use_secret_stack {
                RegionDefault::Secret
            } else {
                self.buf_default(true)
            };
            let (ridx, ptr) = b.add_dynamic_region_const_len(RegionKind::BufferRw, sz, sret_def);
            assign_slot_ptr(&mut b, slot_idx, ptr);
            slot_idx += 1;
            ridx_by_name.insert("sret".to_string(), ridx);
            ptr_by_name.insert("sret".to_string(), ptr);
        }

        for p in &decl.sig.params {
            if decl.dirs.dae_params.contains(&p.name) {
                continue;
            }
            let mut kind = classify_type(&p.ty)?;
            if let Some(target) = decl.dirs.static_args.get(&p.name) {
                match target.as_str() {
                    "tls_cfg" => kind = ParamKind::StaticTlsCfg,
                    "nic" => kind = ParamKind::StaticNic,
                    "content" => kind = ParamKind::StaticContent,
                    other => return Err(format!("unknown static_arg target `{other}`")),
                }
            }

            match kind {
                ParamKind::Dae => {}
                ParamKind::StaticNic => {
                    assign_slot_const(&mut b, slot_idx, self.placement.nic_base);
                    slot_idx += 1;
                }
                ParamKind::StaticContent => {
                    assign_slot_const(&mut b, slot_idx, self.placement.content_base);
                    slot_idx += 1;
                }
                ParamKind::StaticTlsCfg => {
                    let tls_base = self.live_tls_cfg_base()?;
                    assign_slot_const(&mut b, slot_idx, tls_base);
                    slot_idx += 1;
                }
                ParamKind::Scalar { width_bits } => {
                    let is_secret = decl.dirs.secret_scalars.contains(&p.name)
                        && (!v.all_pub_mode && self.m3_mode);
                    if !is_secret {
                        let node = b.alloc_scalar_var();
                        if let Some((lo, hi)) = decl.dirs.range_bounds.get(&p.name) {
                            if *lo > 0 {
                                let c_lo = b.dag.const_u64(*lo);
                                b.add_precond(Constraint::Ule { a: c_lo, b: node });
                            }
                            let c_hi = b.dag.const_u64(*hi);
                            b.add_precond(Constraint::Ule { a: node, b: c_hi });
                        }
                        let use_raw = decl.dirs.raw_reg_params.contains(&p.name)
                            || (self.m3_mode && decl.dirs.m3_raw_reg_params.contains(&p.name));
                        let eff_bits = if decl.dirs.w32_params.contains(&p.name) {
                            32
                        } else {
                            width_bits
                        };
                        assign_slot_scalar(&mut b, slot_idx, node, eff_bits, use_raw);
                    }
                    slot_idx += 1;
                }
                ParamKind::OptFixedPtr { len } => {
                    let ptr_node = if v.opt_ptr_none.as_deref() == Some(&p.name) {
                        b.dag.const_u64(0)
                    } else {
                        b.add_dynamic_region_const_len(
                            RegionKind::SecretRo,
                            len,
                            RegionDefault::Secret,
                        )
                        .1
                    };
                    assign_slot_ptr(&mut b, slot_idx, ptr_node);
                    slot_idx += 1;
                }
                ParamKind::FixedPtr {
                    len,
                    is_mut,
                    is_secret_wrapper,
                    is_pub_wrapper,
                    is_tls_conn,
                    is_tls_cfg,
                } => {
                    if let Some((alias_a, alias_b)) = &decl.dirs.alias
                        && v.aliased
                        && p.name == *alias_b
                    {
                        let aliased_ptr = *ptr_by_name
                            .get(alias_a)
                            .ok_or_else(|| format!("alias `{alias_a}` must precede `{alias_b}`"))?;
                        assign_slot_ptr(&mut b, slot_idx, aliased_ptr);
                        slot_idx += 1;
                        continue;
                    }
                    let eff_len = if self.m3_mode {
                        decl.dirs
                            .m3_cap_overrides
                            .get(&p.name)
                            .or_else(|| decl.dirs.cap_overrides.get(&p.name))
                            .copied()
                            .unwrap_or(len)
                    } else {
                        decl.dirs.cap_overrides.get(&p.name).copied().unwrap_or(len)
                    };
                    let (ridx, ptr) = if is_tls_conn {
                        let def = if self.m3_mode {
                            strided_secret_default_for_parent(
                                "LIVE_NET.tls",
                                LIVE_NET_TLS_CONN_STRIDE,
                            )?
                        } else {
                            RegionDefault::PubUnknown
                        };
                        b.add_dynamic_region_const_len(RegionKind::BufferRw, eff_len, def)
                    } else if is_tls_cfg {
                        let def = if self.m3_mode {
                            strided_secret_default_for_parent(
                                "LIVE_TLS_CFG",
                                LIVE_TLS_CFG_BYTES as u32,
                            )?
                        } else {
                            RegionDefault::PubUnknown
                        };
                        b.add_dynamic_region_const_len(RegionKind::StackArgRo, eff_len, def)
                    } else if v.tx_mode_for.as_deref() == Some(&p.name) {
                        let is_sink = v.tx_is_sink;
                        let def = if v.tx_stack_secret {
                            self.buf_default(true)
                        } else {
                            RegionDefault::PubUnknown
                        };
                        b.add_dynamic_region_const_len_with_sink(
                            RegionKind::BufferRw,
                            eff_len,
                            def,
                            is_sink,
                        )
                    } else if is_mut {
                        let force_pub = is_pub_wrapper
                            || decl.dirs.pub_buf_params.contains(&p.name)
                            || (v.pub_out_mode
                                && decl.dirs.pub_out_alt.as_deref() == Some(&p.name));
                        let def = if force_pub {
                            RegionDefault::PubUnknown
                        } else if !self.m3_mode && decl.dirs.m2_secret_params.contains(&p.name) {
                            RegionDefault::Secret
                        } else {
                            self.buf_default(true)
                        };
                        b.add_dynamic_region_const_len(RegionKind::BufferRw, eff_len, def)
                    } else {
                        let (rk, rd) = resolve_ro_kind_default(
                            &p.name,
                            is_secret_wrapper,
                            is_pub_wrapper,
                            &decl.dirs,
                            v,
                            self.m3_mode,
                        );
                        b.add_dynamic_region_const_len(rk, eff_len, rd)
                    };
                    if decl.dirs.allow_out_buf.contains(&p.name)
                        || (v.tx_mode_for.as_deref() == Some(&p.name) && v.tx_stack_secret)
                    {
                        allow_out_buf_ridxs.push(ridx);
                    }
                    assign_slot_ptr(&mut b, slot_idx, ptr);
                    slot_idx += 1;
                    ridx_by_name.insert(p.name.clone(), ridx);
                    ptr_by_name.insert(p.name.clone(), ptr);
                }
                ParamKind::Slice { is_mut } => {
                    let has_len_slot = !decl.dirs.dae_len.contains_key(&p.name);
                    let bound = decl
                        .dirs
                        .dae_len
                        .get(&p.name)
                        .or_else(|| decl.dirs.len_bounds.get(&p.name));

                    let (v_len_opt, reg_len_node) = if let Some(bnd) = bound {
                        match bnd {
                            BoundExpr::Const(n) => {
                                let c = b.dag.const_u64(*n);
                                (Some(c), c)
                            }
                            BoundExpr::Range(lo, hi) => {
                                let eff_hi = v
                                    .rdata_modes
                                    .iter()
                                    .find(|(rp, mode, max)| rp == &p.name && *mode && max.is_some())
                                    .and_then(|(_, _, max)| *max)
                                    .unwrap_or(*hi);
                                let v_len = b.alloc_scalar_var();
                                if *lo > 0 {
                                    let c_lo = b.dag.const_u64(*lo);
                                    b.add_precond(Constraint::Ule { a: c_lo, b: v_len });
                                }
                                let c_hi = b.dag.const_u64(eff_hi);
                                b.add_precond(Constraint::Ule { a: v_len, b: c_hi });
                                let reg_len = if let Some(cap) =
                                    decl.dirs.cap_overrides.get(&p.name)
                                {
                                    b.dag.const_u64(*cap)
                                } else if self.m3_mode {
                                    if let Some(m3_cap) = decl.dirs.m3_cap_overrides.get(&p.name) {
                                        b.dag.const_u64(*m3_cap)
                                    } else {
                                        v_len
                                    }
                                } else {
                                    v_len
                                };
                                (Some(v_len), reg_len)
                            }
                        }
                    } else if let Some(cap) = decl.dirs.cap_overrides.get(&p.name) {
                        (None, b.dag.const_u64(*cap))
                    } else {
                        return Err(format!(
                            "slice param `{}` in `{}` needs `len(...)`, `dae_len(...)`, or `cap(...)`",
                            p.name, decl.spec_name
                        ));
                    };

                    let (ridx, ptr) = if v.tx_mode_for.as_deref() == Some(&p.name) {
                        let def = if v.tx_stack_secret {
                            self.buf_default(true)
                        } else {
                            RegionDefault::PubUnknown
                        };
                        b.add_dynamic_region_len_node_with_sink(
                            RegionKind::BufferRw,
                            reg_len_node,
                            def,
                            v.tx_is_sink,
                        )
                    } else if is_mut {
                        let force_pub = decl.dirs.pub_buf_params.contains(&p.name)
                            || (v.pub_out_mode
                                && decl.dirs.pub_out_alt.as_deref() == Some(&p.name));
                        let def = if force_pub {
                            RegionDefault::PubUnknown
                        } else if !self.m3_mode && decl.dirs.m2_secret_params.contains(&p.name) {
                            RegionDefault::Secret
                        } else {
                            self.buf_default(true)
                        };
                        b.add_dynamic_region_len_node(RegionKind::BufferRw, reg_len_node, def)
                    } else {
                        let (rk, rd) = resolve_ro_kind_default(
                            &p.name,
                            false,
                            false,
                            &decl.dirs,
                            v,
                            self.m3_mode,
                        );
                        b.add_dynamic_region_len_node(rk, reg_len_node, rd)
                    };
                    if decl.dirs.allow_out_buf.contains(&p.name)
                        || (v.tx_mode_for.as_deref() == Some(&p.name) && v.tx_stack_secret)
                    {
                        allow_out_buf_ridxs.push(ridx);
                    }
                    assign_slot_ptr(&mut b, slot_idx, ptr);
                    slot_idx += 1;
                    ridx_by_name.insert(p.name.clone(), ridx);
                    ptr_by_name.insert(p.name.clone(), ptr);
                    if has_len_slot {
                        let len_node = v_len_opt.ok_or_else(|| {
                            format!("slice `{}` has len slot but no len var", p.name)
                        })?;
                        assign_slot_ptr(&mut b, slot_idx, len_node);
                        slot_idx += 1;
                        len_by_name.insert(p.name.clone(), len_node);
                    }
                }
            }
        }

        // Entry overrides
        for (pname, off) in &decl.dirs.entry_override_u16 {
            if self.m3_mode {
                let ridx = *ridx_by_name
                    .get(pname)
                    .ok_or_else(|| format!("entry_override_u16: unknown param `{pname}`"))?;
                let v_ov = b.alloc_scalar_var();
                b.set_entry_override_u16_node(ridx, *off, v_ov);
            }
        }

        // Entry pub ranges
        if self.m3_mode {
            for (pname, spec) in &decl.dirs.entry_pub {
                if decl.dirs.pub_alt.is_some() && !v.all_pub_mode {
                    continue;
                }
                if decl.dirs.pub_out_alt.as_deref() == Some(pname.as_str()) && !v.pub_out_mode {
                    continue;
                }
                let ridx = *ridx_by_name
                    .get(pname)
                    .ok_or_else(|| format!("entry_pub: unknown param `{pname}`"))?;
                let (c0, end_n) = match spec {
                    PubRangeSpec::Full => {
                        let c0 = b.dag.const_u64(0);
                        let ln = len_by_name
                            .get(pname)
                            .copied()
                            .unwrap_or_else(|| b.region_len_node(ridx));
                        (c0, ln)
                    }
                    PubRangeSpec::Const(off, len) => (b.dag.const_u64(*off), b.dag.const_u64(*len)),
                    PubRangeSpec::ToRet(_) => {
                        return Err("entry_pub cannot use `ret`".to_string());
                    }
                };
                b.add_entry_pub_range(ridx, c0, end_n);
                entry_pub_nodes.push((ridx, c0, end_n));
            }
            if v.tx_stack_pub
                && let Some(ref tx_p) = v.tx_mode_for
            {
                let ridx = *ridx_by_name.get(tx_p).unwrap();
                let c0 = b.dag.const_u64(0);
                let ln = b.region_len_node(ridx);
                b.add_entry_pub_range(ridx, c0, ln);
                entry_pub_nodes.push((ridx, c0, ln));
            }
        }

        // Non-volatile register preservation
        match decl
            .dirs
            .nonvol
            .as_ref()
            .unwrap_or(&NonvolDirective::Default)
        {
            NonvolDirective::Default => b.preserve_nonvolatile_regs_for_code(cb, cd),
            NonvolDirective::Param => b.preserve_nonvolatile_regs_as_param(),
            NonvolDirective::M3Param => {
                if self.m3_mode {
                    b.preserve_nonvolatile_regs_as_param();
                } else {
                    b.preserve_nonvolatile_regs_for_code(cb, cd);
                }
            }
            NonvolDirective::M3SecretParam => {
                if self.m3_mode && !v.all_pub_mode {
                    b.preserve_nonvolatile_regs_as_param();
                } else {
                    b.preserve_nonvolatile_regs_for_code(cb, cd);
                }
            }
            NonvolDirective::Smart(mask) => b.preserve_nonvolatile_regs_smart(*mask),
        }

        b.freeze_entry(rb, rd)?;

        // Return postconditions
        let mut opt_usize_ev: Option<u16> = None;
        if let Some(ref ret) = decl.dirs.ret {
            match ret {
                RetDirective::Void => {}
                RetDirective::Bool => {
                    let ev = b.alloc_exit_var();
                    let c1 = b.exit_const_u64(1);
                    b.set_exit_reg_u8_node(REG_RAX, ev);
                    b.add_postcond(Constraint::Ule { a: ev, b: c1 });
                }
                RetDirective::BoolM2 => {
                    let ev = b.alloc_exit_var();
                    b.set_exit_reg_u8_node(REG_RAX, ev);
                    if !self.m3_mode {
                        let c1 = b.exit_const_u64(1);
                        b.add_postcond(Constraint::Ule { a: ev, b: c1 });
                    }
                }
                RetDirective::BoolU8M3 => {
                    if self.m3_mode {
                        let ev = b.alloc_exit_var();
                        b.set_exit_reg_u8_node(REG_RAX, ev);
                    }
                }
                RetDirective::BoolSplit => b.set_bool_split_return(),
                RetDirective::U32 => {
                    let ev = b.alloc_exit_var();
                    b.set_exit_reg_u32_node(REG_RAX, ev);
                }
                RetDirective::U32M3 => {
                    if self.m3_mode {
                        let ev = b.alloc_exit_var();
                        b.set_exit_reg_u32_node(REG_RAX, ev);
                    }
                }
                RetDirective::U64 => {
                    let ev = b.alloc_exit_var();
                    b.set_exit_reg_node(REG_RAX, ev);
                }
                RetDirective::U64M3 => {
                    if self.m3_mode {
                        let ev = b.alloc_exit_var();
                        b.set_exit_reg_node(REG_RAX, ev);
                    }
                }
                RetDirective::Usize(lo, hi) => {
                    let ev = b.alloc_exit_var();
                    b.set_exit_reg_node(REG_RAX, ev);
                    if *lo > 0 {
                        let c_lo = b.exit_const_u64(*lo);
                        b.add_postcond(Constraint::Ule { a: c_lo, b: ev });
                    }
                    let c_hi = b.exit_const_u64(*hi);
                    b.add_postcond(Constraint::Ule { a: ev, b: c_hi });
                    opt_usize_ev = Some(ev);
                }
                RetDirective::OptUsize(lo, hi, split) => {
                    opt_usize_ev = Some(b.set_option_usize_return(*lo, *hi, *split));
                }
                RetDirective::OptIpv4 => b.set_option_ipv4_packed_return(),
                RetDirective::SretNone {
                    off,
                    width,
                    tag,
                    m3_only,
                } => {
                    if !*m3_only || self.m3_mode {
                        let sret_ridx =
                            *ridx_by_name.get("sret").ok_or("sret_none requires sret")?;
                        b.set_sret_option_none_exit(sret_ridx, *off, *tag, *width);
                    }
                }
            }
        }

        // Exit overrides
        for (pname, off) in &decl.dirs.exit_override_u64 {
            let ridx = *ridx_by_name
                .get(pname)
                .ok_or_else(|| format!("exit_override_u64: unknown param `{pname}`"))?;
            let ev = b.alloc_exit_var();
            b.set_exit_override_u64_node(ridx, *off, ev);
        }

        // Exit pub ranges
        if self.m3_mode {
            for (pname, spec) in &decl.dirs.exit_pub {
                if v.tx_mode_for.as_deref() == Some(pname.as_str()) {
                    continue;
                }
                if decl.dirs.pub_alt.is_some() && !v.all_pub_mode {
                    continue;
                }
                if decl.dirs.pub_out_alt.as_deref() == Some(pname.as_str()) && !v.pub_out_mode {
                    continue;
                }
                let ridx = *ridx_by_name
                    .get(pname)
                    .ok_or_else(|| format!("exit_pub: unknown param `{pname}`"))?;
                match spec {
                    PubRangeSpec::Full => {
                        let c0 = b.exit_const_u64(0);
                        let ln = len_by_name
                            .get(pname)
                            .copied()
                            .unwrap_or_else(|| b.region_len_node(ridx));
                        b.add_exit_pub_range(ridx, c0, ln);
                    }
                    PubRangeSpec::Const(off, len) => {
                        let c_off = b.exit_const_u64(*off);
                        let c_len = b.exit_const_u64(*len);
                        b.add_exit_pub_range(ridx, c_off, c_len);
                    }
                    PubRangeSpec::ToRet(off) => {
                        let c_off = b.exit_const_u64(*off);
                        let ev = opt_usize_ev
                            .ok_or("exit_pub(..., 0..ret) requires Option<usize>/usize return")?;
                        b.add_exit_pub_range(ridx, c_off, ev);
                    }
                }
            }
            for (pname, spec) in &decl.dirs.alt_exit_pub {
                let ridx = *ridx_by_name
                    .get(pname)
                    .ok_or_else(|| format!("alt_exit_pub: unknown param `{pname}`"))?;
                if let PubRangeSpec::Const(off, len) = spec {
                    let c_off = b.exit_const_u64(*off);
                    let c_len = b.exit_const_u64(*len);
                    b.add_alt_exit_pub_range(ridx, c_off, c_len);
                }
            }
            if let Some(ref tx_p) = v.tx_mode_for {
                let ridx = *ridx_by_name.get(tx_p).unwrap();
                if v.tx_stack_pub {
                    let c0 = b.dag.const_u64(0);
                    let ln = b.region_len_node(ridx);
                    b.add_exit_pub_range(ridx, c0, ln);
                    if matches!(decl.dirs.ret, Some(RetDirective::OptUsize(..))) {
                        b.add_alt_exit_pub_range(ridx, c0, ln);
                    }
                } else if v.tx_stack_secret {
                    if let Some((_, spec)) = decl.dirs.exit_pub.iter().find(|(p, _)| p == tx_p) {
                        if let PubRangeSpec::Const(off, len) = spec {
                            let c_off = b.exit_const_u64(*off);
                            let c_len = b.exit_const_u64(*len);
                            b.add_exit_pub_range(ridx, c_off, c_len);
                        }
                    } else if let Some(ev) = opt_usize_ev {
                        let c0 = b.exit_const_u64(0);
                        b.add_exit_pub_range(ridx, c0, ev);
                    }
                    if decl.dirs.alt_untouched.contains(tx_p) {
                        b.add_alt_exit_untouched_region(ridx);
                    }
                }
            } else {
                for pname in &decl.dirs.alt_untouched {
                    let ridx = *ridx_by_name
                        .get(pname)
                        .ok_or_else(|| format!("alt_untouched: unknown param `{pname}`"))?;
                    b.add_alt_exit_untouched_region(ridx);
                }
            }
        }

        let spec = b.build(rb, rd)?;
        if decl.dirs.public_only {
            Self::assert_public_only_spec(&spec, &allow_out_buf_ridxs)?;
        }
        Ok(spec)
    }
}

fn resolve_ro_kind_default(
    pname: &str,
    is_secret_wrapper: bool,
    is_pub_wrapper: bool,
    dirs: &ContractDirectives,
    v: &VariantOpts,
    m3_mode: bool,
) -> (RegionKind, RegionDefault) {
    if is_pub_wrapper {
        return (RegionKind::StackArgRo, RegionDefault::PubUnknown);
    }
    if v.rdata_modes
        .iter()
        .any(|(rp, mode, _)| rp == pname && *mode)
    {
        return (RegionKind::PublicRo, RegionDefault::Secret);
    }
    if v.pub_alt_list.contains(&pname.to_string()) && v.all_pub_mode {
        return (RegionKind::StackArgRo, RegionDefault::PubUnknown);
    }
    let is_secret = is_secret_wrapper
        || dirs.secret_params.contains(pname)
        || (m3_mode && dirs.m3_secret_params.contains(pname))
        || (!m3_mode && dirs.m2_secret_params.contains(pname));
    if is_secret {
        (RegionKind::SecretRo, RegionDefault::Secret)
    } else if m3_mode && dirs.m3_stack_secret_params.contains(pname) {
        (RegionKind::StackArgRo, RegionDefault::Secret)
    } else {
        (RegionKind::StackArgRo, RegionDefault::PubUnknown)
    }
}

fn assign_slot_ptr(b: &mut ContractSpecBuilder, slot: usize, node: u16) {
    match slot {
        0 => b.set_entry_reg_node(REG_RCX, node),
        1 => b.set_entry_reg_node(REG_RDX, node),
        2 => b.set_entry_reg_node(REG_R8, node),
        3 => b.set_entry_reg_node(REG_R9, node),
        s => b.set_entry_stack_arg_node((0x20 + (s - 4) * 8) as u32, node),
    }
}

fn assign_slot_const(b: &mut ContractSpecBuilder, slot: usize, val: u64) {
    match slot {
        0 => b.set_entry_reg_const(REG_RCX, val),
        1 => b.set_entry_reg_const(REG_RDX, val),
        2 => b.set_entry_reg_const(REG_R8, val),
        3 => b.set_entry_reg_const(REG_R9, val),
        s => {
            let c = b.dag.const_u64(val);
            b.set_entry_stack_arg_node((0x20 + (s - 4) * 8) as u32, c);
        }
    }
}

fn assign_slot_scalar(
    b: &mut ContractSpecBuilder,
    slot: usize,
    node: u16,
    bits: u8,
    raw_reg: bool,
) {
    if raw_reg || bits == 64 {
        assign_slot_ptr(b, slot, node);
        return;
    }
    match (slot, bits) {
        (0, 8) => b.set_entry_reg_u8_node(REG_RCX, node),
        (1, 8) => b.set_entry_reg_u8_node(REG_RDX, node),
        (2, 8) => b.set_entry_reg_u8_node(REG_R8, node),
        (3, 8) => b.set_entry_reg_u8_node(REG_R9, node),
        (s, 8) => b.set_entry_stack_arg_u8_node((0x20 + (s - 4) * 8) as u32, node),
        (0, 16) => b.set_entry_reg_u16_node(REG_RCX, node),
        (1, 16) => b.set_entry_reg_u16_node(REG_RDX, node),
        (2, 16) => b.set_entry_reg_u16_node(REG_R8, node),
        (3, 16) => b.set_entry_reg_u16_node(REG_R9, node),
        (s, 16) => b.set_entry_stack_arg_u16_node((0x20 + (s - 4) * 8) as u32, node),
        (0, 32) => b.set_entry_reg_u32_node(REG_RCX, node),
        (1, 32) => b.set_entry_reg_u32_node(REG_RDX, node),
        (2, 32) => b.set_entry_reg_u32_node(REG_R8, node),
        (3, 32) => b.set_entry_reg_u32_node(REG_R9, node),
        (s, 32) => b.set_entry_stack_arg_u32_node((0x20 + (s - 4) * 8) as u32, node),
        _ => assign_slot_ptr(b, slot, node),
    }
}

#[derive(Clone, Debug, Default)]
struct VariantOpts {
    spec_name: String,
    all_pub_mode: bool,
    pub_alt_list: Vec<String>,
    pub_out_mode: bool,
    aliased: bool,
    rdata_modes: Vec<(String, bool, Option<u64>)>,
    opt_ptr_none: Option<String>,
    tx_mode_for: Option<String>,
    tx_is_sink: bool,
    tx_stack_pub: bool,
    tx_stack_secret: bool,
}

fn expand_variants(decl: &ParsedContractDecl, m3_mode: bool) -> Vec<VariantOpts> {
    let base_name = decl.spec_name.clone();
    if let Some((ref tx_p, ref kind)) = decl.dirs.tx_modes {
        let mk = |sfx: &str, sink: bool, spub: bool, ssec: bool| VariantOpts {
            spec_name: if sfx.is_empty() {
                base_name.clone()
            } else {
                format!("{base_name}{sfx}")
            },
            tx_mode_for: Some(tx_p.clone()),
            tx_is_sink: sink,
            tx_stack_pub: spub,
            tx_stack_secret: ssec,
            ..Default::default()
        };
        if !m3_mode {
            return vec![mk("@stack_tx", false, false, true)];
        }
        return match kind {
            TxModeKind::SinkPubSecret => vec![
                mk("", true, false, false),
                mk("@stack_tx_pub", false, true, false),
                mk("@stack_tx", false, false, true),
            ],
            TxModeKind::SinkSecret => vec![
                mk("", true, false, false),
                mk("@stack_tx", false, false, true),
            ],
        };
    }

    if let Some(ref opt_p) = decl.dirs.opt_ptr {
        return vec![
            VariantOpts {
                spec_name: base_name.clone(),
                ..Default::default()
            },
            VariantOpts {
                spec_name: format!("{base_name}@no_ticket"),
                opt_ptr_none: Some(opt_p.clone()),
                ..Default::default()
            },
        ];
    }

    if decl.dirs.pub_out_alt.is_some() {
        let mut out = vec![VariantOpts {
            spec_name: base_name.clone(),
            pub_out_mode: true,
            ..Default::default()
        }];
        if m3_mode {
            out.push(VariantOpts {
                spec_name: format!("{base_name}@secret_out"),
                pub_out_mode: false,
                ..Default::default()
            });
        }
        return out;
    }

    if !decl.dirs.rdata_alt.is_empty() {
        if decl.dirs.rdata_alt.len() == 2 {
            let (ref p0, max0) = decl.dirs.rdata_alt[0];
            let (ref p1, max1) = decl.dirs.rdata_alt[1];
            return vec![
                VariantOpts {
                    spec_name: base_name.clone(),
                    rdata_modes: vec![(p0.clone(), false, max0), (p1.clone(), false, max1)],
                    ..Default::default()
                },
                VariantOpts {
                    spec_name: format!("{base_name}@kr"),
                    rdata_modes: vec![(p0.clone(), true, max0), (p1.clone(), false, max1)],
                    ..Default::default()
                },
                VariantOpts {
                    spec_name: format!("{base_name}@mr"),
                    rdata_modes: vec![(p0.clone(), false, max0), (p1.clone(), true, max1)],
                    ..Default::default()
                },
                VariantOpts {
                    spec_name: format!("{base_name}@kmr"),
                    rdata_modes: vec![(p0.clone(), true, max0), (p1.clone(), true, max1)],
                    ..Default::default()
                },
            ];
        }
        let (ref rp, rmax) = decl.dirs.rdata_alt[0];
        return vec![
            VariantOpts {
                spec_name: base_name.clone(),
                rdata_modes: vec![(rp.clone(), false, rmax)],
                ..Default::default()
            },
            VariantOpts {
                spec_name: format!("{base_name}@rdata"),
                rdata_modes: vec![(rp.clone(), true, rmax)],
                ..Default::default()
            },
        ];
    }

    if let Some(ref rp) = decl.dirs.rdata_primary {
        return vec![
            VariantOpts {
                spec_name: base_name.clone(),
                rdata_modes: vec![(rp.clone(), true, None)],
                ..Default::default()
            },
            VariantOpts {
                spec_name: format!("{base_name}@stack"),
                rdata_modes: vec![(rp.clone(), false, None)],
                ..Default::default()
            },
        ];
    }

    let pub_list = decl.dirs.pub_alt.clone().unwrap_or_default();
    let has_pub_alt = decl.dirs.pub_alt.is_some();
    let has_alias = decl.dirs.alias.is_some();
    if has_pub_alt && !m3_mode {
        let all_pub = decl.dirs.pub_alt_m2_pub;
        let pfx = if all_pub {
            format!("{base_name}@pub")
        } else {
            base_name.clone()
        };
        let mut out = vec![VariantOpts {
            spec_name: pfx,
            all_pub_mode: all_pub,
            pub_alt_list: pub_list.clone(),
            ..Default::default()
        }];
        if has_alias {
            let sfx = if all_pub { "@pub_same" } else { "@same" };
            out.push(VariantOpts {
                spec_name: format!("{base_name}{sfx}"),
                all_pub_mode: all_pub,
                pub_alt_list: pub_list,
                aliased: true,
                ..Default::default()
            });
        }
        return out;
    }

    match (has_pub_alt, has_alias) {
        (true, true) => vec![
            VariantOpts {
                spec_name: format!("{base_name}@pub"),
                all_pub_mode: true,
                pub_alt_list: pub_list.clone(),
                ..Default::default()
            },
            VariantOpts {
                spec_name: format!("{base_name}@pub_same"),
                all_pub_mode: true,
                pub_alt_list: pub_list.clone(),
                aliased: true,
                ..Default::default()
            },
            VariantOpts {
                spec_name: base_name.clone(),
                pub_alt_list: pub_list.clone(),
                ..Default::default()
            },
            VariantOpts {
                spec_name: format!("{base_name}@same"),
                pub_alt_list: pub_list,
                aliased: true,
                ..Default::default()
            },
        ],
        (true, false) => vec![
            VariantOpts {
                spec_name: format!("{base_name}@pub"),
                all_pub_mode: true,
                pub_alt_list: pub_list.clone(),
                ..Default::default()
            },
            VariantOpts {
                spec_name: base_name,
                pub_alt_list: pub_list,
                ..Default::default()
            },
        ],
        (false, true) => vec![
            VariantOpts {
                spec_name: base_name.clone(),
                ..Default::default()
            },
            VariantOpts {
                spec_name: format!("{base_name}@same"),
                aliased: true,
                ..Default::default()
            },
        ],
        (false, false) => vec![VariantOpts {
            spec_name: base_name,
            ..Default::default()
        }],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dsl_parses_verus_named_ret_and_secret_pub_wrappers() {
        let decl = parse_contract_attr(
            "m3, layer = L0, exit_pub(sret)",
            "pub fn foo(sk: &Secret<[u8; 32]>, pk: &Pub<[u8; 32]>) -> (out: [u8; 48]) requires sk@.len() == 32 {",
            None,
        )
        .expect("valid @ct_contract");
        assert_eq!(decl.sig.fn_name, "foo");
        assert_eq!(decl.sig.ret_ty, "[u8; 48]");
        assert!(decl.module_id.in_secrecy_steady_state());
        assert_eq!(decl.module_id.layer(), "L0");
        assert!(matches!(
            classify_type(&decl.sig.params[0].ty),
            Ok(ParamKind::FixedPtr {
                len: 32,
                is_secret_wrapper: true,
                ..
            })
        ));
        assert!(matches!(
            classify_type(&decl.sig.params[1].ty),
            Ok(ParamKind::FixedPtr {
                len: 32,
                is_pub_wrapper: true,
                ..
            })
        ));
    }

    #[test]
    fn dsl_parses_impl_self_and_dynamic_source_id() {
        let decl = parse_contract_attr(
            "public_only, ret = bool",
            "pub fn check(&mut self, x: u32) -> bool {",
            Some("MyStruct"),
        )
        .expect("valid impl @ct_contract");
        assert_eq!(decl.fn_suffix, "MyStruct::check");
        assert!(matches!(decl.module_id, BoundaryModuleId::Source(_)));
        assert_eq!(decl.sig.params[0].ty, "&mut MyStruct");
    }

    #[test]
    fn dsl_rejects_unknown_directive_and_bad_id() {
        assert!(
            parse_contract_attr("bogus_flag", "pub fn a() {}", None).is_err(),
            "unknown flag must fail"
        );
        assert!(
            parse_contract_attr("id = NonExistentModuleId", "pub fn b() {}", None).is_err(),
            "unknown id must fail"
        );
        assert!(
            parse_contract_attr("entry_pub(a, 0..bad)", "pub fn c(a: &[u8; 4]) {}", None).is_err(),
            "malformed range must fail"
        );
    }
}
