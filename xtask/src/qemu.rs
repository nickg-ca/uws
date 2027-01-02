use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

use crate::Opts;
use crate::Result;
use crate::build::image;
use crate::util::{build_dir, format_command_redacted};

const QEMU_TEST_TIMEOUT: Duration = Duration::from_secs(120);
/// `isa-debug-exit` status for `arch::QEMU_EXIT_SUCCESS` (0x10 << 1 | 1).
pub(crate) const QEMU_SUCCESS_STATUS: i32 = 33;

fn find_ovmf() -> Result<PathBuf> {
    if let Ok(p) = env::var("UWS_OVMF") {
        return Ok(PathBuf::from(p));
    }
    const CANDIDATES: &[&str] = &[
        "/opt/homebrew/share/qemu/edk2-x86_64-code.fd",
        "/usr/local/share/qemu/edk2-x86_64-code.fd",
        "/usr/share/OVMF/OVMF_CODE.fd",
        "/usr/share/OVMF/OVMF_CODE_4M.fd",
        "/usr/share/edk2/x64/OVMF_CODE.fd",
        "/usr/share/qemu/edk2-x86_64-code.fd",
    ];
    CANDIDATES
        .iter()
        .map(PathBuf::from)
        .find(|p| p.exists())
        .ok_or_else(|| "OVMF firmware not found; set UWS_OVMF".into())
}

/// The vars store matching a split OVMF code image, if one exists alongside it.
fn ovmf_vars(code: &Path) -> Option<PathBuf> {
    let name = code.file_name()?.to_str()?;
    let vars = name.replace("CODE", "VARS").replace("code", "vars");
    let path = code.with_file_name(vars);
    (path != code && path.exists()).then_some(path)
}

pub(crate) fn assert_qemu_selftest_markers(
    kernel_output: &str,
    expected_virtio_marker: &str,
    log: &Path,
) -> Result {
    let required = [
        expected_virtio_marker,
        "uws: HTTP/1.1 + TCP self-test OK",
        "uws: TLS 1.3 + HTTPS keep-alive self-test OK",
        "uws: UWSTLS02 bundle",
        "uws: gateway ping reply received from",
        "uws: boot self-test passed; halting",
    ];
    for marker in required {
        if !kernel_output.contains(marker) {
            return Err(format!(
                "QEMU boot test missing expected serial marker `{marker}`; full log in {}",
                log.display()
            ));
        }
    }
    Ok(())
}

pub(crate) fn qemu(opts: &Opts) -> Result {
    let smp = opts.smp.unwrap_or(if opts.pod_vault { 2 } else { 1 });
    if opts.pod_vault && (smp < 2 || !smp.is_multiple_of(2)) {
        return Err(format!(
            "--pod-vault requires an even --smp >= 2 (got --smp={smp})"
        ));
    }
    let disk_raw = image(opts, opts.test)?;
    let virtio_dev = if opts.legacy_virtio {
        if smp > 1 {
            format!(
                "virtio-net-pci,netdev=n0,disable-modern=on,mq=on,vectors={}",
                2 * smp + 2
            )
        } else {
            "virtio-net-pci,netdev=n0,disable-modern=on".to_string()
        }
    } else if smp > 1 {
        format!("virtio-net-pci,netdev=n0,mq=on,vectors={}", 2 * smp + 2)
    } else {
        "virtio-net-pci,netdev=n0".to_string()
    };
    let cpu_model = if opts.scalar_cpu {
        "qemu64,+rdrand,+rdseed,+smep,+smap"
    } else {
        "Broadwell,+rdrand,+rdseed,+smep,+smap"
    };
    if !opts.test {
        let mut c = qemu_base_command_with_smp_cpu_and_net_device(
            &disk_raw,
            smp,
            cpu_model,
            "user,id=n0,hostfwd=tcp:127.0.0.1:18080-:80,hostfwd=tcp:127.0.0.1:18443-:443",
            &virtio_dev,
        )?;
        eprintln!("xtask: $ {}", format_command_redacted(&c));
        let status = c.status().map_err(|e| e.to_string())?;
        return match status.code() {
            Some(QEMU_SUCCESS_STATUS) | Some(0) => Ok(()),
            _ => Err(format!("qemu exited with {status}")),
        };
    }

    let (log, expected_marker, pass_msg) = if opts.legacy_virtio {
        (
            build_dir().join(if smp > 1 {
                format!("qemu-legacy-smp{smp}.log")
            } else {
                "qemu-legacy.log".to_string()
            }),
            "initialized (legacy I/O",
            if smp > 1 {
                format!("xtask: QEMU legacy virtio-net SMP={smp} boot test passed")
            } else {
                "xtask: QEMU legacy virtio-net boot test passed".to_string()
            },
        )
    } else if opts.pod_vault {
        (
            build_dir().join(format!("qemu-pod-vault-smp{smp}.log")),
            "initialized (modern MMIO",
            format!("xtask: QEMU pod-vault SMP={smp} boot test passed"),
        )
    } else {
        (
            build_dir().join(if smp > 1 {
                format!("qemu-smp{smp}.log")
            } else {
                "qemu.log".to_string()
            }),
            "initialized (modern MMIO",
            if smp > 1 {
                format!("xtask: QEMU SMP={smp} boot test passed")
            } else {
                "xtask: QEMU boot test passed".to_string()
            },
        )
    };
    let kernel_output =
        run_qemu_test_disk_with_smp_cpu_and_device(&disk_raw, smp, cpu_model, &log, &virtio_dev)?;
    assert_qemu_selftest_markers(&kernel_output, expected_marker, &log)?;
    let expected_smp_marker = if smp == 1 {
        "uws: SMP: 1 core online".to_string()
    } else {
        format!("uws: SMP: {smp} cores online")
    };
    for marker in [
        expected_smp_marker.as_str(),
        "CR3 isolation verified, ARENA locked R--",
    ] {
        if !kernel_output.contains(marker) {
            return Err(format!(
                "QEMU SMP={smp} boot test missing expected serial marker `{marker}`; full log in {}",
                log.display()
            ));
        }
    }
    if opts.pod_vault {
        for marker in [
            "pod-vault=1",
            "Core 0 frontend vault-unmapped",
            "Core 1 pod-vault NIC-unmapped",
            "pod-vault isolation verified",
        ] {
            if !kernel_output.contains(marker) {
                return Err(format!(
                    "QEMU pod-vault SMP={smp} boot test missing expected serial marker `{marker}`; full log in {}",
                    log.display()
                ));
            }
        }
    }
    eprint!("{kernel_output}");
    eprintln!("{pass_msg}");
    Ok(())
}

pub(crate) fn qemu_base_command(disk_raw: &Path, netdev: &str) -> Result<Command> {
    qemu_base_command_with_net_device(disk_raw, netdev, "virtio-net-pci,netdev=n0")
}

pub(crate) fn qemu_base_command_with_net_device(
    disk_raw: &Path,
    netdev: &str,
    virtio_net_device: &str,
) -> Result<Command> {
    qemu_base_command_with_cpu_and_net_device(
        disk_raw,
        "Broadwell,+rdrand,+rdseed,+smep,+smap",
        netdev,
        virtio_net_device,
    )
}

pub(crate) fn qemu_base_command_with_cpu_and_net_device(
    disk_raw: &Path,
    cpu_model: &str,
    netdev: &str,
    virtio_net_device: &str,
) -> Result<Command> {
    qemu_base_command_with_smp_cpu_and_net_device(disk_raw, 1, cpu_model, netdev, virtio_net_device)
}

pub(crate) fn qemu_base_command_with_smp_cpu_and_net_device(
    disk_raw: &Path,
    smp: usize,
    cpu_model: &str,
    netdev: &str,
    virtio_net_device: &str,
) -> Result<Command> {
    let ovmf = find_ovmf()?;
    let mem_arg = if smp > 2 { "512M" } else { "256M" };
    let mut c = Command::new("qemu-system-x86_64");
    c.args([
        "-machine", "q35", "-cpu", cpu_model, "-m", mem_arg, "-display", "none", "-serial", "stdio",
    ]);
    if smp > 1 {
        c.args(["-smp", &smp.to_string()]);
    }
    c.args(["-no-reboot"])
        .args(["-netdev", netdev, "-device", virtio_net_device])
        .args(["-device", "isa-debug-exit,iobase=0xf4,iosize=0x04"])
        .arg("-drive")
        .arg(format!(
            "if=pflash,format=raw,readonly=on,file={}",
            ovmf.display()
        ));
    if let Some(vars) = ovmf_vars(&ovmf) {
        let copy = disk_raw.with_extension("ovmf-vars.fd");
        fs::copy(&vars, &copy).map_err(|e| format!("copy {}: {e}", vars.display()))?;
        c.arg("-drive")
            .arg(format!("if=pflash,format=raw,file={}", copy.display()));
    }
    c.arg("-drive")
        .arg(format!("format=raw,file={}", disk_raw.display()));
    Ok(c)
}

pub(crate) fn run_qemu_test_disk_with_device(
    disk_raw: &Path,
    log: &Path,
    virtio_net_device: &str,
) -> Result<String> {
    run_qemu_test_disk_with_smp_cpu_and_device(
        disk_raw,
        1,
        "Broadwell,+rdrand,+rdseed,+smep,+smap",
        log,
        virtio_net_device,
    )
}

pub(crate) fn run_qemu_test_disk_with_smp_cpu_and_device(
    disk_raw: &Path,
    smp: usize,
    cpu_model: &str,
    log: &Path,
    virtio_net_device: &str,
) -> Result<String> {
    let mut c = qemu_base_command_with_smp_cpu_and_net_device(
        disk_raw,
        smp,
        cpu_model,
        "user,id=n0",
        virtio_net_device,
    )?;
    eprintln!("xtask: $ {}", format_command_redacted(&c));
    let log_file = fs::File::create(log).map_err(|e| e.to_string())?;
    let mut child = c
        .stdin(Stdio::null())
        .stdout(log_file.try_clone().map_err(|e| e.to_string())?)
        .stderr(log_file)
        .spawn()
        .map_err(|e| format!("spawn qemu: {e}"))?;
    let deadline = Instant::now() + QEMU_TEST_TIMEOUT;
    let status = loop {
        if let Some(s) = child.try_wait().map_err(|e| e.to_string())? {
            break Some(s);
        }
        if Instant::now() > deadline {
            let _ = child.kill();
            let _ = child.wait();
            break None;
        }
        thread::sleep(Duration::from_millis(100));
    };
    let output = fs::read_to_string(log).unwrap_or_default();
    let kernel_output: String = output
        .lines()
        .skip_while(|l| !l.starts_with("uws "))
        .map(|l| format!("  | {}\n", l.trim_end_matches('\r')))
        .collect();
    let tail = {
        let lines: Vec<&str> = output.lines().collect();
        let start = lines.len().saturating_sub(25);
        lines[start..].join("\n")
    };
    match status {
        Some(s) if s.code() == Some(QEMU_SUCCESS_STATUS) => Ok(kernel_output),
        Some(s) => Err(format!(
            "QEMU boot test failed ({s}); full log in {}\n--- tail ---\n{tail}",
            log.display()
        )),
        None => Err(format!(
            "QEMU boot test timed out; full log in {}\n--- tail ---\n{tail}",
            log.display()
        )),
    }
}
