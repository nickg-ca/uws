use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};

use crate::Result;

// ---------------------------------------------------------------------------
// Deterministic GPT + FAT16 EFI System Partition disk builder
// ---------------------------------------------------------------------------

fn crc32(data: &[u8]) -> u32 {
    let mut crc = 0xffff_ffffu32;
    for &b in data {
        crc ^= b as u32;
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xedb8_8320 & mask);
        }
    }
    !crc
}

const SECTOR: usize = 512;
// GCE requires raw disk images to be a multiple of 1 GiB (1,073,741,824 bytes).
const TOTAL_SECTORS: u64 = 2_097_152; // 1 GiB
const DISK_SIZE_BYTES: u64 = TOTAL_SECTORS * (SECTOR as u64);
const ESP_START_LBA: u64 = 2048; // 1 MiB alignment
const ESP_SECTORS: u64 = 126_976; // 62 MiB FAT16 ESP

struct DiskParts {
    head: Vec<u8>, // LBA 0..34 (MBR + primary GPT)
    esp: Vec<u8>,  // LBA 2048..2048+ESP_SECTORS
    tail: Vec<u8>, // LBA TOTAL_SECTORS-33..TOTAL_SECTORS (backup GPT)
}

fn build_disk_parts(efi_binary: &[u8]) -> Result<DiskParts> {
    const ESP_END_LBA: u64 = ESP_START_LBA + ESP_SECTORS - 1;

    let mut head = vec![0u8; 34 * SECTOR];
    let mut tail = vec![0u8; 33 * SECTOR];

    // 1. Protective MBR at LBA 0.
    let mbr = &mut head[0..SECTOR];
    mbr[446 + 4] = 0xee; // GPT Protective
    mbr[446 + 8..446 + 12].copy_from_slice(&1u32.to_le_bytes());
    mbr[446 + 12..446 + 16].copy_from_slice(&((TOTAL_SECTORS as u32) - 1).to_le_bytes());
    mbr[510] = 0x55;
    mbr[511] = 0xaa;

    // 2. Partition table entries (128 entries x 128 bytes = 16384 bytes = 32 sectors).
    let mut entries = vec![0u8; 128 * 128];
    let esp_type_guid: [u8; 16] = [
        0x28, 0x73, 0x2a, 0xc1, 0x1f, 0xf8, 0xd2, 0x11, 0xba, 0x4b, 0x00, 0xa0, 0xc9, 0x3e, 0xc9,
        0x3b,
    ];
    let part_guid: [u8; 16] = [
        0x75, 0x77, 0x73, 0x01, 0x00, 0x00, 0x40, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x01,
    ];
    let disk_guid: [u8; 16] = [
        0x75, 0x77, 0x73, 0x00, 0x00, 0x00, 0x40, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x00,
    ];
    entries[0..16].copy_from_slice(&esp_type_guid);
    entries[16..32].copy_from_slice(&part_guid);
    entries[32..40].copy_from_slice(&ESP_START_LBA.to_le_bytes());
    entries[40..48].copy_from_slice(&ESP_END_LBA.to_le_bytes());
    for (i, ch) in "EFI System".encode_utf16().enumerate() {
        entries[56 + i * 2..58 + i * 2].copy_from_slice(&ch.to_le_bytes());
    }
    let entries_crc = crc32(&entries);

    head[2 * SECTOR..34 * SECTOR].copy_from_slice(&entries);
    tail[0..32 * SECTOR].copy_from_slice(&entries);

    let backup_entries_lba = TOTAL_SECTORS - 33;
    let write_gpt_header = |sector: &mut [u8], my_lba: u64, alt_lba: u64, entries_lba: u64| {
        sector[0..8].copy_from_slice(b"EFI PART");
        sector[8..12].copy_from_slice(&0x0001_0000u32.to_le_bytes());
        sector[12..16].copy_from_slice(&92u32.to_le_bytes());
        sector[24..32].copy_from_slice(&my_lba.to_le_bytes());
        sector[32..40].copy_from_slice(&alt_lba.to_le_bytes());
        sector[40..48].copy_from_slice(&34u64.to_le_bytes());
        sector[48..56].copy_from_slice(&(TOTAL_SECTORS - 34).to_le_bytes());
        sector[56..72].copy_from_slice(&disk_guid);
        sector[72..80].copy_from_slice(&entries_lba.to_le_bytes());
        sector[80..84].copy_from_slice(&128u32.to_le_bytes());
        sector[84..88].copy_from_slice(&128u32.to_le_bytes());
        sector[88..92].copy_from_slice(&entries_crc.to_le_bytes());
        let hdr_crc = crc32(&sector[0..92]);
        sector[16..20].copy_from_slice(&hdr_crc.to_le_bytes());
    };
    write_gpt_header(&mut head[SECTOR..2 * SECTOR], 1, TOTAL_SECTORS - 1, 2);
    write_gpt_header(
        &mut tail[32 * SECTOR..33 * SECTOR],
        TOTAL_SECTORS - 1,
        1,
        backup_entries_lba,
    );

    // 3. Format the ESP as FAT16 and populate /EFI/BOOT/BOOTX64.EFI.
    let mut esp = vec![0u8; (ESP_SECTORS as usize) * SECTOR];
    populate_fat16_esp(&mut esp, efi_binary)?;
    Ok(DiskParts { head, esp, tail })
}

pub(crate) fn write_gpt_fat16_disk(raw_path: &Path, efi_binary: &[u8]) -> Result {
    use std::io::{Seek, SeekFrom, Write};
    let parts = build_disk_parts(efi_binary)?;
    let mut f =
        fs::File::create(raw_path).map_err(|e| format!("create {}: {e}", raw_path.display()))?;
    f.set_len(DISK_SIZE_BYTES).map_err(|e| e.to_string())?;
    f.seek(SeekFrom::Start(0)).map_err(|e| e.to_string())?;
    f.write_all(&parts.head).map_err(|e| e.to_string())?;
    f.seek(SeekFrom::Start(ESP_START_LBA * (SECTOR as u64)))
        .map_err(|e| e.to_string())?;
    f.write_all(&parts.esp).map_err(|e| e.to_string())?;
    f.seek(SeekFrom::Start((TOTAL_SECTORS - 33) * (SECTOR as u64)))
        .map_err(|e| e.to_string())?;
    f.write_all(&parts.tail).map_err(|e| e.to_string())?;
    f.flush().map_err(|e| e.to_string())?;
    eprintln!("xtask: wrote sparse {} (1 GiB)", raw_path.display());
    Ok(())
}

/// Write a GCE-compatible `oldgnu` tar.gz containing `disk.raw` (1 GiB) by piping
/// the oldgnu tar stream into `gzip -1`.
pub(crate) fn write_oldgnu_tar_gz(tar_gz: &Path, efi_binary: &[u8]) -> Result {
    use std::io::Write;
    let parts = build_disk_parts(efi_binary)?;
    let out_file =
        fs::File::create(tar_gz).map_err(|e| format!("create {}: {e}", tar_gz.display()))?;
    let mut child = Command::new("gzip")
        .arg("-1")
        .stdin(Stdio::piped())
        .stdout(out_file)
        .spawn()
        .map_err(|e| format!("spawn gzip: {e}"))?;
    {
        let stdin = child.stdin.as_mut().unwrap();
        let mut hdr = [0u8; 512];
        hdr[0..8].copy_from_slice(b"disk.raw");
        hdr[100..108].copy_from_slice(b"0000644\0");
        hdr[108..116].copy_from_slice(b"0000000\0");
        hdr[116..124].copy_from_slice(b"0000000\0");
        // 1,073,741,824 in octal is 10000000000.
        hdr[124..136].copy_from_slice(b"10000000000\0");
        hdr[136..148].copy_from_slice(b"00000000000\0");
        hdr[148..156].fill(b' ');
        hdr[156] = b'0';
        hdr[257..265].copy_from_slice(b"ustar  \0");
        hdr[265..269].copy_from_slice(b"root");
        hdr[297..301].copy_from_slice(b"root");
        let sum: u32 = hdr.iter().map(|&b| b as u32).sum();
        let csum_str = format!("{sum:06o}\0 ");
        hdr[148..156].copy_from_slice(csum_str.as_bytes());
        stdin.write_all(&hdr).map_err(|e| e.to_string())?;

        let write_zeros = |w: &mut dyn Write, mut bytes: usize| -> Result {
            let z = [0u8; 65536];
            while bytes > 0 {
                let n = bytes.min(z.len());
                w.write_all(&z[..n]).map_err(|e| e.to_string())?;
                bytes -= n;
            }
            Ok(())
        };

        stdin.write_all(&parts.head).map_err(|e| e.to_string())?;
        write_zeros(stdin, ((ESP_START_LBA - 34) as usize) * SECTOR)?;
        stdin.write_all(&parts.esp).map_err(|e| e.to_string())?;
        let after_esp_lba = ESP_START_LBA + ESP_SECTORS;
        let backup_lba = TOTAL_SECTORS - 33;
        write_zeros(stdin, ((backup_lba - after_esp_lba) as usize) * SECTOR)?;
        stdin.write_all(&parts.tail).map_err(|e| e.to_string())?;
        // Two 512-byte zero blocks mark end-of-archive.
        write_zeros(stdin, 1024)?;
    }
    let status = child.wait().map_err(|e| e.to_string())?;
    if !status.success() {
        return Err(format!("gzip failed: {status}"));
    }
    Ok(())
}

fn populate_fat16_esp(esp: &mut [u8], efi_binary: &[u8]) -> Result {
    const SECTOR: usize = 512;
    const SECTORS_PER_CLUSTER: usize = 4; // 2048 B/cluster
    const CLUSTER_BYTES: usize = SECTOR * SECTORS_PER_CLUSTER;
    const RESERVED_SECTORS: usize = 1;
    const NUM_FATS: usize = 2;
    const FAT_SECTORS: usize = 128;
    const ROOT_ENTRIES: usize = 512;
    const ROOT_SECTORS: usize = (ROOT_ENTRIES * 32) / SECTOR; // 32
    let total_sectors = (esp.len() / SECTOR) as u32;

    // Boot sector (BPB)
    let bpb = &mut esp[0..SECTOR];
    bpb[0..3].copy_from_slice(&[0xeb, 0x3c, 0x90]);
    bpb[3..11].copy_from_slice(b"UWSFAT16");
    bpb[11..13].copy_from_slice(&(SECTOR as u16).to_le_bytes());
    bpb[13] = SECTORS_PER_CLUSTER as u8;
    bpb[14..16].copy_from_slice(&(RESERVED_SECTORS as u16).to_le_bytes());
    bpb[16] = NUM_FATS as u8;
    bpb[17..19].copy_from_slice(&(ROOT_ENTRIES as u16).to_le_bytes());
    bpb[21] = 0xf8; // Fixed disk media
    bpb[22..24].copy_from_slice(&(FAT_SECTORS as u16).to_le_bytes());
    bpb[24..26].copy_from_slice(&32u16.to_le_bytes());
    bpb[26..28].copy_from_slice(&64u16.to_le_bytes());
    bpb[28..32].copy_from_slice(&2048u32.to_le_bytes());
    bpb[32..36].copy_from_slice(&total_sectors.to_le_bytes());
    bpb[36] = 0x80;
    bpb[38] = 0x29;
    bpb[39..43].copy_from_slice(&0x7577_7301u32.to_le_bytes());
    bpb[43..54].copy_from_slice(b"UWS_ESP    ");
    bpb[54..62].copy_from_slice(b"FAT16   ");
    bpb[510] = 0x55;
    bpb[511] = 0xaa;

    // Cluster allocation:
    //   2: /EFI directory
    //   3: /EFI/BOOT directory
    //   4..4+N: /EFI/BOOT/BOOTX64.EFI
    let file_clusters = efi_binary.len().div_ceil(CLUSTER_BYTES).max(1);
    let last_cluster = 4 + file_clusters - 1;
    if last_cluster >= 0xfff0 {
        return Err("BOOTX64.EFI too large for FAT16 ESP".into());
    }

    for fat_idx in 0..NUM_FATS {
        let fat_off = (RESERVED_SECTORS + fat_idx * FAT_SECTORS) * SECTOR;
        let fat = &mut esp[fat_off..fat_off + FAT_SECTORS * SECTOR];
        let set_fat = |fat: &mut [u8], cl: usize, val: u16| {
            fat[cl * 2..cl * 2 + 2].copy_from_slice(&val.to_le_bytes());
        };
        set_fat(fat, 0, 0xfff8);
        set_fat(fat, 1, 0xffff);
        set_fat(fat, 2, 0xffff); // /EFI
        set_fat(fat, 3, 0xffff); // /EFI/BOOT
        for c in 4..=last_cluster {
            let next = if c == last_cluster {
                0xffff
            } else {
                (c + 1) as u16
            };
            set_fat(fat, c, next);
        }
    }

    let write_dir_entry =
        |slot: &mut [u8], name11: &[u8; 11], attr: u8, cluster: u16, size: u32| {
            slot[0..11].copy_from_slice(name11);
            slot[11] = attr;
            slot[26..28].copy_from_slice(&cluster.to_le_bytes());
            slot[28..32].copy_from_slice(&size.to_le_bytes());
        };

    let root_off = (RESERVED_SECTORS + NUM_FATS * FAT_SECTORS) * SECTOR;
    write_dir_entry(
        &mut esp[root_off..root_off + 32],
        b"EFI        ",
        0x10,
        2,
        0,
    );

    let data_off = root_off + ROOT_SECTORS * SECTOR;
    let cluster_off = |cl: usize| data_off + (cl - 2) * CLUSTER_BYTES;

    // Cluster 2: /EFI
    let efi_dir = cluster_off(2);
    write_dir_entry(&mut esp[efi_dir..efi_dir + 32], b".          ", 0x10, 2, 0);
    write_dir_entry(
        &mut esp[efi_dir + 32..efi_dir + 64],
        b"..         ",
        0x10,
        0,
        0,
    );
    write_dir_entry(
        &mut esp[efi_dir + 64..efi_dir + 96],
        b"BOOT       ",
        0x10,
        3,
        0,
    );

    // Cluster 3: /EFI/BOOT
    let boot_dir = cluster_off(3);
    write_dir_entry(
        &mut esp[boot_dir..boot_dir + 32],
        b".          ",
        0x10,
        3,
        0,
    );
    write_dir_entry(
        &mut esp[boot_dir + 32..boot_dir + 64],
        b"..         ",
        0x10,
        2,
        0,
    );
    write_dir_entry(
        &mut esp[boot_dir + 64..boot_dir + 96],
        b"BOOTX64 EFI",
        0x20,
        4,
        efi_binary.len() as u32,
    );

    // Clusters 4..: BOOTX64.EFI
    let file_off = cluster_off(4);
    esp[file_off..file_off + efi_binary.len()].copy_from_slice(efi_binary);
    Ok(())
}
