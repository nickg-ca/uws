#!/usr/bin/env python3
"""Package a UEFI BOOTX64.EFI binary into a 1 GiB GCE-compatible oldgnu tar.gz."""
import struct
import subprocess
import sys
import zlib
from pathlib import Path

SECTOR = 512
TOTAL_SECTORS = 2_097_152  # 1 GiB
ESP_START_LBA = 2048
ESP_SECTORS = 126_976  # 62 MiB FAT16 ESP


def crc32(data: bytes) -> int:
    return zlib.crc32(data) & 0xFFFFFFFF


def populate_fat16_esp(efi: bytes) -> bytearray:
    esp = bytearray(ESP_SECTORS * SECTOR)
    sectors_per_cluster = 4
    cluster_bytes = SECTOR * sectors_per_cluster
    reserved_sectors = 1
    num_fats = 2
    fat_sectors = 128
    root_entries = 512
    root_sectors = (root_entries * 32) // SECTOR

    esp[0:3] = b"\xeb\x3c\x90"
    esp[3:11] = b"UWSFAT16"
    struct.pack_into("<H", esp, 11, SECTOR)
    esp[13] = sectors_per_cluster
    struct.pack_into("<H", esp, 14, reserved_sectors)
    esp[16] = num_fats
    struct.pack_into("<H", esp, 17, root_entries)
    esp[21] = 0xF8
    struct.pack_into("<H", esp, 22, fat_sectors)
    struct.pack_into("<H", esp, 24, 32)
    struct.pack_into("<H", esp, 26, 64)
    struct.pack_into("<I", esp, 28, 2048)
    struct.pack_into("<I", esp, 32, ESP_SECTORS)
    esp[36] = 0x80
    esp[38] = 0x29
    struct.pack_into("<I", esp, 39, 0x75777301)
    esp[43:54] = b"UWS_ESP    "
    esp[54:62] = b"FAT16   "
    esp[510:512] = b"\x55\xaa"

    file_clusters = max(1, (len(efi) + cluster_bytes - 1) // cluster_bytes)
    last_cluster = 4 + file_clusters - 1
    assert last_cluster < 0xFFF0, "BOOTX64.EFI too large for FAT16 ESP"

    for fat_idx in range(num_fats):
        fat_off = (reserved_sectors + fat_idx * fat_sectors) * SECTOR
        struct.pack_into("<H", esp, fat_off + 0 * 2, 0xFFF8)
        struct.pack_into("<H", esp, fat_off + 1 * 2, 0xFFFF)
        struct.pack_into("<H", esp, fat_off + 2 * 2, 0xFFFF)
        struct.pack_into("<H", esp, fat_off + 3 * 2, 0xFFFF)
        for c in range(4, last_cluster + 1):
            struct.pack_into("<H", esp, fat_off + c * 2, 0xFFFF if c == last_cluster else c + 1)

    def write_dir_entry(off: int, name11: bytes, attr: int, cluster: int, size: int) -> None:
        esp[off : off + 11] = name11
        esp[off + 11] = attr
        struct.pack_into("<H", esp, off + 26, cluster)
        struct.pack_into("<I", esp, off + 28, size)

    root_off = (reserved_sectors + num_fats * fat_sectors) * SECTOR
    write_dir_entry(root_off, b"EFI        ", 0x10, 2, 0)
    data_off = root_off + root_sectors * SECTOR

    def cluster_off(cl: int) -> int:
        return data_off + (cl - 2) * cluster_bytes

    efi_dir = cluster_off(2)
    write_dir_entry(efi_dir, b".          ", 0x10, 2, 0)
    write_dir_entry(efi_dir + 32, b"..         ", 0x10, 0, 0)
    write_dir_entry(efi_dir + 64, b"BOOT       ", 0x10, 3, 0)

    boot_dir = cluster_off(3)
    write_dir_entry(boot_dir, b".          ", 0x10, 3, 0)
    write_dir_entry(boot_dir + 32, b"..         ", 0x10, 2, 0)
    write_dir_entry(boot_dir + 64, b"BOOTX64 EFI", 0x20, 4, len(efi))

    file_off = cluster_off(4)
    esp[file_off : file_off + len(efi)] = efi
    return esp


def build_parts(efi: bytes) -> tuple[bytearray, bytearray, bytearray]:
    esp_end_lba = ESP_START_LBA + ESP_SECTORS - 1
    head = bytearray(34 * SECTOR)
    tail = bytearray(33 * SECTOR)

    head[446 + 4] = 0xEE
    struct.pack_into("<I", head, 446 + 8, 1)
    struct.pack_into("<I", head, 446 + 12, TOTAL_SECTORS - 1)
    head[510:512] = b"\x55\xaa"

    entries = bytearray(128 * 128)
    entries[0:16] = bytes([0x28, 0x73, 0x2A, 0xC1, 0x1F, 0xF8, 0xD2, 0x11, 0xBA, 0x4B, 0x00, 0xA0, 0xC9, 0x3E, 0xC9, 0x3B])
    entries[16:32] = bytes([0x75, 0x77, 0x73, 0x01, 0x00, 0x00, 0x40, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x01])
    disk_guid = bytes([0x75, 0x77, 0x73, 0x00, 0x00, 0x00, 0x40, 0x00, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    struct.pack_into("<Q", entries, 32, ESP_START_LBA)
    struct.pack_into("<Q", entries, 40, esp_end_lba)
    name_u16 = "EFI System".encode("utf-16le")
    entries[56 : 56 + len(name_u16)] = name_u16
    entries_crc = crc32(entries)

    head[2 * SECTOR : 34 * SECTOR] = entries
    tail[0 : 32 * SECTOR] = entries

    def write_gpt_hdr(buf: bytearray, off: int, my_lba: int, alt_lba: int, entries_lba: int) -> None:
        buf[off : off + 8] = b"EFI PART"
        struct.pack_into("<I", buf, off + 8, 0x00010000)
        struct.pack_into("<I", buf, off + 12, 92)
        struct.pack_into("<Q", buf, off + 24, my_lba)
        struct.pack_into("<Q", buf, off + 32, alt_lba)
        struct.pack_into("<Q", buf, off + 40, 34)
        struct.pack_into("<Q", buf, off + 48, TOTAL_SECTORS - 34)
        buf[off + 56 : off + 72] = disk_guid
        struct.pack_into("<Q", buf, off + 72, entries_lba)
        struct.pack_into("<I", buf, off + 80, 128)
        struct.pack_into("<I", buf, off + 84, 128)
        struct.pack_into("<I", buf, off + 88, entries_crc)
        struct.pack_into("<I", buf, off + 16, crc32(buf[off : off + 92]))

    write_gpt_hdr(head, SECTOR, 1, TOTAL_SECTORS - 1, 2)
    write_gpt_hdr(tail, 32 * SECTOR, TOTAL_SECTORS - 1, 1, TOTAL_SECTORS - 33)
    return head, populate_fat16_esp(efi), tail


def main() -> None:
    if len(sys.argv) != 3:
        print(f"usage: {sys.argv[0]} <BOOTX64.EFI> <out.tar.gz>", file=sys.stderr)
        sys.exit(2)
    efi_path = Path(sys.argv[1])
    out_path = Path(sys.argv[2])
    efi = efi_path.read_bytes()
    head, esp, tail = build_parts(efi)

    hdr = bytearray(512)
    hdr[0:8] = b"disk.raw"
    hdr[100:108] = b"0000644\0"
    hdr[108:116] = b"0000000\0"
    hdr[116:124] = b"0000000\0"
    hdr[124:136] = b"10000000000\0"
    hdr[136:148] = b"00000000000\0"
    hdr[148:156] = b"        "
    hdr[156] = ord("0")
    hdr[257:265] = b"ustar  \0"
    hdr[265:269] = b"root"
    hdr[297:301] = b"root"
    csum = sum(hdr)
    hdr[148:156] = f"{csum:06o}\0 ".encode("ascii")

    zeros = bytes(65536)

    def write_zeros(w, n: int) -> None:
        while n > 0:
            chunk = min(n, len(zeros))
            w.write(zeros[:chunk])
            n -= chunk

    with out_path.open("wb") as out_f:
        proc = subprocess.Popen(["gzip", "-1"], stdin=subprocess.PIPE, stdout=out_f)
        assert proc.stdin is not None
        proc.stdin.write(hdr)
        proc.stdin.write(head)
        write_zeros(proc.stdin, (ESP_START_LBA - 34) * SECTOR)
        proc.stdin.write(esp)
        after_esp = ESP_START_LBA + ESP_SECTORS
        backup_lba = TOTAL_SECTORS - 33
        write_zeros(proc.stdin, (backup_lba - after_esp) * SECTOR)
        proc.stdin.write(tail)
        write_zeros(proc.stdin, 1024)
        proc.stdin.close()
        rc = proc.wait()
        assert rc == 0, f"gzip failed with {rc}"
    print(f"Wrote {out_path} ({out_path.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
