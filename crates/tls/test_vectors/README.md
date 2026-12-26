# Test vectors for `uws-tls` post-quantum modules

All vectors in this directory are vendored subsets of the official NIST ACVP sample
vectors. Nothing here was generated locally.

- **Source repository:** <https://github.com/usnistgov/ACVP-Server>
- **Commit:** `c719d09ba78c58c8a2083f0967c23fafb2e088bc` (`master` at the time of
  extraction, 2026-12-03). All files used for Checkpoints 2 and 3 are taken from this one
  commit.
- **Directory:** `gen-val/json-files/<name>/internalProjection.json` (inputs and expected
  results together).

## `sha3_shake_acvp.txt` (Checkpoint 2)

One vector per line: `<ALG> <tcId> <msg-hex or -> <expected-output-hex>`. `-` is the empty
message. Parsed by `crates/tls/src/keccak/tests.rs` with `include_str!`.

| Algorithm | Source directory | Vectors |
|---|---|---:|
| SHA3-256 | `SHA3-256-2.0` | 11 |
| SHA3-512 | `SHA3-512-2.0` | 11 |
| SHAKE-128 | `SHAKE-128-1.0` | 15 |
| SHAKE-256 | `SHAKE-256-1.0` | 16 |

Selection rules (script kept out of the repo; rules are deterministic):

- Test types `AFT` (all algorithms) and `VOT` (SHAKE variable-output). `MCT` and `LDT`
  groups are skipped.
- Only byte-aligned vectors (`len % 8 == 0`, and `outLen % 8 == 0` for SHAKE), with message
  and output each at most 4096 bytes.
- **ACVP encodes the empty message as `"00"` with `len: 0`**; messages are truncated to
  `len / 8` bytes, so the empty message is stored as `-`.
- The selection targeted lengths around the sponge rate, but the NIST sample set only contains the lengths it contains, so the nearest available length was used in several cases. The **actual** lengths in the file are listed below (do not read more boundary coverage into the file than this).
- The Verus proof covers all message and output lengths; these vectors are spot checks of the spec and the exec code, not the source of boundary coverage. (Streaming tests re-chunk each message at 1, 7, rate-1, rate and rate+1 bytes, which exercises block boundaries at many offsets.)

- **SHA3-256** (rate 136): message bytes in file order: 0, 1, 135, 136, 1080, 1134, 1233, 1293, 3630, 3199, 3084; output bytes: 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32.
  - Boundary lengths absent from the file: [137, 271, 272, 273].
- **SHA3-512** (rate 72): message bytes in file order: 0, 1, 71, 72, 210, 681, 2727, 2871, 3313, 3300, 70; output bytes: 64, 64, 64, 64, 64, 64, 64, 64, 64, 64, 64.
  - Boundary lengths absent from the file: [73, 143, 144, 145].
- **SHAKE-128** (rate 168): message bytes in file order: 0, 1, 167, 166, 1513, 2858, 2, 16, 16, 16, 16, 16, 165, 164, 163; output bytes: 16, 16, 16, 16, 16, 16, 16, 167, 16, 373, 442, 406, 16, 16, 16.
  - Boundary lengths absent from the file: [168, 169, 335, 336, 337].
- **SHAKE-256** (rate 136): message bytes in file order: 0, 1, 135, 134, 1225, 2314, 32, 32, 32, 32, 32, 32, 32, 3403, 133, 132; output bytes: 32, 32, 32, 32, 32, 32, 16, 135, 277, 150, 234, 379, 445, 32, 32, 32.
  - Boundary lengths absent from the file: [136, 137, 271, 272, 273].

`tcId`s used:

- SHA3-256: 221, 87, 131, 1191, 434, 991, 458, 564, 1102, 1129, 158
- SHA3-512: 384, 118, 388, 680, 210, 139, 607, 122, 330, 448, 158
- SHAKE-128: 1392, 8, 1336, 1328, 1351, 1359, 16, 1460, 1407, 1410, 1411, 1501, 1320, 1312, 1304
- SHAKE-256: 1148, 8, 1080, 1072, 1095, 1103, 1236, 1185, 1506, 1155, 1161, 1171, 1198, 1111, 1064, 1056

(tcIds are unique within each source directory, not across algorithms.)

## `mlkem768_acvp.txt` (Checkpoint 3)

One vector per line, parsed by `crates/tls/src/mlkem/tests.rs` with `include_str!`:

- `KEYGEN <tcId> <d> <z> <ek> <dk>` (5 vectors from `ML-KEM-keyGen-FIPS203/internalProjection.json`, `tgId: 2`, `parameterSet: "ML-KEM-768"`)
- `ENCAP <tcId> <ek> <m> <c> <k>` (5 vectors from `ML-KEM-encapDecap-FIPS203/internalProjection.json`, `tgId: 2`, `function: "encapsulation"`)
- `DECAP <tcId> <dk> <c> <k> <valid|modified>` (all 10 vectors from `ML-KEM-encapDecap-FIPS203/internalProjection.json`, `tgId: 5`, `function: "decapsulation"`, covering both valid decapsulation and modified-ciphertext implicit rejection)
- `DKCHECK <tcId> <dk> <0|1>` (all 10 vectors from `ML-KEM-encapDecap-FIPS203/internalProjection.json`, `tgId: 9`, `function: "decapsulationKeyCheck"`: 5 pass, 5 fail)
- `EKCHECK <tcId> <ek> <0|1>` (all 10 vectors from `ML-KEM-encapDecap-FIPS203/internalProjection.json`, `tgId: 10`, `function: "encapsulationKeyCheck"`: 5 pass, 5 fail)

Total: 40 official NIST ACVP vectors from commit `c719d09ba78c58c8a2083f0967c23fafb2e088bc`.

`tcId`s used:

- `KEYGEN` (`tgId: 2`): 26, 27, 28, 29, 30
- `ENCAP` (`tgId: 2`): 26, 27, 28, 29, 30
- `DECAP` (`tgId: 5`): 86 (valid), 87 (modified), 88 (valid), 89 (valid), 90 (modified), 91 (modified), 92 (valid), 93 (modified), 94 (valid), 95 (modified)
- `DKCHECK` (`tgId: 9`): 126 (fail), 127 (pass), 128 (fail), 129 (fail), 130 (fail), 131 (pass), 132 (pass), 133 (pass), 134 (fail), 135 (pass)
- `EKCHECK` (`tgId: 10`): 136 (fail), 137 (fail), 138 (fail), 139 (pass), 140 (fail), 141 (fail), 142 (pass), 143 (pass), 144 (pass), 145 (pass)
