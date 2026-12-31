# Exact E2M1 FP4 Hardware-Scale Worst-Case Bound (23/887) and 8,192-Row Shared-Rotation Obstruction (4,566) in Lean 4.36.0

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/fp4-e2m1-exact-quantization-bounds>  
**Release:** `v1.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Machine-checked exact quantization error bounds in pure-Init Lean 4.36.0 (`Upper`, `Lower`, `Rotation` modules, 0 `sorry`/0 `native_decide`, 14/14 negative controls):
- **G=1 hardware-scale worst-case optimal relative squared row error = exactly `23/887` (~0.0259301015)** for 16-element real rows with peak in `[4, 8)`, non-negative E4M3 bytes `0..126`, and full E2M1 codes (attained uniquely up to sign/permutation by `(214, 9, ..., 9)/32`, optimal bytes `{56, 57, 65, 73}`).
- **Shared-rotation obstruction**: lifts the certified failure lower bound on the fixed 8,192-row batch from `897` to **`4,566`**.

## Honest Scope & Open Boundaries

Applies strictly to the specified 16-element G=1 E4M3/E2M1 model and stated 8,192-row benchmark batch; not a full-LLM accuracy benchmark.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `15` (60,019 bytes uncompressed; `5` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=5 err=0, json_checked=2 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
