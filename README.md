# Exact Quantization Minimax Bounds, Adaptive Hadamard Envelopes, and Shared-Rotation Barriers for 16-Element FP4 (E2M1)

Author: Zining Li (Independent Researcher)
Release: v1.0.0

This archive contains the complete pure-source verification suite for 16-element FP4 (E2M1) single-scale block quantization bounds, adaptive Hadamard preconditioning envelopes, shared-rotation failure barriers on `O(16)`, exact 3-support and 2-flat subfamily proofs, and certified C99 reference codec sources.

No binary artifacts, compiled `.olean` files, or `.pyc` caches ship in this package. All Python scripts use the Python 3 standard library only. All Lean 4 modules import `Init` only (zero Mathlib) and target Lean `v4.36.0`.

## Main Results

- **Free real single-scale minimax (16-element E2M1, relative squared error)**:
  `V = B / (1 + B)` in `[0.0241738514393461, 0.0241738514393462)`, where `d_i = sqrt(144+i) - sqrt(143+i)` for `i = 1..15` and `B = sum d_i^2`. Outside the cone (`max_{i>=1} |w_i| >= M/12`), a 3-scale convex certificate gives `L <= 241/10000 < V`.
- **Hardware `G=1` single-scale minimax (nonnegative E4M3 bytes `0..126`, peak in `[4, 8)`)**:
  Exact minimax `23/887` (about `0.0259301014656144`), uniquely attained up to signs and permutations at `(107/16, 9/32, ..., 9/32)` with exact tie bytes `[56, 57, 65, 73]`. Certified by a 23-leaf convex defect tree (`496` check points, depth `7`, `16` bytes `50..65`, max `4` candidate scales per leaf) and formalized in Lean `4.36.0` (`Shell.Statement`, `Price.finiteUpper`, `Price.exactSpike`). Away from the spike cone (`second >= peak/12`), the same tree proves `L <= 168529271/6499368320`.
- **Certified C99 reference encoder and decoder**:
  `c/encode.c` + `c/policy.h` (inputs in `1/1024` integer ticks, at most `4` candidate scales per leaf, 9-byte packed output) verified across `1,878` test rows covering all `23` leaves (`3` out-of-domain rows rejected untouched, midpoint tie mutation caught) under GCC `-std=c99 -Wall -Wextra -Werror -pedantic -O2 -fsanitize=undefined,bounds-strict -fno-sanitize-recover=all`. Note: `encode.c` is tested under UBSan and `bounds-strict` with a differential Python oracle; ASan and throughput benchmarks were not run on `encode.c`. `c/packed.c` is a companion dense streaming decoder tested across `3,316` pairs (`259` rejected) under the same UBSan and `bounds-strict` flags.
- **Shared-rotation failure barriers on `O(16)`**:
  There exists a single batch of `8,192` peak-6 real rows on which every shared rotation `R in O(16)` chosen after inspecting the batch fails on at least `[5174, 6103, 6298, 5045]` rows across the four strategies (`single`, `split8`, `split8_I_HD1`, `split8_I_HD1_HD2HD1`), giving a simultaneous minimum of `5045/8192` failures.
- **Adaptive preconditioning bounds and witness**:
  - Unsigned `{I, H_16}`, free scale: global `L <= 169/10000` (`0.016900`).
  - Unsigned `{I, H_16}`, hardware `G=1` on `[4, 8)`: global `L <= 23/1250` (`0.018400`).
  - Signed `{I, D_2 H_16 D_1}`, free scale: global `L <= 37/2500` (`0.014800`).
  - Explicit witness `w_* = (-16,-12,3,-3,5,-12,-51,15,8,-20,-42,4,-27,28,-23,-64)` (`||w_*||_2^2 = 11795`): free `{I, H_16}` lower bound `>= 57/5000` (`L(u) = 27859/2417975`, `L(v) = 395111/34535760`); `G=1` (scaled by `2^-6`) `L(u) = 109/9436` (unique byte `55`), `L(v) = 27/2359` (unique byte `56`).
- **Exact subfamilies**:
  - 3-support signed-Hadamard additive subfamily `(A, A-C, C, 0, ..., 0)` (`4 <= A < 8`, `0 <= 2C <= A`): exact `G=1` minimax `13/1813` at `(129/20, 79/20, 5/2, 0, ..., 0)` (dual Voronoi polygon and oriented boundary proofs).
  - 2-flat signed subfamily `{I, D_2 H_16 D_1}` (including `8+8` split): free lower bound `9/1691` at `(60, 36, 24, 0, ..., 0)/10`.

## Directory Layout

- `lean/` - `lean-toolchain` (`v4.36.0`), `lakefile.toml`, and 18 pure-`Init` Lean 4 modules (`7` in `Shell`, `11` for rotation barriers and adaptive bounds).
- `c/` - C99 sources `encode.c`, `policy.h`, and `packed.c`.
- `data/` - 10 rational JSON certificates (`free_outside.json`, `hardware_shell.json`, `hardware_witness.json`, `additive_polygons.json`, `signed_candidate.json`, `rotation_cert.json`, `uncertainty_ih_free.json`, `uncertainty_ih_hw.json`, `signed_l4_free.json`, `adaptive_lower.json`). All files are `<= 2 MiB`.
- `python/` - 16 pure-stdlib Python 3 verifiers covering primary checking, clean-room independent replay, and C99 differential testing.
- `verify_all.py` - Single-entry cold verification script (hygiene check, dual Python replay, C99 UBSan tests, Lean cold build, `leanchecker -v`, `#print axioms` check, and 35 destructive negative controls).
- `reproduce_all.sh` - Single-core POSIX wrapper around `verify_all.py`.
- `LICENSE` - MIT License.

## Reproduction

Requires Python 3.10+, GCC (C99 with UBSan), and Lean `v4.36.0` (`lean` and `leanchecker` on `PATH`).

```bash
./reproduce_all.sh
```

Strict isolated single-core invocation (matches the cold verification environment):

```bash
env -i PATH="<lean-4.36.0-bin>:/usr/bin:/bin" \
  MIMALLOC_ARENA_RESERVE=16384 \
  OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 \
  PYTHONDONTWRITEBYTECODE=1 \
  nice -n 10 taskset -c 0 python3 -IB verify_all.py
```

All Lean builds and C compilations run inside temporary directories so the archive tree remains clean. Peak resident memory stays under `2.5 GiB` when executed sequentially with `lean -j1 -M 2000` and `LEAN_NUM_THREADS` unset.

## Lean 4.36.0 Inventory and Disclosed `set_option` Directives

Total: `18` pure-`Init` modules, `229` `theorem` declarations, `101` `#print axioms` checks (`26` in `Shell.lean`, `75` across the remaining `11` modules). Zero `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `extern`, `implemented_by`, `run_tac`, `elab`, or `Mathlib` imports. Every audited theorem depends only on subsets of `{propext, Classical.choice, Quot.sound}`.

Modules:
- `Shell/Logic.lean`, `Shell/Lower.lean`, `Shell/Convex.lean`, `Shell/Intervals.lean`, `Shell/Certificate.lean`, `Shell/Statement.lean`, `Shell.lean` (26 `#print axioms` checks)
- `MaxRay.lean` (3), `BallCdf.lean` (9), `WeylSelberg.lean` (7), `SharedRot.lean` (10)
- `UncertaintyIH.lean` (2), `UncertaintyIH_HW.lean` (4)
- `SignedL4Core.lean` (9), `SignedL4CertA.lean` (8), `SignedL4CertB.lean` (8), `SignedL4CertC.lean` (7)
- `AdaptiveLower.lean` (8)

All `set_option` directives present in the Lean sources:
1. `lean/Shell/Certificate.lean`: `set_option maxHeartbeats 900000`, `set_option maxRecDepth 4096`
2. `lean/Shell/Lower.lean`: scoped `set_option maxRecDepth 3000 in`, `set_option maxHeartbeats 900000 in`
3. `lean/SharedRot.lean`: `set_option exponentiation.threshold 50000` (for large integer powers in kernel-decided Chernoff inequalities)
4. `lean/UncertaintyIH_HW.lean`: two scoped `set_option maxRecDepth 4096 in`

## Verification Boundaries and Open Problems

| Component | Verification Status |
| --- | --- |
| `G=1` rational hardware minimax `23/887`, unique witness `(107/16, 9/32 x 15)` | Lean 4.36.0 (`Init`-only) + dual stdlib Python + `leanchecker -v` |
| Maximal-ray counts, `8x8` Weyl-Selberg determinants, `|GL(3,2)| = 168`, Dalzell pi bracket, `C_15`/`C_14` polynomials, 4-strategy Chernoff tilt inequalities | Lean 4.36.0 (`Init`-only) + dual stdlib Python (DP vs unordered orbits, Gaussian vs Bareiss) |
| Adaptive `{I, H_16}` (`<= 169/10000` free, `<= 23/1250` `G=1`), signed `{I, D_2 H_16 D_1}` (`<= 37/2500` free), witness `w_*` | Lean 4.36.0 (`Init`-only) + dual stdlib Python |
| Free single-scale `V = B/(1+B)` enclosure and outside-cone `241/10000`, additive `13/1813`, signed 2-flat `9/1691` | Dual independent exact stdlib Python |
| C99 `encode.c` (`1,878` rows) and `packed.c` (`3,316` pairs) | GCC C99 `-Wall -Wextra -Werror -pedantic -O2 -fsanitize=undefined,bounds-strict` + Python differential oracle (no ASan or benchmark on `encode.c`) |
| Rational-to-real continuity of `finiteUpper`, continuous Haar/Voronoi/Weyl integral setup on `SO(16)`, calculus derivation of `d_i` | Pen-and-paper analytic bridges (not formalized in Lean) |
| Exact global minimax constants for adaptive `{I, H_16}` and `{I, D_2 H_16 D_1}`, and any new MXFP4 (`E8M0`, block size 32) minimax bounds | OPEN |

The verified Lean bounds for `O(16)` rotation barriers establish the exact finite combinatorial, determinant, polynomial, and Chernoff inequalities. Connecting those inequalities to continuous Lebesgue/Haar measure on `O(16)` and extending `finiteUpper` from rationals to reals remain pen-and-paper proofs.
