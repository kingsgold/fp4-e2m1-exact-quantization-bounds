"""Cold single-entry verification suite for 16-element FP4 (E2M1) bounds.

Uses Python 3 standard library only, compiles C99 and Lean 4.36.0 inside temporary
directories, runs generic hygiene checks, replays all certificates through dual
engines, executes leanchecker -v, checks axioms, and runs 35 destructive negative
controls.
"""
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
PYDIR = ROOT / "python"
CDIR = ROOT / "c"
LEANDIR = ROOT / "lean"

sys.path.insert(0, str(PYDIR))
import independent_replay as ind
import stream_ref

MAX_FILE_BYTES = 2 * 1024 * 1024
DISALLOWED_SUFFIXES = {".bin", ".olean", ".o", ".pyc", ".so", ".a", ".exe", ".pdf"}
DISALLOWED_DIRS = {"__pycache__", ".lake", ".git"}
ASCII_SUFFIXES = {".py", ".c", ".h", ".json", ".toml", ".sh", ".md", ".tex"}
ASCII_NAMES = {"LICENSE", "lean-toolchain"}

EMAIL_RE = re.compile(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b")
ABS_PATH_RE = re.compile(r"(?:" + "file" + ":///|/" + "home" + "/|/" + "Users" + "/)")
PRIVATE_IP_RE = re.compile(
    r"\b(?:10\.\d{1,3}\.\d{1,3}\.\d{1,3}"
    r"|192\.168\.\d{1,3}\.\d{1,3}"
    r"|172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3}"
    r"|100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.\d{1,3}\.\d{1,3}"
    r"|127\.\d{1,3}\.\d{1,3}\.\d{1,3})\b"
)

LEAN_ORDER = [
    ("Shell/Logic", ["Init"]),
    ("Shell/Lower", ["Shell.Logic"]),
    ("Shell/Convex", ["Shell.Logic"]),
    ("Shell/Intervals", ["Shell.Convex"]),
    ("Shell/Certificate", ["Shell.Intervals"]),
    ("Shell/Statement", ["Shell.Certificate", "Shell.Lower"]),
    ("Shell", ["Shell.Statement"]),
    ("MaxRay", ["Init"]),
    ("BallCdf", ["Init"]),
    ("WeylSelberg", ["Init"]),
    ("SharedRot", ["Init"]),
    ("UncertaintyIH", ["Init"]),
    ("UncertaintyIH_HW", ["Init"]),
    ("SignedL4Core", ["Init"]),
    ("SignedL4CertA", ["SignedL4Core"]),
    ("SignedL4CertB", ["SignedL4Core"]),
    ("SignedL4CertC", ["SignedL4Core"]),
    ("AdaptiveLower", ["Init"]),
]

LEAN_CHECKER_ROOTS = [
    ["Shell"],
    ["MaxRay", "BallCdf", "WeylSelberg"],
    ["SharedRot"],
    ["UncertaintyIH", "UncertaintyIH_HW"],
    ["SignedL4Core", "SignedL4CertA", "SignedL4CertB", "SignedL4CertC"],
    ["AdaptiveLower"],
]

FORBIDDEN_LEAN_RE = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|run_tac|elab|Mathlib)\b"
)


def need(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def run_py(script, args=(), expect_fail=False, timeout=180):
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    cp = subprocess.run(
        [sys.executable, "-IB", str(PYDIR / script), *map(str, args)],
        cwd=ROOT,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=timeout,
    )
    if expect_fail:
        need(cp.returncode != 0, f"expected failure for {script} {args}, got rc=0: {cp.stdout[:300]}")
        return cp.stdout
    need(cp.returncode == 0, f"failed {script} {args} rc={cp.returncode}: {cp.stdout[:600]}")
    return cp.stdout.strip()


def strict_json(path):
    def pairs(seq):
        d = dict(seq)
        need(len(d) == len(seq), f"duplicate key in {path.name}")
        return d

    return json.loads(path.read_bytes(), object_pairs_hook=pairs)


def check_hygiene():
    files = 0
    for p in sorted(ROOT.rglob("*")):
        if any(part in DISALLOWED_DIRS for part in p.relative_to(ROOT).parts):
            raise RuntimeError(f"disallowed directory entry: {p.relative_to(ROOT)}")
        if not p.is_file():
            continue
        files += 1
        rel = p.relative_to(ROOT)
        lname = p.name.lower()
        need(p.suffix.lower() not in DISALLOWED_SUFFIXES, f"disallowed suffix: {rel}")
        need(lname != "status.md" and not lname.startswith("readme_for_"), f"handover file: {rel}")
        raw = p.read_bytes()
        need(len(raw) <= MAX_FILE_BYTES, f"file exceeds 2 MiB: {rel} ({len(raw)})")
        txt = raw.decode("utf-8")
        if p.suffix.lower() in ASCII_SUFFIXES or p.name in ASCII_NAMES:
            for idx, ch in enumerate(txt):
                need(ord(ch) < 128, f"non-ASCII char in {rel} at offset {idx}: {ch!r}")
        need(EMAIL_RE.search(txt) is None, f"email pattern in {rel}")
        need(ABS_PATH_RE.search(txt) is None, f"absolute local path pattern in {rel}")
        need(PRIVATE_IP_RE.search(txt) is None, f"private IP pattern in {rel}")
    return {"files_checked": files, "max_bytes": max(p.stat().st_size for p in ROOT.rglob("*") if p.is_file())}


def check_track0():
    neg = []
    geom = json.loads(run_py("free_geometry.py"))
    need(geom["floor_cone_1e16"] == 241738514393461, "free cone enclosure mismatch")
    fp = json.loads(run_py("free_proof.py", [DATA / "free_outside.json"]))
    fi = json.loads(run_py("shell_integer.py", [DATA / "free_outside.json"]))
    need(fp["stats"]["leaves"] == 1 and fi["leaves"] == 1, "free outside leaves")
    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        base = strict_json(DATA / "free_outside.json")
        # Control 1: tighten outside-cone bound to 23/1000
        bad1 = deepcopy(base)
        bad1["rate"] = "23/1000"
        p1 = tp / "free_bad_rate.json"
        p1.write_text(json.dumps(bad1))
        run_py("free_proof.py", [p1], expect_fail=True)
        neg.append("free_outside: tighten rate to 23/1000")
        # Control 2: zero weight in leaf
        bad2 = deepcopy(base)
        bad2["tree"]["16777216"] = 0
        p2 = tp / "free_bad_wt.json"
        p2.write_text(json.dumps(bad2))
        run_py("free_proof.py", [p2], expect_fail=True)
        neg.append("free_outside: zero leaf weight")
    return {"geometry": geom, "outside_leaves": fp["stats"]["leaves"]}, neg


def check_packed_c():
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        exe = tmp / "packed"
        subprocess.run(
            [
                "gcc", "-std=c99", "-Wall", "-Wextra", "-Werror", "-pedantic", "-O2",
                "-fsanitize=undefined,bounds-strict", "-fno-sanitize-recover=all",
                str(CDIR / "packed.c"), "-o", str(exe),
            ],
            check=True,
            timeout=30,
        )
        pairs = list(stream_ref.vectors())
        blob = b"".join(pairs)
        cp = subprocess.run([str(exe)], input=blob, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
        need(cp.returncode == 0 and not cp.stderr, f"packed.c failed rc={cp.returncode} err={cp.stderr[:200]}")
        got = cp.stdout.decode().splitlines()
        ref = [stream_ref.reference(p) for p in pairs]
        need(got == ref, "packed.c output mismatch vs stream_ref")
        summary = stream_ref.summarize(got)
        # Negative control: truncated 29-byte frame must exit 2
        bad = subprocess.run([str(exe)], input=blob[:29], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=10)
        need(bad.returncode == 2, f"packed.c truncated expected rc=2, got {bad.returncode}")
    return summary, "packed_c: truncated 29-byte frame rejected rc=2"


def check_track1():
    neg = []
    # Self-tests
    sv_st = json.loads(run_py("shell_verifier.py", ["--self-test"]))
    need(len(sv_st["rejected"]) == 5 and sv_st["recovered"] is True, "shell_verifier self-test")
    neg.extend([f"shell_verifier: {tag}" for tag in sv_st["rejected"]])

    ap_st = run_py("additive_polygons.py", ["--self-test"])
    need(ap_st == "ok", "additive_polygons self-test")
    neg.extend([
        "additive_polygons: duplicate affine form",
        "additive_polygons: reversed winding",
        "additive_polygons: invalid E4M3 byte 127",
        "additive_polygons: overclaimed rate 1/100",
    ])

    sa_st = json.loads(run_py("signed_adapt.py", ["--self-test"]))
    need(sa_st["loss"] == "99/20099", "signed_adapt self-test")

    # Dual checks on hardware 23-leaf certificate
    sv = json.loads(run_py("shell_verifier.py", [DATA / "hardware_shell.json"]))
    si = json.loads(run_py("shell_integer.py", [DATA / "hardware_shell.json"]))
    need(sv["rate"] == "23/887" and sv["leaves"] == 23 and sv["points"] == 496 and sv["depth"] == 7, "shell_verifier stats")
    need(si["leaves"] == 23 and si["used"] == 16 and si["first"] == 50 and si["last"] == 65 and si["max_support"] == 4, "shell_integer stats")

    # Witness check
    wd = strict_json(DATA / "hardware_witness.json")
    wc = json.loads(run_py("witness_check.py", [wd["peak"], *wd["tails"]]))
    need(wc["ratio"] == "23/887" and wc["scales"] == [56, 57, 65, 73], "hardware witness mismatch")

    # Away-from-spike strict margin
    aw = json.loads(run_py("shell_away.py", [DATA / "hardware_shell.json"]))
    need(aw["upper"] == "168529271/6499368320" and aw["gap"] == "9/6499368320", "shell_away mismatch")

    # Dual additive subfamily 13/1813
    ap = json.loads(run_py("additive_polygons.py", [DATA / "additive_polygons.json"]))
    ab = json.loads(run_py("additive_boundary.py", [DATA / "additive_polygons.json"]))
    need(ap["cover"]["upper"] == "13/1813" and ap["cover"]["cells"] == 109 and ap["cover"]["corners"] == 606, "additive_polygons stats")
    need(ap["cover"]["twice_area"] == 25165824, "additive twice area")
    need(ab["ratio"] == "13/1813" and ab["triangles"] == 388 and ab["vertices_unique"] == 220 and ab["sign_cases"] == 16, "additive_boundary stats")

    # Dual signed 2-flat 9/1691
    sa_out = run_py("signed_adapt.py", [DATA / "signed_candidate.json"])
    sa = json.loads(sa_out)
    need(sa["loss"] == "9/1691", "signed_adapt loss")
    with tempfile.TemporaryDirectory() as td:
        tp = Path(td)
        sf = tp / "signed_out.json"
        sf.write_text(sa_out)
        so = json.loads(run_py("signed_orbit.py", [sf, "1/10"]))
        need(so["free"] == "9/1691" and so["masks"] == 16 and so["branches"] == 32, "signed_orbit stats")

        # 4 extra Track 1 certificate negative controls
        sh_bad = strict_json(DATA / "hardware_shell.json")
        sh_bad["rate"] = "22/887"
        sh_bp = tp / "shell_bad.json"
        sh_bp.write_text(json.dumps(sh_bad))
        run_py("shell_verifier.py", [sh_bp], expect_fail=True)
        run_py("shell_integer.py", [sh_bp], expect_fail=True)
        neg.append("hardware_shell: tighten rate to 22/887 (dual reject)")

        ad_bad = strict_json(DATA / "additive_polygons.json")
        ad_bad["cells"][0][1][0][0] += 1
        ad_bp = tp / "add_bad.json"
        ad_bp.write_text(json.dumps(ad_bad))
        run_py("additive_polygons.py", [ad_bp], expect_fail=True)
        run_py("additive_boundary.py", [ad_bp], expect_fail=True)
        neg.append("additive_polygons: perturb vertex coordinate (dual reject)")

        so_bad = deepcopy(sa)
        so_bad["loss"] = "10/1691"
        so_bp = tp / "signed_bad.json"
        so_bp.write_text(json.dumps(so_bad))
        run_py("signed_orbit.py", [so_bp, "1/10"], expect_fail=True)
        neg.append("signed_orbit: overclaim loss 10/1691")

        run_py("witness_check.py", ["3", *wd["tails"]], expect_fail=True)
        neg.append("witness_check: reject out-of-shell peak 3")

    # C99 encode.c + policy.h + midpoint tie mutation check
    enc = json.loads(run_py("check_policy.py"))
    need(enc["leaves"] == 23 and enc["max_candidates"] == 4 and enc["recovery"] is True, "encode.c check")
    need(enc["first_bad_tie"] is not None, "encode.c midpoint mutation")
    neg.append(f"encode_c: midpoint tie mutation caught at row {enc['first_bad_tie']}")

    # C99 packed.c streaming decoder + truncated frame negative control
    pk_sum, pk_neg = check_packed_c()
    need(pk_sum["records"] == 3316 and pk_sum["rejected"] == 259, "packed.c record counts")
    neg.append(pk_neg)

    return {
        "shell_leaves": sv["leaves"],
        "shell_points": sv["points"],
        "shell_bytes": [si["first"], si["last"]],
        "witness_ratio": wc["ratio"],
        "witness_ties": wc["scales"],
        "away_upper": aw["upper"],
        "additive_ratio": ap["cover"]["upper"],
        "additive_cells": ap["cover"]["cells"],
        "additive_triangles": ab["triangles"],
        "signed_lower": so["free"],
        "encode_c": enc,
        "packed_c_records": pk_sum["records"],
        "packed_c_rejected": pk_sum["rejected"],
    }, neg


def check_tracks_2_3():
    # Primary verifiers
    rot_p = json.loads(run_py("verify_rotation.py", [DATA / "rotation_cert.json"], timeout=300))
    adp_p = json.loads(run_py("verify_adaptive.py", [DATA], timeout=180))

    # Clean-room independent replay
    reg = ind.regressions()
    rot = strict_json(DATA / "rotation_cert.json")
    free_ih = strict_json(DATA / "uncertainty_ih_free.json")
    hw_ih = strict_json(DATA / "uncertainty_ih_hw.json")
    l4 = strict_json(DATA / "signed_l4_free.json")
    lb = strict_json(DATA / "adaptive_lower.json")

    rot_i, precomp = ind.verify_rotation(rot)
    need(rot_i["simultaneous_guaranteed_misses"] == rot_p["simultaneous_guaranteed_misses"] == 5045, "rot mismatch")
    need(rot_i["per_strategy_misses"] == rot_p["per_strategy_misses"] == [5174, 6103, 6298, 5045], "rot per-strategy")

    ih_i = ind.verify_free_ih(free_ih)
    hw_i = ind.verify_hw_ih(hw_ih)
    l4_i = ind.verify_signed_l4(l4)
    lb_i = ind.verify_adaptive_lower(lb)
    need(ih_i == adp_p["free_ih"] == 0.0169, "free_ih mismatch")
    need(hw_i == adp_p["hw_ih"] == 0.0184, "hw_ih mismatch")
    need(l4_i == adp_p["signed_l4"] == 0.0148, "signed_l4 mismatch")
    need(float(ind.F(*lb["claimed_lower_bound"])) == adp_p["adaptive_lower"] == 0.0114, "adaptive_lower mismatch")

    # 16 Python negative controls
    negs = []

    def bad(tag, expected, fn, arg):
        try:
            fn(arg)
        except ind.Reject as e:
            need(str(e) == expected, f"{tag}: got '{e}' expected '{expected}'")
            negs.append(tag)
        else:
            raise RuntimeError(f"FALSE ACCEPTANCE: {tag}")

    t = deepcopy(rot); t["strategies"][3]["probability_per_million"] -= 1
    bad("rot: understate tube prob by 1 ppm", "tube counts", lambda d: ind.verify_rotation(d, precomp), t)
    t = deepcopy(rot); t["strategies"][3]["bits_bound"] -= 1
    bad("rot: drop 1 bit from Weyl-Selberg budget", "parameter volume", lambda d: ind.verify_rotation(d, precomp), t)
    t = deepcopy(rot); t["strategies"][3]["first_excluded_hits"] -= 1; t["strategies"][3]["guaranteed_misses"] += 1
    bad("rot: claim 1 extra guaranteed miss", "strict expectation", lambda d: ind.verify_rotation(d, precomp), t)
    t = deepcopy(rot); t["strategies"][3]["threshold_num"] = 30
    bad("rot: alter threshold 31->30", "quantifiers", lambda d: ind.verify_rotation(d, precomp), t)
    t = deepcopy(rot); t["max_ray_count_8"] += 1
    bad("rot: inject non-maximal ray into count", "max ray count", lambda d: ind.verify_rotation(d, precomp), t)

    t = deepcopy(free_ih); t["target"] = [168, 10000]
    bad("ih_free: lower target to 168/10000", "ih tail cap", ind.verify_free_ih, t)
    t = deepcopy(free_ih); t["alpha"] = [-t["alpha"][0], t["alpha"][1]]
    bad("ih_free: flip sign of alpha", "ih alpha", ind.verify_free_ih, t)
    t = deepcopy(free_ih); t["pieces"].pop(10)
    bad("ih_free: drop subinterval leaving gap", "ih cover", ind.verify_free_ih, t)

    t = deepcopy(hw_ih); t["bins"][0]["bytes"][0] = 127
    bad("ih_hw: inject invalid E4M3 byte 127", "hardware byte", ind.verify_hw_ih, t)
    t = deepcopy(hw_ih); t["bins"].pop(5)
    bad("ih_hw: drop peak partition bin", "hw bin cover", ind.verify_hw_ih, t)

    t = deepcopy(l4); t["target"] = [147, 10000]
    bad("signed_l4: lower target to 147/10000", "l4 budget", ind.verify_signed_l4, t)
    t = deepcopy(l4); t["bins"][0]["c_tail"] = [t["bins"][0]["c_tail"][0] - 10**8, t["bins"][0]["c_tail"][1]]
    bad("signed_l4: force Bernstein coeff negative", "l4 bernstein", ind.verify_signed_l4, t)
    t = deepcopy(l4); t["bins"].pop(3)
    bad("signed_l4: leave gap in R coverage", "l4 R cover", ind.verify_signed_l4, t)

    t = deepcopy(lb); t["u_int"][0] += 1
    bad("adaptive_lb: shift coordinate of u by 1", "lb u", ind.verify_adaptive_lower, t)
    t = deepcopy(lb); t["claimed_lower_bound"] = [58, 5000]
    bad("adaptive_lb: overclaim lower bound", "lb bound", ind.verify_adaptive_lower, t)
    t = deepcopy(lb); t["w_int"][0] += 1
    bad("adaptive_lb: mutate w_int", "lb u", ind.verify_adaptive_lower, t)

    # Positive recovery after all negative controls
    rot_rec, _ = ind.verify_rotation(rot, precomp)
    need(rot_rec == rot_i, "rot recovery")
    need(ind.verify_free_ih(free_ih) == ih_i, "ih recovery")
    need(ind.verify_hw_ih(hw_ih) == hw_i, "hw recovery")
    need(ind.verify_signed_l4(l4) == l4_i, "l4 recovery")
    need(ind.verify_adaptive_lower(lb) == lb_i, "lb recovery")

    return {
        "regressions": reg,
        "rotation": rot_i,
        "free_ih_upper": ih_i,
        "hw_ih_upper": hw_i,
        "signed_l4_upper": l4_i,
        "lower_witness": lb_i,
    }, negs


def check_lean():
    # Static scan across all 18 modules
    theorems_total = 0
    for mod, exp_imps in LEAN_ORDER:
        src = (LEANDIR / f"{mod}.lean").read_text()
        code_only = re.sub(r"/-.*?-/", " ", src, flags=re.S)
        code_only = re.sub(r"--[^\n]*", " ", code_only)
        need(FORBIDDEN_LEAN_RE.search(code_only) is None, f"forbidden token in {mod}.lean")
        imps = re.findall(r"^import\s+(.*)$", src, re.M)
        need(imps == exp_imps, f"imports mismatch in {mod}.lean: {imps} != {exp_imps}")
        theorems_total += len(re.findall(r"^\s*(?:private\s+)?theorem\s+[A-Za-z0-9_.']+", src, re.M))

    with tempfile.TemporaryDirectory() as td:
        dest = Path(td)
        shutil.copytree(LEANDIR, dest / "work")
        wdir = dest / "work"
        env = dict(os.environ, LEAN_PATH=str(wdir), LEAN_SRC_PATH=str(wdir))
        env.pop("LEAN_NUM_THREADS", None)
        env["MIMALLOC_ARENA_RESERVE"] = "16384"

        def run_cmd(args, negative=False):
            cp = subprocess.run(
                args,
                cwd=wdir,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                timeout=600,
            )
            if negative:
                need(cp.returncode != 0 and "error:" in cp.stdout, f"Lean neg control did not fail: {cp.stdout[:300]}")
                return cp.stdout
            need(cp.returncode == 0 and "warning:" not in cp.stdout and "error:" not in cp.stdout,
                 f"{args} failed rc={cp.returncode}: {cp.stdout[:600]}")
            return cp.stdout.strip()

        ver = run_cmd(["lean", "--version"])
        need("version 4.36.0" in ver, f"unexpected Lean version: {ver}")

        axioms = {}
        for mod, _ in LEAN_ORDER:
            out = run_cmd(["lean", "-j1", "-s4096", "-M", "2000", "-o", f"{mod}.olean", f"{mod}.lean"])
            for line in out.splitlines():
                m = re.fullmatch(
                    r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", line
                )
                need(m is not None, f"unexpected axiom output in {mod}: {line}")
                deps = m[2].split(", ") if m[2] else []
                need(set(deps) <= {"propext", "Quot.sound", "Classical.choice"}, f"bad axiom in {mod}: {deps}")
                axioms[m[1]] = deps

        need(len(axioms) == 101, f"expected 101 #print axioms checks, got {len(axioms)}")

        replayed = []
        for grp in LEAN_CHECKER_ROOTS:
            out = run_cmd(["leanchecker", "-v", *grp])
            replayed.extend(out.splitlines())
        expected_mods = sorted("replaying " + mod.replace("/", ".") for mod, _ in LEAN_ORDER)
        need(sorted(set(replayed)) == expected_mods, f"leanchecker mismatch: {sorted(set(replayed))} vs {expected_mods}")

        # Kernel negative control 1: FalseSpike.lean
        (wdir / "FalseSpike.lean").write_text(
            "import Shell.Lower\nopen Price\n"
            "example : err 56 6848 12 + 15*err 56 288 1 <= 1248255 := by decide\n"
        )
        run_cmd(["lean", "-j1", "-s4096", "-M", "2000", "FalseSpike.lean"], negative=True)

        # Kernel negative control 2: BadIH.lean
        bad_src = (wdir / "UncertaintyIH.lean").read_text()
        bad_src2, n_sub = re.subn(
            r"def cPeak : Int := (-\d+)",
            lambda m: f"def cPeak : Int := {int(m[1]) + 10**13}",
            bad_src,
        )
        need(n_sub == 1, "BadIH mutation pattern failed")
        (wdir / "BadIH.lean").write_text(bad_src2)
        run_cmd(["lean", "-j1", "-s4096", "-M", "2000", "BadIH.lean"], negative=True)

    return {
        "toolchain": "v4.36.0",
        "pure_init": True,
        "modules": len(LEAN_ORDER),
        "theorems": theorems_total,
        "axiom_checks": len(axioms),
        "leanchecker_replayed": len(expected_mods),
    }, [
        "lean_kernel: FalseSpike.lean strictly tighter spike bound rejected",
        "lean_kernel: BadIH.lean weakened cPeak budget rejected",
    ]


def main():
    hyg = check_hygiene()
    t0, n0 = check_track0()
    t1, n1 = check_track1()
    t23, n23 = check_tracks_2_3()
    t4, n4 = check_lean()
    all_neg = n0 + n1 + n23 + n4
    summary = {
        "all_passed": True,
        "hygiene": hyg,
        "track0_free_single_scale": t0,
        "track1_hardware_and_subfamilies": t1,
        "tracks2_3_rotation_and_adaptive": t23,
        "lean": t4,
        "negative_controls_passed": len(all_neg),
        "negative_controls": all_neg,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
