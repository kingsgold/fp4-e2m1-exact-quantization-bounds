"""Primary exact verifier for all 4 Track 2 adaptive JSON certificates (stdlib only)."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CODES_INT = (0, 1, 2, 3, 4, 6, 8, 12)


def need(cond, msg):
    if not cond:
        raise ValueError(msg)


def e4m3(b):
    need(type(b) is int and 0 <= b < 127, "byte")
    e, m = b >> 3, b & 7
    return F(m, 512) if e == 0 else F((8 + m) * (1 << (e - 1)), 512)


def verify_free_ih(doc):
    L = F(*doc["target"])
    M = F(*doc["peak"])
    need(M == F(6) and F(0) < L <= F(170, 10000), "target/peak")
    scales = [F(*s) for s in doc["scales"]]
    weights = doc["weights"]
    need(len(scales) == len(weights) > 0 and all(s > 0 for s in scales), "scales")
    need(all(type(w) is int and w > 0 for w in weights), "weights")
    W = sum(weights)
    alpha = F(*doc["alpha"])
    need(alpha > 0, "alpha")
    c_tail = F(*doc["c_tail"])
    # Check interval cover [0, 6]
    cur = F(0)
    for pc in doc["pieces"]:
        lo, hi = F(*pc["lo"]), F(*pc["hi"])
        js = pc["codes"]
        need(lo == cur and lo < hi and len(js) == len(scales), "piece cover")
        need(all(type(j) is int and 0 <= j < 8 for j in js), "codes")
        for x in (lo, hi):
            val = sum(w * (x - s * CODES_INT[j] / 2) ** 2 for w, s, j in zip(weights, scales, js)) / W - L * x * x + alpha * x
            need(val <= c_tail, "tail cap")
        cur = hi
    need(cur == M, "cover end")
    peak_val = sum(w * min((M - s * c / 2) ** 2 for c in CODES_INT) for w, s in zip(weights, scales)) / W - L * M * M - 3 * M * alpha
    need(peak_val + 15 * c_tail <= 0, "total budget")
    return float(L)


def verify_hw_ih(doc):
    L = F(*doc["target"])
    need(F(0) < L <= F(185, 10000), "hw target")
    cur_m = F(4)
    for binfo in doc["bins"]:
        mlo, mhi = F(*binfo["lo"]), F(*binfo["hi"])
        need(mlo == cur_m and mlo < mhi, "bin cover")
        bs = binfo["bytes"]
        scales = [e4m3(b) for b in bs]
        weights = binfo["weights"]
        need(len(bs) == len(weights) > 0 and all(type(w) is int and w > 0 for w in weights), "hw weights")
        W = sum(weights)
        alpha = F(*binfo["alpha"])
        need(alpha >= 0, "hw alpha")
        cp, ct = F(*binfo["c_peak"]), F(*binfo["c_tail"])
        for tag, a, b, sgn, cap in (("peak_pieces", mlo, mhi, -3, cp), ("tail_pieces", F(0), mhi, 1, ct)):
            cur = a
            for pc in binfo[tag]:
                lo, hi = F(*pc["lo"]), F(*pc["hi"])
                js = pc["codes"]
                need(lo == cur and lo < hi and len(js) == len(scales), f"hw {tag} cover")
                need(all(type(j) is int and 0 <= j < 8 for j in js), "hw codes")
                for x in (lo, hi):
                    val = sum(w * (x - s * CODES_INT[j] / 2) ** 2 for w, s, j in zip(weights, scales, js)) / W - L * x * x + sgn * alpha * x
                    need(val <= cap, f"hw {tag} cap")
                cur = hi
            need(cur == b, f"hw {tag} end")
        need(cp + 15 * ct <= 0, "hw budget")
        cur_m = mhi
    need(cur_m == F(8), "hw cover end")
    return float(L)


def verify_signed_l4(doc):
    L = F(*doc["target"])
    need(F(0) < L <= F(148, 10000), "signed target")
    cur_r = F(8, 3)
    for binfo in doc["bins"]:
        rlo, rhi = F(*binfo["r_lo"]), F(*binfo["r_hi"])
        need(rlo == cur_r and rlo < rhi, "R cover")
        scales = [F(*s) for s in binfo["scales"]]
        weights = binfo["weights"]
        need(len(scales) == len(weights) > 0 and all(s > 0 for s in scales), "signed scales")
        need(all(type(w) is int and w > 0 for w in weights), "signed weights")
        W = sum(weights)
        lam = F(*binfo["lam"])
        mu = F(*binfo["mu"])
        need(mu >= 0, "signed mu")
        ct = F(*binfo["c_tail"])
        # Peak worst-case
        r_lam = rlo if lam >= 0 else rhi
        pk = (
            sum(w * min((F(6) - s * c / 2) ** 2 for c in CODES_INT) for w, s in zip(weights, scales)) / W
            - 36 * L
            - 36 * lam * (r_lam - 1)
            + 1296 * mu * (rhi * rhi / 6 - 1)
        )
        need(pk + 15 * ct <= 0, "signed budget")
        # Tail degree-4 Bernstein positivity
        A = L - lam - 1
        cur = F(0)
        for pc in binfo["pieces"]:
            lo, hi = F(*pc["lo"]), F(*pc["hi"])
            js = pc["codes"]
            need(lo == cur and lo < hi and len(js) == len(scales), "signed piece cover")
            need(all(type(j) is int and 0 <= j < 8 for j in js), "signed codes")
            B = sum(w * s * CODES_INT[j] for w, s, j in zip(weights, scales, js)) / W
            D0 = ct - sum(w * (s * CODES_INT[j] / 2) ** 2 for w, s, j in zip(weights, scales, js)) / W
            h = hi - lo
            c0 = mu * lo**4 + A * lo**2 + B * lo + D0
            c1 = (4 * mu * lo**3 + 2 * A * lo + B) * h
            c2 = (6 * mu * lo**2 + A) * h**2
            c3 = 4 * mu * lo * h**3
            c4 = mu * h**4
            bs = [
                c0,
                c0 + c1 / 4,
                c0 + c1 / 2 + c2 / 6,
                c0 + 3 * c1 / 4 + c2 / 2 + c3 / 4,
                c0 + c1 + c2 + c3 + c4,
            ]
            need(all(b >= 0 for b in bs), "bernstein")
            cur = hi
        need(cur == F(6), "signed cover end")
        cur_r = rhi
    need(cur_r == F(16), "R cover end")
    return float(L)


def verify_adaptive_lower(doc):
    w = doc["w_int"]
    u = doc["u_int"]
    v = doc["v_int"]
    need(len(w) == 16 and all(type(z) is int for z in w) and any(w), "w_int")
    need(u == [4 * z for z in w], "u_int")
    need(v == [sum((-1) ** ((i & j).bit_count()) * w[j] for j in range(16)) for i in range(16)], "v_int")
    en = sum(a * a for a in u)
    need(en == sum(b * b for b in v) == doc["energy"], "energy")
    lb = F(*doc["claimed_lower_bound"])
    need(lb >= F(98, 10000), "lb strength")
    for vec, tag in ((u, "intervals_u"), (v, "intervals_v")):
        xs = sorted((abs(a) for a in vec), reverse=True)
        cur = F(0)
        for iv in doc[tag]:
            lo, hi = F(*iv["lo"]), F(*iv["hi"])
            ks = iv["codes"]
            need(lo == cur and lo < hi and len(ks) == 16 and all(c in CODES_INT for c in ks), f"iv {tag}")
            den = sum(k * k for k in ks)
            dot = sum(x * k for x, k in zip(xs, ks))
            if den > 0:
                p_opt = F(dot, den)
                p = max(lo / 2, min(hi / 2, p_opt))
                emin = en - 2 * p * dot + p * p * den
            else:
                emin = F(en)
            need(emin >= lb * en, f"lb {tag}")
            cur = hi
        need(cur >= F(4 * xs[0]), f"iv end {tag}")
    return float(lb)


if __name__ == "__main__":
    ddir = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent / "data"
    print(json.dumps({
        "free_ih": verify_free_ih(json.loads((ddir / "uncertainty_ih_free.json").read_text())),
        "hw_ih": verify_hw_ih(json.loads((ddir / "uncertainty_ih_hw.json").read_text())),
        "signed_l4": verify_signed_l4(json.loads((ddir / "signed_l4_free.json").read_text())),
        "adaptive_lower": verify_adaptive_lower(json.loads((ddir / "adaptive_lower.json").read_text())),
    }))
