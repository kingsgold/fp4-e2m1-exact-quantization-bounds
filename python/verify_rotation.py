"""Primary verifier for data/rotation_cert.json (pure Python stdlib)."""
from fractions import Fraction as F
import json
from math import factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import rotation_math as sr


def need(cond, msg):
    if not cond:
        raise ValueError(msg)


def verify(doc):
    need(doc["rows"] == 8192 and doc["angle_bins"] == 64 and doc["prob_scale"] == 10**6, "params")
    pi_lo = F(*doc["pi_lo"])
    pi_hi = F(*doc["pi_hi"])
    need(pi_lo == sr.PI_LO and pi_hi == sr.PI_HI, "pi bounds")
    weyl_rat, weyl_lo = sr.weyl_selberg_ratio_lo()
    need(doc["weyl_selberg_rat"] == [weyl_rat.numerator, weyl_rat.denominator], "weyl ratio")
    need(weyl_lo >= (1 << doc["weyl_selberg_min_pow2"]), "weyl pow2")
    need(doc["gl32_order"] == 168 == sr.gl32_order(), "gl32")

    H16, max16_cnt = sr.hist_max_16_compact()
    H8, max8_cnt = sr.hist_max(8)
    need(doc["max_ray_count_8"] == max8_cnt and doc["max_ray_count_16"] == max16_cnt, "max ray counts")

    expected_gs = [
        2**16 * factorial(16),
        2**16 * factorial(8) ** 2 * 2,
        2**16 * 16 * 168,
        2**16 * 16 * 168,
    ]
    expected_t = [124, 95, 51, 31]
    expected_br = [1, 1, 1 + 2**11, 1 + 2**11 + 2**22]
    a_small = [sr.sin_up(F(j, 4 * sr.N) * sr.PI_HI) for j in range(1, sr.N + 1)]
    a_large = [F(1) if j == 1 else sr.cos_up(F(j - 1, 4 * sr.N) * sr.PI_LO) for j in range(1, sr.N + 1)]

    need(len(doc["strategies"]) == 4, "strategy count")
    misses = []
    for idx, s in enumerate(doc["strategies"]):
        need(s["threshold_num"] == expected_t[idx] and s["threshold_den"] == 2048, f"thresh {idx}")
        need(s["branches"] == expected_br[idx], f"branches {idx}")
        need(s["g_sym"] == expected_gs[idx], f"g_sym {idx}")
        d_inv = s["delta_inv"]
        need(type(d_inv) is int and d_inv >= 1024, f"delta_inv {idx}")
        r_frac = F(s["threshold_num"], 2048) + F(1, d_inv)
        if idx == 0:
            tot = sr.sum_caps_line(H16, r_frac)
            p_frac = F(tot, 8 * sr.Q) * r_frac**15
        else:
            acc = sum(
                sr.sum_caps_half(H8, r_frac, a_small[j]) * sr.sum_caps_half(H8, r_frac, a_large[j])
                for j in range(sr.N)
            )
            p_frac = F(acc * s["branches"], 4 * sr.N * sr.Q * sr.Q) * r_frac**14
        p_ppm = sr.ceil_div(p_frac.numerator * sr.Q, p_frac.denominator)
        need(p_ppm <= s["probability_per_million"], f"prob {idx}")
        bits = sr.bits_for_strategy(d_inv, s["g_sym"], weyl_lo)
        need(bits <= s["bits_bound"], f"bits {idx}")
        a, b = s["tilt"]
        need(type(a) is int and type(b) is int and 0 < b < a, f"tilt {idx}")
        h = s["first_excluded_hits"]
        need(type(h) is int and 1 <= h <= 8192, f"hits {idx}")
        lhs = ((b * sr.Q + (a - b) * s["probability_per_million"]) ** 8192) << (s["bits_bound"] + 2)
        rhs = (a**h) * (b ** (8192 - h)) * (sr.Q**8192)
        need(lhs < rhs, f"chernoff {idx}")
        need(s["guaranteed_misses"] == 8193 - h, f"misses {idx}")
        misses.append(s["guaranteed_misses"])

    need(doc["simultaneous_guaranteed_misses"] == min(misses), "simultaneous")
    return {"simultaneous_guaranteed_misses": min(misses), "per_strategy_misses": misses}


if __name__ == "__main__":
    p = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE.parent / "data" / "rotation_cert.json"
    print(json.dumps(verify(json.loads(p.read_text()))))
