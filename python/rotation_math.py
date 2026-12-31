"""Synthesize exact integer shared-rotation obstruction certificate.

All certificate quantities use exact Python int/Fraction arithmetic (zero floats).
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt, lcm
import json
from pathlib import Path

Q = 10**6
N = 64
ROWS = 8192
PI_LO = F(3141592, 1000000)
PI_HI = F(355, 113)
NORM14 = F(429, 4096) * PI_LO  # strict lower bound on int_0^1 (1-y^2)^{13/2} dy

# Exact polynomial upper bound for (1 - u)^{13/2} = (1 - u)^6 * sqrt(1 - u)
# T_5(u) = 1 - u/2 - u^2/8 - u^3/16 - 5u^4/128 - 7u^5/256 >= sqrt(1 - u) on [0, 1].
def _poly_mul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r

def _poly_pow(p, e):
    r = [F(1)]
    for _ in range(e):
        r = _poly_mul(r, p)
    return r

def _build_t5():
    cs = [F(1)]
    c = F(1)
    for k in range(1, 6):
        c = F(-1, 2) if k == 1 else c * F(2 * k - 3, 2 * k)
        cs.append(c)
    return cs

T5 = _build_t5()
P11 = _poly_mul(_poly_pow([F(1), F(-1)], 6), T5)  # degree 11 in u = y^2
# Verify T5(u)^2 - (1-u) has zero terms for deg<=5 and strictly positive terms for deg 6..10
_t5sq = _poly_mul(T5, T5)
assert _t5sq[0] == 1 and _t5sq[1] == -1
assert all(_t5sq[k] == 0 for k in range(2, 6))
assert all(_t5sq[k] > 0 for k in range(6, 11))
assert sum(T5) > 0

# Integer-scaled numerator coefficients for int_0^a P11(y^2) dy
_P11_INT = [c / (2 * i + 1) for i, c in enumerate(P11)]
_DEN14 = lcm(*(c.denominator for c in _P11_INT), NORM14.denominator)
_NUM14_COEF = [int(c * _DEN14) for c in _P11_INT]
_DEN14_FULL = int(NORM14 * _DEN14)

# Exact polynomial for C_15(a)
_ODD15 = lcm(*range(1, 16, 2))
_COEF15 = [(-1) ** i * comb(7, i) * (_ODD15 // (2 * i + 1)) for i in range(8)]
_SUM15 = sum(_COEF15)


def ceil_div(a, b):
    return (a + b - 1) // b


@lru_cache(None)
def sqrt_up(a, b):
    """Smallest integer u >= 0 with (u/Q)^2 >= a/b."""
    if a <= 0:
        return 0
    return isqrt((a * Q * Q - 1) // b) + 1


@lru_cache(None)
def cdf15_up(z):
    if z >= Q:
        return Q
    if z <= 0:
        return 0
    h = sum(c * z ** (2 * i + 1) * Q ** (14 - 2 * i) for i, c in enumerate(_COEF15))
    return min(Q, ceil_div(h, _SUM15 * Q**14))


@lru_cache(None)
def cdf14_up(z):
    if z >= Q:
        return Q
    if z <= 0:
        return 0
    # Evaluate sum_i _NUM14_COEF[i] * (z/Q)^{2i+1} / _DEN14_FULL
    deg = len(_NUM14_COEF) - 1  # 11
    h = sum(c * z ** (2 * i + 1) * Q ** (2 * (deg - i)) for i, c in enumerate(_NUM14_COEF))
    return min(Q, ceil_div(h, _DEN14_FULL * Q ** (2 * deg)))


def voronoi_1d_up(cdf_fn, j, u):
    """Upper bound (in units of 1/Q) on 1D Voronoi marginal for code |j| and u = alpha/(r*sqrt(m)) in 1/Q."""
    if j <= 3:
        return cdf_fn(ceil_div(u, 2))
    elif j == 4:
        return ceil_div(cdf_fn(ceil_div(u, 2)) + cdf_fn(u), 2)
    elif j == 6:
        return cdf_fn(u)
    elif j == 8:
        return ceil_div(cdf_fn(u) + cdf_fn(2 * u), 2)
    else:  # j == 12
        return ceil_div(cdf_fn(2 * u) + Q, 2)


def sin_up(frac_u):
    """Exact rational upper bound on sin(u) for 0 <= u <= pi/4 < 1."""
    # g(u) = u - u^3/6 + u^5/120 is strictly increasing on [0, 1] and >= sin(u).
    return frac_u - frac_u**3 / 6 + frac_u**5 / 120


def cos_up(frac_v):
    """Exact rational upper bound on cos(v) for 0 <= v <= pi/4 < 1."""
    # h(v) = 1 - v^2/2 + v^4/24 is strictly decreasing on [0, 1] and >= cos(v).
    return 1 - frac_v**2 / 2 + frac_v**4 / 24


def det_frac(M):
    n = len(M)
    A = [row[:] for row in M]
    det = F(1)
    for i in range(n):
        piv = i
        while piv < n and A[piv][i] == 0:
            piv += 1
        if piv == n:
            return F(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det *= A[i][i]
        inv = F(1) / A[i][i]
        for r in range(i + 1, n):
            if A[r][i] != 0:
                fac = A[r][i] * inv
                for c in range(i, n):
                    A[r][c] -= fac * A[i][c]
    return det


def weyl_selberg_ratio_lo():
    """Exact rational strict lower bound on Vol_Leb(B_op(0, pi)) / Vol_Haar(SO(16))."""
    m = 8
    M_flat = [[F(1, 2 * j + 2 * k + 1) for k in range(m)] for j in range(m)]
    M_haar = [
        [F(comb(j + k, (j + k) // 2), 2 ** (j + k)) if (j + k) % 2 == 0 else F(0) for k in range(m)]
        for j in range(m)
    ]
    d_flat = det_frac(M_flat)
    d_haar = det_frac(M_haar) * F(2 ** (m * (m - 1)))
    rat = d_flat / d_haar
    return rat, PI_LO**112 * rat


def hist_max(d):
    """Exact DP histogram of maximal rays in J_+-^d keyed by (m, c03, c4, c6, c8, c12)."""
    # cat: 0=all in {0,2,4}, 1=has 1/3/6 & max<=6, 2=max=8 & no 1/3/6, 3=max=8 & has 1/3/6, 4=has 12
    H = {(0, 0, 0, 0, 0, 0, 0): 1}
    for _ in range(d):
        T = defaultdict(int)
        for (m, c03, c4, c6, c8, c12, cat), cnt in H.items():
            for j in (0, 1, 2, 3, 4, 6, 8, 12):
                wt = 2 if j else 1
                nm = m + j * j
                if cat == 4 or j == 12:
                    ncat = 4
                elif j == 8:
                    ncat = 3 if cat in (1, 3) else 2
                elif j in (1, 3, 6):
                    ncat = 3 if cat in (2, 3) else 1
                else:
                    ncat = cat
                if j <= 3:
                    key = (nm, c03 + 1, c4, c6, c8, c12, ncat)
                elif j == 4:
                    key = (nm, c03, c4 + 1, c6, c8, c12, ncat)
                elif j == 6:
                    key = (nm, c03, c4, c6 + 1, c8, c12, ncat)
                elif j == 8:
                    key = (nm, c03, c4, c6, c8 + 1, c12, ncat)
                else:
                    key = (nm, c03, c4, c6, c8, c12 + 1, ncat)
                T[key] += cnt * wt
        H = T
    out = defaultdict(int)
    for (m, c03, c4, c6, c8, c12, cat), cnt in H.items():
        if cat in (3, 4):
            out[(m, c03, c4, c6, c8, c12)] += cnt
    exact_cnt = (15**d - 1) - (11**d - 1) - (7**d - 5**d)
    assert sum(out.values()) == exact_cnt, (sum(out.values()), exact_cnt)
    return out, exact_cnt


def hist_max_16_compact():
    """Exact compact DP histogram for d=16 keyed by (m, k03, t03) for maximal rays (Strategy 1)."""
    # For Strategy 1, keeping exact compact (m, k03, t03) on maximal rays is super fast.
    # Strategy 1 uses compact (m, k03, t03) on maximal rays for speed and simplicity.
    H = {(0, 0, 0, 0): 1}
    for _ in range(16):
        T = defaultdict(int)
        for (m, k, t, cat), cnt in H.items():
            for j in (0, 1, 2, 3, 4, 6, 8, 12):
                wt = 2 if j else 1
                if cat == 4 or j == 12:
                    ncat = 4
                elif j == 8:
                    ncat = 3 if cat in (1, 3) else 2
                elif j in (1, 3, 6):
                    ncat = 3 if cat in (2, 3) else 1
                else:
                    ncat = cat
                T[(m + j * j, k + (j <= 3), t + (j * j if j <= 3 else 0), ncat)] += cnt * wt
        H = T
    out = defaultdict(int)
    for (m, k, t, cat), cnt in H.items():
        if cat in (3, 4):
            out[(m, k, t)] += cnt
    exact_cnt = (15**16 - 1) - (11**16 - 1) - (7**16 - 5**16)
    assert sum(out.values()) == exact_cnt
    return out, exact_cnt


def sum_caps_line(H16, r_frac):
    """Exact integer upper bound on sum_{q max in J^16} F_15(q, r, 1) * Q."""
    @lru_cache(None)
    def fac(m, k):
        u = sqrt_up(r_frac.denominator**2, 4 * r_frac.numerator**2 * m)
        return cdf15_up(u) ** k

    tot = 0
    for (m, k, t), cnt in H16.items():
        if t == m:
            f = Q
        else:
            f = min(Q, ceil_div(sqrt_up(m, m - t) * fac(m, k), Q**k))
        tot += f * cnt
    return tot


_Q_POW = [Q**i for i in range(10)]


def sum_caps_half(H8, r_frac, alpha_frac):
    """Exact integer upper bound on sum_{q max in J^8} F_14(q, r, alpha) * Q."""
    ar = alpha_frac / r_frac
    ar_num2 = ar.numerator**2
    ar_den2 = ar.denominator**2

    @lru_cache(None)
    def p_tuple(m):
        u = sqrt_up(ar_num2, ar_den2 * m)
        return (
            voronoi_1d_up(cdf14_up, 0, u),
            voronoi_1d_up(cdf14_up, 4, u),
            voronoi_1d_up(cdf14_up, 6, u),
            voronoi_1d_up(cdf14_up, 8, u),
            voronoi_1d_up(cdf14_up, 12, u),
        )

    tot = 0
    for (m, c03, c4, c6, c8, c12), cnt in H8.items():
        p03, p4, p6, p8, p12 = p_tuple(m)
        best = Q
        w0 = p03**c03
        w4 = w0 * (p4**c4)
        w6 = w4 * (p6**c6)
        w8 = w6 * (p8**c8)
        # Drop 1 coord of max |j|
        if c12 > 0:
            v = (sqrt_up(m, 144) * w8 * (p12 ** (c12 - 1)) + _Q_POW[7] - 1) // _Q_POW[7]
            if v < best:
                best = v
            rem = 144 * c12
            dp = 8 - c12
            v = (sqrt_up(m, rem) * w8 + _Q_POW[dp] - 1) // _Q_POW[dp]
            if v < best:
                best = v
        elif c8 > 0:
            v = (sqrt_up(m, 64) * w6 * (p8 ** (c8 - 1)) + _Q_POW[7] - 1) // _Q_POW[7]
            if v < best:
                best = v
        r8 = 144 * c12 + 64 * c8
        if r8 > 0:
            dp = c03 + c4 + c6
            v = (sqrt_up(m, r8) * w6 + _Q_POW[dp] - 1) // _Q_POW[dp]
            if v < best:
                best = v
        r6 = r8 + 36 * c6
        if r6 > r8:
            dp = c03 + c4
            v = (sqrt_up(m, r6) * w4 + _Q_POW[dp] - 1) // _Q_POW[dp]
            if v < best:
                best = v
        r4 = r6 + 16 * c4
        if r4 > r6:
            v = (sqrt_up(m, r4) * w0 + _Q_POW[c03] - 1) // _Q_POW[c03]
            if v < best:
                best = v
        tot += best * cnt
    return tot


def gl32_order():
    # Count invertible 3x3 matrices over F_2
    cnt = 0
    for r0 in range(1, 8):
        for r1 in range(1, 8):
            if r1 == r0:
                continue
            span = {0, r0, r1, r0 ^ r1}
            for r2 in range(1, 8):
                if r2 not in span:
                    cnt += 1
    assert cnt == 168
    return cnt


def bits_for_strategy(delta_inv, g_sym, weyl_lo):
    """Smallest integer B such that 2^(-B) <= Haar_prob(U_delta(R_0))."""
    delta = F(1, delta_inv)
    jac_lo = (1 - delta**2 / 6) ** 112
    # Vol_Haar(U_delta) / Vol_Haar(O(16)) >= (g_sym / 2) * jac_lo * (delta / PI_HI)^120 * weyl_lo
    # Wait: weyl_lo = PI_LO^112 * (d_flat / d_haar), so exact product is:
    # (g_sym / 2) * jac_lo * delta^120 / PI_HI^120 * weyl_lo
    vol_lo = F(g_sym, 2) * jac_lo * (delta**120) / (PI_HI**120) * weyl_lo
    # Find smallest integer B with vol_lo * 2^B >= 1
    B = 0
    num, den = vol_lo.numerator, vol_lo.denominator
    while (num << B) < den:
        B += 1
    assert (num << B) >= den and (num << (B - 1)) < den
    return B


def optimize_tilt_and_hits(p_ppm, bits):
    """Find small-denominator rational tilt (a, b) maximizing guaranteed misses 8193 - h*."""
    import math as _m
    p = p_ppm / Q
    # Score candidates via float Chernoff bound first (for speed ONLY), then verify top 5 exactly!
    need_log = (bits + 2) * _m.log(2.0)
    scored = []
    seen = set()
    for b in (1, 2, 3, 4, 5, 6, 8, 10, 12):
        for a in range(b + 1, 8 * b + 1):
            r = F(a, b)
            if r not in seen and F(11, 10) <= r <= F(8, 1):
                seen.add(r)
                t = a / b
                mgf = _m.log(1.0 + (t - 1.0) * p)
                h_est = (need_log + ROWS * mgf) / _m.log(t)
                scored.append((h_est, r.numerator, r.denominator))
    scored.sort()
    best = None
    for _, a, b in scored[:8]:
        lhs_base = b * Q + (a - b) * p_ppm
        lhs_full = (lhs_base**ROWS) << (bits + 2)
        q_full = Q**ROWS

        def ok(h):
            return lhs_full < (a**h) * (b ** (ROWS - h)) * q_full

        if not ok(ROWS):
            continue
        if best is not None and not ok(best[1] - 1):
            continue
        # Start binary search near float estimate
        lo, hi = 0, ROWS if best is None else best[1] - 1
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid
        misses = ROWS + 1 - hi
        if best is None or misses > best[0] or (misses == best[0] and (b, a) < (best[3], best[2])):
            best = (misses, hi, a, b)
    return best


def compute():
    print("Computing exact Weyl-Selberg determinant ratio...", flush=True)
    weyl_rat, weyl_lo = weyl_selberg_ratio_lo()
    weyl_bits = 0
    while (weyl_lo.numerator) >= (weyl_lo.denominator << (weyl_bits + 1)):
        weyl_bits += 1
    print(f"  weyl_lo > 2^{weyl_bits}", flush=True)

    gl = gl32_order()
    g_syms = [
        2**16 * factorial(16),
        2**16 * factorial(8) ** 2 * 2,
        2**16 * 16 * gl,
        2**16 * 16 * gl,
    ]
    names = ["single", "split8", "split8_I_HD1", "split8_I_HD1_HD2HD1"]
    thresholds = [124, 95, 51, 31]
    branches_list = [1, 1, 1 + 2**11, 1 + 2**11 + 2**22]

    print("Building exact maximal-ray DP histograms...", flush=True)
    H16, max16_cnt = hist_max_16_compact()
    H8, max8_cnt = hist_max(8)
    print(f"  H16_max states={len(H16)}, count={max16_cnt}", flush=True)
    print(f"  H8_max  states={len(H8)}, count={max8_cnt}", flush=True)

    # Precompute exact rational angle-bin upper bounds on sin and cos
    a_small_list = [sin_up(F(j, 4 * N) * PI_HI) for j in range(1, N + 1)]
    a_large_list = [F(1) if j == 1 else cos_up(F(j - 1, 4 * N) * PI_LO) for j in range(1, N + 1)]

    # Test delta_inv candidates per strategy
    strategies_out = []
    for idx in range(4):
        t_num = thresholds[idx]
        br = branches_list[idx]
        g_sym = g_syms[idx]
        print(f"Optimizing strategy {idx} ({names[idx]}, t={t_num}/2048, branches={br})...", flush=True)
        delta_cands = [8192] if idx < 3 else [12288, 16384, 20480]
        best_s = None
        for d_inv in delta_cands:
            r_frac = F(t_num, 2048) + F(1, d_inv)
            if idx == 0:
                tot = sum_caps_line(H16, r_frac)
                # Divide by 8 = 2 (antipodal ray) * 4 (clippedCap constant < 1/4)
                p_frac = F(tot, 8 * Q) * r_frac**15
            else:
                s = 0
                for j in range(N):
                    c_s = sum_caps_half(H8, r_frac, a_small_list[j])
                    c_l = sum_caps_half(H8, r_frac, a_large_list[j])
                    s += c_s * c_l
                # Divide by 4*N*Q^2 (4 = two antipodal signs; N bins; each sum_caps_half is scaled by Q)
                p_frac = F(s * br, 4 * N * Q * Q) * r_frac**14
            p_ppm = ceil_div(p_frac.numerator * Q, p_frac.denominator)
            bits = bits_for_strategy(d_inv, g_sym, weyl_lo)
            opt = optimize_tilt_and_hits(p_ppm, bits)
            print(f"  delta=1/{d_inv}: p_ppm={p_ppm}, bits={bits}, tilt={opt[2]}/{opt[3]}, misses={opt[0]}", flush=True)
            cand = dict(
                name=names[idx],
                threshold_num=t_num,
                threshold_den=2048,
                branches=br,
                delta_inv=d_inv,
                g_sym=g_sym,
                probability_per_million=p_ppm,
                bits_bound=bits,
                tilt=[opt[2], opt[3]],
                first_excluded_hits=opt[1],
                guaranteed_misses=opt[0],
            )
            if best_s is None or cand["guaranteed_misses"] > best_s["guaranteed_misses"]:
                best_s = cand
        strategies_out.append(best_s)

    sim_misses = min(s["guaranteed_misses"] for s in strategies_out)
    doc = dict(
        version="v1.0.0",
        rows=ROWS,
        angle_bins=N,
        prob_scale=Q,
        pi_lo=[PI_LO.numerator, PI_LO.denominator],
        pi_hi=[PI_HI.numerator, PI_HI.denominator],
        weyl_selberg_rat=[weyl_rat.numerator, weyl_rat.denominator],
        weyl_selberg_min_pow2=weyl_bits,
        gl32_order=gl,
        max_ray_count_8=max8_cnt,
        max_ray_count_16=max16_cnt,
        strategies=strategies_out,
        simultaneous_guaranteed_misses=sim_misses,
    )
    out_path = Path(__file__).resolve().parent / "rotation_cert.json"
    out_path.write_text(json.dumps(doc, indent=2) + "\n")
    print(f"Wrote {out_path}; simultaneous_guaranteed_misses = {sim_misses}", flush=True)


if __name__ == "__main__":
    compute()
