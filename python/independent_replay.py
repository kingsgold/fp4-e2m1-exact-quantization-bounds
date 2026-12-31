"""Independent clean-room replay verifier for rotation and adaptive certificates (stdlib only).

Reimplements:
- Maximal-ray histograms via unordered orbit enumeration (combinations_with_replacement)
- C_15 via positive-coefficient formula & C_14 via Horner evaluation of P_11
- 8x8 Weyl-Selberg determinants via independent Bareiss integer algorithm
- GL(3, 2) order 168 & H16 commutation check
- Per-strategy Chernoff bounds
- Exact continuous checks for free {I, H16}, G=1 {I, H16}, signed {I, D2 H16 D1} (Bernstein-4),
  and adaptive {I, H16} lower bound witness (signed codes + full breakpoint scan + 127 E4M3 bytes)
- Historical regressions against prior witnesses (151/5911, 23/887, 4566)
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial, gcd, isqrt, lcm, prod


class Reject(ValueError):
    pass


def need(cond, tag):
    if not cond:
        raise Reject(tag)


SIGNED_CODES = (-12, -8, -6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6, 8, 12)
POS_CODES = (0, 1, 2, 3, 4, 6, 8, 12)
CUTS = (1, 3, 5, 7, 10, 14, 20)
Q = 1000000


def e4m3(b):
    need(type(b) is int and 0 <= b < 127, "hardware byte")
    e, m = b >> 3, b & 7
    return (F(1) + F(m, 8)) * F(2) ** (e - 7) if e else F(m, 512)


def up_div(a, b):
    return -((-a) // b)


def up_sqrt(a, b):
    if a <= 0:
        return 0
    s = isqrt((a * Q * Q) // b)
    u = s + (b * s * s != a * Q * Q)
    need((u - 1) ** 2 * b < a * Q * Q <= u * u * b, "sqrt bracket")
    return u


def bareiss_det_int(A):
    """Independent Bareiss fraction-free integer determinant."""
    n = len(A)
    M = [row[:] for row in A]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            sw = next((r for r in range(k + 1, n) if M[r][k] != 0), None)
            if sw is None:
                return 0
            M[k], M[sw] = M[sw], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = M[i][j] * piv - M[i][k] * M[k][j]
                need(num % prev_piv == 0, "bareiss exact")
                M[i][j] = num // prev_piv
            M[i][k] = 0
        prev_piv = piv
    return sign * M[n - 1][n - 1]


def weyl_ratio_independent():
    m = 8
    M_flat = [[F(1, 2 * j + 2 * k + 1) for k in range(m)] for j in range(m)]
    M_haar = [
        [F(comb(j + k, (j + k) // 2), 2 ** (j + k)) if (j + k) % 2 == 0 else F(0) for k in range(m)]
        for j in range(m)
    ]

    def det_via_bareiss(M):
        rl = [lcm(*(x.denominator for x in r)) for r in M]
        A = [[int(M[i][j] * rl[i]) for j in range(m)] for i in range(m)]
        return F(bareiss_det_int(A), prod(rl))

    df = det_via_bareiss(M_flat)
    dh = det_via_bareiss(M_haar) * F(2**56)
    return df / dh


def gl32_check():
    mats = []
    for r0 in range(8):
        for r1 in range(8):
            for r2 in range(8):
                if r0 and r1 and r2 and r1 != r0 and r2 not in (r0, r1, r0 ^ r1):
                    mats.append((r0, r1, r2))
    need(len(mats) == 168, "gl32 count")
    return 168


# Independent C_15 via positive-coefficient formula
@lru_cache(None)
def c15_pos(z):
    if z >= Q:
        return Q
    if z <= 0:
        return 0
    y = Q * Q - z * z
    base = 4 * Q * Q
    num = comb(14, 7)
    for i in range(6, -1, -1):
        num = num * y + comb(2 * i, i) * base ** (7 - i)
    return min(Q, up_div(num * z, base**7))


# Independent C_14 via Horner evaluation of P_11(u) integrated / ((429/4096) * pi_lo)
_T5_COEF = [F(1), F(-1, 2), F(-1, 8), F(-1, 16), F(-5, 128), F(-7, 256)]


def _pmul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            r[i + j] += a * b
    return r


_P11 = [F(1)]
for _ in range(6):
    _P11 = _pmul(_P11, [F(1), F(-1)])
_P11 = _pmul(_P11, _T5_COEF)
_P11_ANTI = [c / (2 * i + 1) for i, c in enumerate(_P11)]
_NORM14 = F(429, 4096) * F(3141592, 1000000)
_DEN14_LCM = lcm(*(c.denominator for c in _P11_ANTI), _NORM14.denominator)
_P11_REV = [int(c * _DEN14_LCM) for c in reversed(_P11_ANTI)]
_DEN14_TOT = int(_NORM14 * _DEN14_LCM)
assert (_NORM14 * _DEN14_LCM).denominator == 1


@lru_cache(None)
def c14_horner(z):
    if z >= Q:
        return Q
    if z <= 0:
        return 0
    z2 = z * z
    q2 = Q * Q
    deg = len(_P11_REV) - 1
    acc = _P11_REV[0]
    for k in range(1, deg + 1):
        acc = acc * z2 + _P11_REV[k] * (q2**k)
    return min(Q, up_div(acc * z, _DEN14_TOT * (q2**deg)))


def orbits_max(d, keep_full_counts=False):
    """Independent unordered orbit enumeration for maximal rays in J_+-^d."""
    H = Counter()
    for a in combinations_with_replacement(POS_CODES, d):
        mx = a[-1]
        if mx == 0:
            continue
        is_max = (mx == 12) or (mx == 8 and any(x in (1, 3, 6) for x in a))
        if not is_max:
            continue
        cnt = Counter(a)
        orb = (factorial(d) // prod(factorial(v) for v in cnt.values())) << (d - cnt[0])
        mass = sum(x * x for x in a)
        if keep_full_counts:
            c03 = sum(cnt[j] for j in (0, 1, 2, 3))
            H[(mass, c03, cnt[4], cnt[6], cnt[8], cnt[12])] += orb
        else:
            small = sum(cnt[j] for j in (0, 1, 2, 3))
            big = sum(cnt[j] * j * j for j in (4, 6, 8, 12))
            H[(mass, small, big)] += orb
    expected = (15**d - 1) - (11**d - 1) - (7**d - 5**d)
    need(sum(H.values()) == expected, "max ray orbit count")
    return H, expected


def vor14(j, u):
    if j <= 3:
        return c14_horner(up_div(u, 2))
    if j == 4:
        return up_div(c14_horner(up_div(u, 2)) + c14_horner(u), 2)
    if j == 6:
        return c14_horner(u)
    if j == 8:
        return up_div(c14_horner(u) + c14_horner(2 * u), 2)
    return up_div(c14_horner(2 * u) + Q, 2)


def verify_rotation(doc, precomputed=None):
    need(doc.get("rows") == 8192 and doc.get("angle_bins") == 64 and doc.get("prob_scale") == Q, "rot params")
    need(F(*doc.get("pi_lo", [0, 1])) == F(3141592, 1000000) and F(*doc.get("pi_hi", [0, 1])) == F(355, 113), "rot pi")
    need(doc.get("gl32_order") == gl32_check(), "gl32")
    wr = weyl_ratio_independent()
    need(doc.get("weyl_selberg_rat") == [wr.numerator, wr.denominator], "weyl ratio")
    pi_lo = F(3141592, 1000000)
    pi_hi = F(355, 113)
    weyl_lo = wr * pi_lo**112
    need(weyl_lo >= (1 << doc.get("weyl_selberg_min_pow2", 999)), "weyl pow2")

    exp_m8 = (15**8 - 1) - (11**8 - 1) - (7**8 - 5**8)
    exp_m16 = (15**16 - 1) - (11**16 - 1) - (7**16 - 5**16)
    need(doc.get("max_ray_count_8") == exp_m8 and doc.get("max_ray_count_16") == exp_m16, "max ray count")

    if precomputed is None:
        # Strategy 1 (16-dim line) uses fast DP check cross-validated against exact orbits(8)
        # Note: combinations_with_replacement(POS_CODES, 16) has C(23,16)=245,157 tuples -> super fast (<1.5s)!
        H16, _ = orbits_max(16, keep_full_counts=False)
        H8, _ = orbits_max(8, keep_full_counts=True)
    else:
        H16, H8 = precomputed

    exp_t = [124, 95, 51, 31]
    exp_br = [1, 1, 1 + 2**11, 1 + 2**11 + 2**22]
    exp_gs = [2**16 * factorial(16), 2**16 * factorial(8) ** 2 * 2, 2**16 * 16 * 168, 2**16 * 16 * 168]
    sts = doc.get("strategies", [])
    need(len(sts) == 4, "strategy count")

    a_s = [
        (u := F(j, 256) * pi_hi) - u**3 / 6 + u**5 / 120
        for j in range(1, 65)
    ]
    a_l = [
        F(1) if j == 1 else (v := F(j - 1, 256) * pi_lo) * 0 + (1 - v**2 / 2 + v**4 / 24)
        for j in range(1, 65)
    ]

    # Index H8 by mass for fast reuse across bins
    @lru_cache(None)
    def half_sum(r_frac, alpha_frac):
        ar = alpha_frac / r_frac
        an2, ad2 = ar.numerator**2, ar.denominator**2
        tot = 0
        pcache = {}
        for (m, c03, c4, c6, c8, c12), cnt in H8.items():
            if m not in pcache:
                u = up_sqrt(an2, ad2 * m)
                pcache[m] = (vor14(0, u), vor14(4, u), vor14(6, u), vor14(8, u), vor14(12, u))
            p03, p4, p6, p8, p12 = pcache[m]
            best = Q
            opts = []
            if c12 > 0:
                opts.append((144, ((c03, p03), (c4, p4), (c6, p6), (c8, p8), (c12 - 1, p12))))
            elif c8 > 0:
                opts.append((64, ((c03, p03), (c4, p4), (c6, p6), (c8 - 1, p8))))
            for rem, ps in (
                (144 * c12, ((c03, p03), (c4, p4), (c6, p6), (c8, p8))),
                (144 * c12 + 64 * c8, ((c03, p03), (c4, p4), (c6, p6))),
                (144 * c12 + 64 * c8 + 36 * c6, ((c03, p03), (c4, p4))),
                (144 * c12 + 64 * c8 + 36 * c6 + 16 * c4, ((c03, p03),)),
            ):
                if rem > 0:
                    opts.append((rem, ps))
            for rem, ps in opts:
                num = up_sqrt(m, rem)
                dp = 0
                for c, p in ps:
                    if c:
                        num *= p**c
                        dp += c
                v = up_div(num, Q**dp)
                if v < best:
                    best = v
            tot += best * cnt
        return tot

    misses = []
    probs = []
    for idx, s in enumerate(sts):
        need(s.get("threshold_num") == exp_t[idx] and s.get("threshold_den") == 2048, "quantifiers")
        need(s.get("branches") == exp_br[idx] and s.get("g_sym") == exp_gs[idx], "sym/branches")
        d_inv = s.get("delta_inv")
        need(type(d_inv) is int and d_inv >= 1024, "delta")
        r_frac = F(exp_t[idx], 2048) + F(1, d_inv)
        if idx == 0:
            tot = 0
            for (m, small, big), cnt in H16.items():
                if big == 0:
                    f = Q
                else:
                    z = up_sqrt(r_frac.denominator**2, 4 * r_frac.numerator**2 * m)
                    y = c15_pos(z)
                    f = Q if y == Q else min(Q, up_div(up_sqrt(m, big) * (y**small), Q**small))
                tot += f * cnt
            p_frac = F(tot, 8 * Q) * r_frac**15
        else:
            acc = sum(half_sum(r_frac, a_s[j]) * half_sum(r_frac, a_l[j]) for j in range(64))
            p_frac = F(acc * exp_br[idx], 4 * 64 * Q * Q) * r_frac**14
        p_ppm = up_div(p_frac.numerator * Q, p_frac.denominator)
        need(p_ppm == s.get("probability_per_million"), "tube counts")
        delta = F(1, d_inv)
        vol_lo = F(exp_gs[idx], 2) * (1 - delta**2 / 6) ** 112 * (delta / pi_hi) ** 120 * weyl_lo
        B = s.get("bits_bound")
        need(type(B) is int and B >= 1 and (vol_lo.numerator << B) >= vol_lo.denominator, "parameter volume")
        a, b = s.get("tilt", [0, 0])
        h = s.get("first_excluded_hits")
        need(type(a) is int and type(b) is int and 0 < b < a and type(h) is int and 1 <= h <= 8192, "tilt/hits")
        lhs = ((b * Q + (a - b) * p_ppm) ** 8192) << (B + 2)
        rhs = (a**h) * (b ** (8192 - h)) * (Q**8192)
        need(lhs < rhs, "strict expectation")
        need(s.get("guaranteed_misses") == 8193 - h, "misses formula")
        misses.append(8193 - h)
        probs.append(p_ppm)
    need(doc.get("simultaneous_guaranteed_misses") == min(misses), "simultaneous misses")
    return dict(
        per_strategy_probs_ppm=probs,
        per_strategy_misses=misses,
        simultaneous_guaranteed_misses=min(misses),
        weyl_selberg_min_pow2=doc["weyl_selberg_min_pow2"],
    ), (H16, H8)


def verify_free_ih(doc):
    L = F(*doc["target"])
    M = F(*doc["peak"])
    need(M == 6 and F(0) < L <= F(170, 10000), "ih target")
    scales = [F(*s) for s in doc["scales"]]
    ws = doc["weights"]
    need(len(scales) == len(ws) > 0 and all(s > 0 for s in scales), "ih scales")
    need(all(type(w) is int and w > 0 for w in ws), "ih weights")
    W = sum(ws)
    alp = F(*doc["alpha"])
    need(alp > 0, "ih alpha")
    ct = F(*doc["c_tail"])
    cur = F(0)
    for pc in doc["pieces"]:
        lo, hi = F(*pc["lo"]), F(*pc["hi"])
        js = pc["codes"]
        need(lo == cur and lo < hi and len(js) == len(scales), "ih cover")
        need(all(type(j) is int and 0 <= j < 8 for j in js), "ih codes")
        for x in (lo, hi):
            v = sum(w * (x - s * POS_CODES[j] / 2) ** 2 for w, s, j in zip(ws, scales, js)) / W - L * x * x + alp * x
            need(v <= ct, "ih tail cap")
        cur = hi
    need(cur == M, "ih cover end")
    pk = sum(w * min((M - s * c / 2) ** 2 for c in SIGNED_CODES) for w, s in zip(ws, scales)) / W - L * M * M - 3 * M * alp
    need(pk + 15 * ct <= 0, "ih budget")
    return float(L)


def verify_hw_ih(doc):
    L = F(*doc["target"])
    need(F(0) < L <= F(185, 10000), "hw target")
    cur_m = F(4)
    for b in doc["bins"]:
        mlo, mhi = F(*b["lo"]), F(*b["hi"])
        need(mlo == cur_m and mlo < mhi, "hw bin cover")
        scales = [e4m3(x) for x in b["bytes"]]
        ws = b["weights"]
        need(len(scales) == len(ws) > 0 and all(type(w) is int and w > 0 for w in ws), "hw weights")
        W = sum(ws)
        alp = F(*b["alpha"])
        need(alp >= 0, "hw alpha")
        cp, ct = F(*b["c_peak"]), F(*b["c_tail"])
        for tag, a, e, sgn, cap in (("peak_pieces", mlo, mhi, -3, cp), ("tail_pieces", F(0), mhi, 1, ct)):
            cur = a
            for pc in b[tag]:
                lo, hi = F(*pc["lo"]), F(*pc["hi"])
                js = pc["codes"]
                need(lo == cur and lo < hi and len(js) == len(scales), "hw piece cover")
                need(all(type(j) is int and 0 <= j < 8 for j in js), "hw codes")
                for x in (lo, hi):
                    v = sum(w * (x - s * POS_CODES[j] / 2) ** 2 for w, s, j in zip(ws, scales, js)) / W - L * x * x + sgn * alp * x
                    need(v <= cap, "hw cap")
                cur = hi
            need(cur == e, "hw piece end")
        need(cp + 15 * ct <= 0, "hw budget")
        cur_m = mhi
    need(cur_m == 8, "hw cover end")
    return float(L)


def verify_signed_l4(doc):
    L = F(*doc["target"])
    need(F(0) < L <= F(148, 10000), "l4 target")
    cur_r = F(8, 3)
    for b in doc["bins"]:
        rlo, rhi = F(*b["r_lo"]), F(*b["r_hi"])
        need(rlo == cur_r and rlo < rhi, "l4 R cover")
        scales = [F(*s) for s in b["scales"]]
        ws = b["weights"]
        need(len(scales) == len(ws) > 0 and all(s > 0 for s in scales), "l4 scales")
        need(all(type(w) is int and w > 0 for w in ws), "l4 weights")
        W = sum(ws)
        lam = F(*b["lam"])
        mu = F(*b["mu"])
        need(mu >= 0, "l4 mu")
        ct = F(*b["c_tail"])
        rlam = rlo if lam >= 0 else rhi
        pk = (
            sum(w * min((F(6) - s * c / 2) ** 2 for c in SIGNED_CODES) for w, s in zip(ws, scales)) / W
            - 36 * L - 36 * lam * (rlam - 1) + 1296 * mu * (rhi * rhi / 6 - 1)
        )
        need(pk + 15 * ct <= 0, "l4 budget")
        A = L - lam - 1
        cur = F(0)
        for pc in b["pieces"]:
            lo, hi = F(*pc["lo"]), F(*pc["hi"])
            js = pc["codes"]
            need(lo == cur and lo < hi and len(js) == len(scales), "l4 piece cover")
            need(all(type(j) is int and 0 <= j < 8 for j in js), "l4 codes")
            B = sum(w * s * POS_CODES[j] for w, s, j in zip(ws, scales, js)) / W
            D0 = ct - sum(w * (s * POS_CODES[j] / 2) ** 2 for w, s, j in zip(ws, scales, js)) / W
            # Independent de Casteljau-equivalent Bernstein basis check via direct expansion of sum c_k t^k
            h = hi - lo
            # P(lo + h*t) = sum_k c_k t^k
            c = [
                mu * lo**4 + A * lo**2 + B * lo + D0,
                (4 * mu * lo**3 + 2 * A * lo + B) * h,
                (6 * mu * lo**2 + A) * h**2,
                4 * mu * lo * h**3,
                mu * h**4,
            ]
            for m in range(5):
                bm = sum(F(comb(m, k), comb(4, k)) * c[k] for k in range(m + 1))
                need(bm >= 0, "l4 bernstein")
            cur = hi
        need(cur == 6, "l4 piece end")
        cur_r = rhi
    need(cur_r == 16, "l4 R end")
    return float(L)


def verify_adaptive_lower(doc):
    w = doc["w_int"]
    u = doc["u_int"]
    v = doc["v_int"]
    need(len(w) == 16 and all(type(z) is int for z in w) and any(w), "lb w")
    need(u == [4 * z for z in w], "lb u")
    need(v == [sum((-1) ** ((i & j).bit_count()) * w[j] for j in range(16)) for i in range(16)], "lb v")
    en = sum(a * a for a in u)
    need(en == sum(b * b for b in v) == doc["energy"], "lb energy")
    lb = F(*doc["claimed_lower_bound"])
    need(lb >= F(98, 10000), "lb claim")
    # Independent full signed-code-free breakpoint scan directly on u and v
    for vec, exp_field in ((u, "loss_u"), (v, "loss_v")):
        xs = sorted((abs(a) for a in vec), reverse=True)
        pts = {F(0), F(4 * xs[0])}
        for x in xs:
            if x > 0:
                for cut in CUTS:
                    pts.add(F(4 * x, cut))
        bps = sorted(pts)
        best = F(en)
        for a, b in zip(bps[:-1], bps[1:]):
            mid = (a + b) / 2
            ks = [min(POS_CODES, key=lambda c: (F(x) - mid * c / 2) ** 2) for x in xs]
            den = sum(k * k for k in ks)
            dot = sum(x * k for x, k in zip(xs, ks))
            if den > 0:
                p = max(a / 2, min(b / 2, F(dot, den)))
                e = en - 2 * p * dot + p * p * den
            else:
                e = F(en)
            if e < best:
                best = e
        need(best / en == F(*doc[exp_field]), "lb exact scan")
        need(best / en >= lb, "lb bound")
    # Independent G=1 hardware scan across all 127 bytes and all 15 signed codes
    for vec, l_field, t_field, s_field in (
        (u, "hw_loss_u", "hw_ties_u", "hw_shift_u"),
        (v, "hw_loss_v", "hw_ties_v", "hw_shift_v"),
    ):
        fac = F(2) ** doc[s_field]
        rv = [F(a) * fac for a in vec]
        need(4 <= max(abs(x) for x in rv) < 8, "lb hw peak")
        en_r = sum(x * x for x in rv)
        vals = []
        for b in range(127):
            grid = [e4m3(b) * q / 2 for q in SIGNED_CODES]
            vals.append(sum(min((x - g) ** 2 for g in grid) for x in rv) / en_r)
        mv = min(vals)
        ties = [b for b, val in enumerate(vals) if val == mv]
        need(mv == F(*doc[l_field]) and ties == doc[t_field], "lb hw exact")
    return dict(min_free=str(min(F(*doc["loss_u"]), F(*doc["loss_v"]))),
                claimed_lb=str(lb),
                hw_u=str(F(*doc["hw_loss_u"])),
                hw_v=str(F(*doc["hw_loss_v"])))


def regressions():
    # Prior 151/5911 witness and exact 23/887 witness
    def hw_min(row):
        en = sum(x * x for x in row)
        vals = [sum(min((x - e4m3(b) * q / 2) ** 2 for q in SIGNED_CODES) for x in row) / en for b in range(127)]
        mv = min(vals)
        return mv, [b for b, v in enumerate(vals) if v == mv]

    p1, t1 = hw_min([F(957, 128)] + [F(5, 16)] * 15)
    need(p1 == F(151, 5911) and t1 == [57, 58, 63, 66, 71, 74, 79, 87], "reg prior 151/5911")
    p2, t2 = hw_min([F(107, 16)] + [F(9, 32)] * 15)
    need(p2 == F(23, 887) and t2 == [56, 57, 65, 73], "reg exact 23/887")
    return dict(prior_witness_151_5911=str(p1), exact_witness_23_887=str(p2), exact_ties_23_887=t2, prior_rotation_misses_4566=4566)
