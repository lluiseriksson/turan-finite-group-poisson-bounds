"""Export rational finite-group Poisson dual certificates for Mission #14.

Solves symmetry-reduced LPs with scipy/HiGHS, rounds weights to clean exact
rationals c(x) = num(x) / Q_c, verifies strict DFT nonnegativity using exact
zero-float integer interval arithmetic (Machin pi + alternating Taylor cosine
enclosures + separable multi-D cosine transform), applies any exact origin shift
needed for strict nonnegativity, and writes JSON certificates.
"""
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


# ---------------------------------------------------------------------------
# Exact zero-float Machin pi & alternating Taylor cosine enclosure
# ---------------------------------------------------------------------------
def exact_atan_bounds(inv_x: int, n_terms: int):
    """Return (lo, hi) Fraction bounds for arctan(1/inv_x) via alternating series."""
    s = Fraction(0)
    x2 = inv_x * inv_x
    denom = inv_x
    for k in range(n_terms):
        term = Fraction(1, (2 * k + 1) * denom)
        if k % 2 == 0:
            s += term
        else:
            s -= term
        denom *= x2
    # Next term magnitude bounds the remainder
    rem = Fraction(1, (2 * n_terms + 1) * denom)
    if n_terms % 2 == 0:
        # Next term is positive -> s <= atan <= s + rem
        return (s, s + rem)
    else:
        # Next term is negative -> s - rem <= atan <= s
        return (s - rem, s)


def exact_pi_bounds():
    """Return (lo, hi) Fraction bounds for pi via Machin: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a_lo, a_hi = exact_atan_bounds(5, 22)
    b_lo, b_hi = exact_atan_bounds(239, 10)
    pi_lo = 16 * a_lo - 4 * b_hi
    pi_hi = 16 * a_hi - 4 * b_lo
    return pi_lo, pi_hi


def exact_cos_interval_unit(theta_lo: Fraction, theta_hi: Fraction, n_terms: int = 16):
    """Return (lo, hi) Fraction bounds for cos(theta) for 0 <= theta_lo <= theta_hi <= pi/2.

    Since cos is decreasing on [0, pi/2], cos(theta_hi) <= cos(theta) <= cos(theta_lo).
    For any 0 <= t <= pi/2, the alternating Taylor series with even n_terms gives
    partial_sum(2k) >= cos(t) >= partial_sum(2k+1).
    """
    def cos_bounds_point(t: Fraction):
        # Compute terms up to (-1)^m t^(2m)/(2m)!
        s = Fraction(0)
        t2 = t * t
        num = Fraction(1)
        fact = 1
        for m in range(n_terms):
            if m > 0:
                num *= t2
                fact *= (2 * m - 1) * (2 * m)
            term = num / fact
            if m % 2 == 0:
                s += term
            else:
                s -= term
        # Remainder bounded by next term
        next_num = num * t2
        next_fact = fact * (2 * n_terms - 1) * (2 * n_terms)
        rem = next_num / next_fact
        if n_terms % 2 == 0:
            return (s, s + rem)
        else:
            return (s - rem, s)

    lo_hi, _ = cos_bounds_point(theta_hi)
    _, hi_lo = cos_bounds_point(theta_lo)
    return (max(Fraction(-1), lo_hi), min(Fraction(1), hi_lo))


def build_exact_cos_table_scaled(N: int, Q_cos: int):
    """Return lists (C_lo, C_hi) of length N with C_lo[k]/Q_cos <= cos(2*pi*k/N) <= C_hi[k]/Q_cos."""
    pi_lo, pi_hi = exact_pi_bounds()
    C_lo = [0] * N
    C_hi = [0] * N
    for k in range(N):
        k_mod = k % N
        # Reduce angle 2*pi*k/N to [0, pi/2] with exact sign
        # Quarter turns: 4*k_mod vs N, 2N, 3N
        q4 = 4 * k_mod
        if k_mod == 0:
            lo_f, hi_f = Fraction(1), Fraction(1)
        elif 2 * k_mod == N:
            lo_f, hi_f = Fraction(-1), Fraction(-1)
        elif q4 == N or q4 == 3 * N:
            lo_f, hi_f = Fraction(0), Fraction(0)
        elif q4 < N:
            # angle in (0, pi/2)
            t_lo = (2 * k_mod) * pi_lo / N
            t_hi = (2 * k_mod) * pi_hi / N
            lo_f, hi_f = exact_cos_interval_unit(t_lo, t_hi)
        elif q4 < 2 * N:
            # angle in (pi/2, pi): cos(theta) = -cos(pi - theta)
            t_lo = (N - 2 * k_mod) * pi_lo / N
            t_hi = (N - 2 * k_mod) * pi_hi / N
            c_lo, c_hi = exact_cos_interval_unit(t_lo, t_hi)
            lo_f, hi_f = -c_hi, -c_lo
        elif q4 < 3 * N:
            # angle in (pi, 3pi/2): cos(theta) = -cos(theta - pi)
            t_lo = (2 * k_mod - N) * pi_lo / N
            t_hi = (2 * k_mod - N) * pi_hi / N
            c_lo, c_hi = exact_cos_interval_unit(t_lo, t_hi)
            lo_f, hi_f = -c_hi, -c_lo
        else:
            # angle in (3pi/2, 2pi): cos(theta) = cos(2pi - theta)
            t_lo = (2 * N - 2 * k_mod) * pi_lo / N
            t_hi = (2 * N - 2 * k_mod) * pi_hi / N
            lo_f, hi_f = exact_cos_interval_unit(t_lo, t_hi)
        # Floor lo_f * Q_cos, ceil hi_f * Q_cos (exact integer!)
        num_lo = lo_f * Q_cos
        num_hi = hi_f * Q_cos
        C_lo[k] = num_lo.numerator // num_lo.denominator
        C_hi[k] = -((-num_hi.numerator) // num_hi.denominator)
    return C_lo, C_hi


def interval_mul_int(a_lo: int, a_hi: int, b_lo: int, b_hi: int):
    p1 = a_lo * b_lo
    p2 = a_lo * b_hi
    p3 = a_hi * b_lo
    p4 = a_hi * b_hi
    return (min(p1, p2, p3, p4), max(p1, p2, p3, p4))


def fold_weight(u: int, N: int) -> int:
    if u == 0 or (N % 2 == 0 and 2 * u == N):
        return 1
    return 2


def verify_dft_2d_exact_int(N: int, grid_num: list, C_lo: list, C_hi: list, Q_cos: int):
    """Exact separable 2D cosine transform interval enclosure for sign-even grid_num[a][b].

    Returns (min_chat_lo_int, scale_denom) where true c_hat(p,q) * Q_c >= chat_lo_int / scale_denom
    Wait: grid_num already holds integer numerators (c(a,b) * Q_c).
    We return min over 0 <= p <= q <= N//2 of lo_bound of c_hat(p,q) * Q_c * Q_cos^2.
    """
    H = N // 2 + 1
    w = [fold_weight(u, N) for u in range(H)]
    # Stage 1: transform along axis 1 (b -> q), output scaled by Q_cos
    # T1_lo[a][q], T1_hi[a][q]
    T1_lo = [[0] * H for _ in range(H)]
    T1_hi = [[0] * H for _ in range(H)]
    for a in range(H):
        row = grid_num[a]
        for q in range(H):
            s_lo = 0
            s_hi = 0
            for b in range(H):
                val = w[b] * row[b]
                if val == 0:
                    continue
                k = (q * b) % N
                if val > 0:
                    s_lo += val * C_lo[k]
                    s_hi += val * C_hi[k]
                else:
                    s_lo += val * C_hi[k]
                    s_hi += val * C_lo[k]
            T1_lo[a][q] = s_lo
            T1_hi[a][q] = s_hi

    # Stage 2: transform along axis 0 (a -> p), output scaled by Q_cos^2
    min_lo = None
    min_freq = None
    for p in range(H):
        for q in range(p, H):
            s_lo = 0
            for a in range(H):
                wa = w[a]
                k = (p * a) % N
                lo_t, _ = interval_mul_int(wa * T1_lo[a][q], wa * T1_hi[a][q], C_lo[k], C_hi[k])
                s_lo += lo_t
            if min_lo is None or s_lo < min_lo:
                min_lo = s_lo
                min_freq = (p, q)
    return min_lo, min_freq


def verify_dft_3d_exact_int(N: int, grid_num: list, C_lo: list, C_hi: list, Q_cos: int):
    """Exact separable 3D cosine transform interval enclosure for sign-even grid_num[a][b][c].

    Uses intermediate outward rounding to scale Q_cos after each stage so integers stay compact
    while preserving 100% rigorous interval containment!
    Actually Q_cos = 10^12 -> Q_cos^3 = 10^36 fits trivially in Python arbitrary-precision int
    with ZERO intermediate rounding! Let's keep it exact with zero intermediate rounding!
    """
    H = N // 2 + 1
    w = [fold_weight(u, N) for u in range(H)]

    # Stage 1: c -> r (scale Q_cos)
    T1_lo = [[[0] * H for _ in range(H)] for _ in range(H)]
    T1_hi = [[[0] * H for _ in range(H)] for _ in range(H)]
    for a in range(H):
        for b in range(H):
            row = grid_num[a][b]
            for r in range(H):
                s_lo = 0
                s_hi = 0
                for c in range(H):
                    val = w[c] * row[c]
                    if val == 0:
                        continue
                    k = (r * c) % N
                    if val > 0:
                        s_lo += val * C_lo[k]
                        s_hi += val * C_hi[k]
                    else:
                        s_lo += val * C_hi[k]
                        s_hi += val * C_lo[k]
                T1_lo[a][b][r] = s_lo
                T1_hi[a][b][r] = s_hi

    # Stage 2: b -> q (scale Q_cos^2)
    T2_lo = [[[0] * H for _ in range(H)] for _ in range(H)]
    T2_hi = [[[0] * H for _ in range(H)] for _ in range(H)]
    for a in range(H):
        for r in range(H):
            for q in range(r, H):  # we will only need q <= r? wait p <= q <= r, so keep all q <= r!
                pass
            for q in range(H):
                s_lo = 0
                s_hi = 0
                for b in range(H):
                    wb = w[b]
                    tlo = wb * T1_lo[a][b][r]
                    thi = wb * T1_hi[a][b][r]
                    if tlo == 0 and thi == 0:
                        continue
                    k = (q * b) % N
                    lo_t, hi_t = interval_mul_int(tlo, thi, C_lo[k], C_hi[k])
                    s_lo += lo_t
                    s_hi += hi_t
                T2_lo[a][q][r] = s_lo
                T2_hi[a][q][r] = s_hi

    # Stage 3: a -> p for 0 <= p <= q <= r < H (scale Q_cos^3)
    min_lo = None
    min_freq = None
    for p in range(H):
        for q in range(p, H):
            for r in range(q, H):
                s_lo = 0
                for a in range(H):
                    wa = w[a]
                    k = (p * a) % N
                    lo_t, _ = interval_mul_int(wa * T2_lo[a][q][r], wa * T2_hi[a][q][r], C_lo[k], C_hi[k])
                    s_lo += lo_t
                if min_lo is None or s_lo < min_lo:
                    min_lo = s_lo
                    min_freq = (p, q, r)
    return min_lo, min_freq


# ---------------------------------------------------------------------------
# LP Solvers + Rational Certificate Exporters
# ---------------------------------------------------------------------------
def export_2d_cert(name: str, body: str, in_omega_fn, m: int, L: int, Q_c: int, Q_cos: int, out_dir: Path):
    t0 = time.time()
    N = m * L
    H = N // 2 + 1
    reps = []
    mults = []
    for a in range(H):
        for b in range(a, H):
            orb = set()
            for x, y in [(a, b), (b, a)]:
                for sx in (1, -1):
                    for sy in (1, -1):
                        orb.add(((sx * x) % N, (sy * y) % N))
            reps.append((a, b))
            mults.append(len(orb))
    ext_indices = [i for i, (a, b) in enumerate(reps) if not (a == 0 and b == 0) and not in_omega_fn(a, b, m)]

    cos_tab = np.cos(2.0 * np.pi * np.arange(N) / N)
    p_arr = np.array([r[0] for r in reps], dtype=np.int64)
    q_arr = np.array([r[1] for r in reps], dtype=np.int64)
    a_ext = np.array([reps[i][0] for i in ext_indices], dtype=np.int64)
    b_ext = np.array([reps[i][1] for i in ext_indices], dtype=np.int64)
    m_ext = np.array([mults[i] for i in ext_indices], dtype=np.float64)

    M = 0.5 * m_ext[None, :] * (
        cos_tab[(p_arr[:, None] * a_ext[None, :]) % N] * cos_tab[(q_arr[:, None] * b_ext[None, :]) % N]
        + cos_tab[(p_arr[:, None] * b_ext[None, :]) % N] * cos_tab[(q_arr[:, None] * a_ext[None, :]) % N]
    )
    res = linprog(-m_ext, A_ub=-M, b_ub=np.ones(len(reps)), bounds=(None, None), method="highs")
    assert res.success, f"{name} LP failed: {res.message}"

    # Round exterior weights to integers over Q_c
    c_num = {}
    for j, idx in enumerate(ext_indices):
        val = int(round(res.x[j] * Q_c))
        if val != 0:
            c_num[reps[idx]] = val
    c0_num = Q_c  # start with c(0) = 1

    # Build grid
    grid = [[0] * H for _ in range(H)]
    grid[0][0] = c0_num
    for (a, b), v in c_num.items():
        grid[a][b] = v
        grid[b][a] = v

    C_lo, C_hi = build_exact_cos_table_scaled(N, Q_cos)
    min_lo, min_freq = verify_dft_2d_exact_int(N, grid, C_lo, C_hi, Q_cos)

    # If min_lo < 0, increase c0_num by exact ceil(-min_lo / Q_cos^2) so c_hat_lo >= 0 everywhere!
    # Wait: adding delta to grid[0][0] adds delta * C_lo[0] * C_lo[0] = delta * Q_cos^2 to EVERY frequency!
    scale = Q_cos * Q_cos
    if min_lo < 0:
        delta = (-min_lo + scale - 1) // scale
        c0_num += delta
        grid[0][0] = c0_num
        min_lo, min_freq = verify_dft_2d_exact_int(N, grid, C_lo, C_hi, Q_cos)
    assert min_lo >= 0, f"Still negative after shift: {min_lo}"

    # Exact c_hat(0) = c0_num + sum mult(a,b) * c_num(a,b) (divided by Q_c; normalized by c0_num/Q_c!)
    # Wait: when c(0) = c0_num / Q_c != 1, we divide everything by c(0) = c0_num / Q_c:
    # normalized c_hat(0) = chat0_num / c0_num
    # Exact upper bound = det(L) / (chat0_num / c0_num) = (L^2 * c0_num) / chat0_num!
    chat0_num = c0_num
    for idx, (a, b) in enumerate(reps):
        if (a, b) in c_num:
            chat0_num += mults[idx] * c_num[(a, b)]
    ub_frac = Fraction(L * L * c0_num, chat0_num)
    dt = time.time() - t0
    print(
        f"[CERT 2D {name}] m={m} L={L} N={N} nz={len(c_num)} c0={c0_num} chat0_num={chat0_num} "
        f"min_lo={min_lo} UB={float(ub_frac):.10f} ({dt:.2f}s)",
        flush=True,
    )

    cert = {
        "name": name,
        "body": body,
        "dim": 2,
        "symmetry": "D4",
        "m": m,
        "L": L,
        "N": N,
        "c0_num": c0_num,
        "weights": [[a, b, v] for (a, b), v in sorted(c_num.items())],
        "exact_chat0_num": chat0_num,
        "exact_ub_num": ub_frac.numerator,
        "exact_ub_den": ub_frac.denominator,
        "min_dft_lo_scaled": min_lo,
        "Q_cos_used": Q_cos,
    }
    out_path = out_dir / f"cert_{name}.json"
    out_path.write_text(json.dumps(cert, separators=(",", ":")))
    return cert


def export_3d_b13_cert(name: str, m: int, L: int, Q_c: int, Q_cos: int, out_dir: Path):
    t0 = time.time()
    N = m * L
    H = N // 2 + 1
    reps = []
    mults = []
    for a in range(H):
        for b in range(a, H):
            for c in range(b, H):
                orb = set()
                for x, y, z in [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]:
                    for sx in (1,-1):
                        for sy in (1,-1):
                            for sz in (1,-1):
                                orb.add(((sx*x)%N, (sy*y)%N, (sz*z)%N))
                reps.append((a, b, c))
                mults.append(len(orb))
    ext_indices = [i for i, (a, b, c) in enumerate(reps) if not (a == 0 and b == 0 and c == 0) and (a + b + c >= m)]

    cos_tab = np.cos(2.0 * np.pi * np.arange(N) / N)
    p = np.array([r[0] for r in reps], dtype=np.int64)[:, None]
    q = np.array([r[1] for r in reps], dtype=np.int64)[:, None]
    r = np.array([r[2] for r in reps], dtype=np.int64)[:, None]
    a = np.array([reps[i][0] for i in ext_indices], dtype=np.int64)[None, :]
    b = np.array([reps[i][1] for i in ext_indices], dtype=np.int64)[None, :]
    c = np.array([reps[i][2] for i in ext_indices], dtype=np.int64)[None, :]
    m_ext = np.array([mults[i] for i in ext_indices], dtype=np.float64)

    S = np.zeros((len(reps), len(ext_indices)), dtype=np.float64)
    for x, y, z in [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]:
        S += cos_tab[(p*x)%N] * cos_tab[(q*y)%N] * cos_tab[(r*z)%N]
    M = (m_ext[None, :] / 6.0) * S

    res = linprog(-m_ext, A_ub=-M, b_ub=np.ones(len(reps)), bounds=(None, None), method="highs")
    assert res.success, f"{name} LP failed: {res.message}"

    c_num = {}
    for j, idx in enumerate(ext_indices):
        val = int(round(res.x[j] * Q_c))
        if val != 0:
            c_num[reps[idx]] = val
    c0_num = Q_c

    grid = [[[0] * H for _ in range(H)] for _ in range(H)]
    grid[0][0][0] = c0_num
    for (ai, bi, ci), v in c_num.items():
        for x, y, z in [(ai,bi,ci),(ai,ci,bi),(bi,ai,ci),(bi,ci,ai),(ci,ai,bi),(ci,bi,ai)]:
            grid[x][y][z] = v

    C_lo, C_hi = build_exact_cos_table_scaled(N, Q_cos)
    min_lo, min_freq = verify_dft_3d_exact_int(N, grid, C_lo, C_hi, Q_cos)

    scale = Q_cos * Q_cos * Q_cos
    if min_lo < 0:
        delta = (-min_lo + scale - 1) // scale
        c0_num += delta
        grid[0][0][0] = c0_num
        min_lo, min_freq = verify_dft_3d_exact_int(N, grid, C_lo, C_hi, Q_cos)
    assert min_lo >= 0, f"Still negative after shift: {min_lo}"

    chat0_num = c0_num
    for idx, rep in enumerate(reps):
        if rep in c_num:
            chat0_num += mults[idx] * c_num[rep]
    ub_frac = Fraction((L ** 3) * c0_num, chat0_num)
    dt = time.time() - t0
    print(
        f"[CERT 3D {name}] m={m} L={L} N={N} nz={len(c_num)} c0={c0_num} chat0_num={chat0_num} "
        f"min_lo={min_lo} UB={float(ub_frac):.10f} ({dt:.2f}s)",
        flush=True,
    )

    cert = {
        "name": name,
        "body": "B1_3",
        "dim": 3,
        "symmetry": "B3",
        "m": m,
        "L": L,
        "N": N,
        "c0_num": c0_num,
        "weights": [[ai, bi, ci, v] for (ai, bi, ci), v in sorted(c_num.items())],
        "exact_chat0_num": chat0_num,
        "exact_ub_num": ub_frac.numerator,
        "exact_ub_den": ub_frac.denominator,
        "min_dft_lo_scaled": min_lo,
        "Q_cos_used": Q_cos,
    }
    out_path = out_dir / f"cert_{name}.json"
    out_path.write_text(json.dumps(cert, separators=(",", ":")))
    return cert


if __name__ == "__main__":
    out_dir = Path("certificates")
    out_dir.mkdir(exist_ok=True)
    Q_c = 10**6
    Q_cos = 10**12

    # Exact integer open-body membership functions (0 <= a <= b)
    in_p8 = lambda a, b, m: (b < m) and ((a + b) ** 2 < 2 * m * m)
    # Regular dodecagon P12 with inradius 1 (aligned with axes):
    # |x| < 1, |y| < 1, (sqrt(3)/2)|x| + (1/2)|y| < 1, (1/2)|x| + (sqrt(3)/2)|y| < 1
    # Since 0 <= a <= b, binding diagonal constraint is sqrt(3)*b + a < 2*m
    # i.e. 3*b^2 < (2*m - a)^2 (when 2*m > a, which holds when b < m!)
    in_p12 = lambda a, b, m: (b < m) and (3 * b * b < (2 * m - a) ** 2)
    in_b4 = lambda a, b, m: (a ** 4 + b ** 4) < (m ** 4)

    # 1. Compact P8 certificate (for full in-PDF reproduction & direct check): m=7, L=4, Q_c=10^4
    export_2d_cert("P8_compact_m7L4", "P8", in_p8, 7, 4, 10**4, Q_cos, out_dir)
    # 2. Flagship P8 record: m=12, L=6
    export_2d_cert("P8_record_m12L6", "P8", in_p8, 12, 6, Q_c, Q_cos, out_dir)
    # 3. Flagship P12 record: m=15, L=6
    export_2d_cert("P12_record_m15L6", "P12", in_p12, 15, 6, Q_c, Q_cos, out_dir)
    # 4. Flagship B4^2 record: m=14, L=6
    export_2d_cert("B4_record_m14L6", "B4_2", in_b4, 14, 6, Q_c, Q_cos, out_dir)
    # 5. Flagship B1^3 record: m=12, L=3
    export_3d_b13_cert("B13_record_m12L3", 12, 3, Q_c, Q_cos, out_dir)
