"""AST-audited zero-float exact-Q verifier for Mission #14.

Verifies all five finite-group Poisson dual certificates for Turan's extremal
problem on non-tiling convex bodies (P8 compact, P8 record, B1^3 record,
P12 record, B4^2 record) using ONLY pure Python exact integers and Fractions.
"""
import ast
import json
from fractions import Fraction
from pathlib import Path

FORBIDDEN_IMPORTS = {
    "numpy",
    "scipy",
    "math",
    "cmath",
    "decimal",
    "mpmath",
    "statistics",
    "sympy",
}


def ast_audit(path: Path):
    """Return (float_calls, float_literals, forbidden_imports) for a Python file."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_calls = 0
    float_literals = 0
    forbidden = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    forbidden.append(alias.name)
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    forbidden.append(node.module)
    return float_calls, float_literals, sorted(set(forbidden))


def exact_atan_bounds(inv_x: int, n_terms: int):
    """Rigorous Fraction enclosure (lo, hi) for arctan(1/inv_x), inv_x >= 2."""
    assert inv_x >= 2 and n_terms >= 2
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
    rem = Fraction(1, (2 * n_terms + 1) * denom)
    if n_terms % 2 == 0:
        return s, s + rem
    return s - rem, s


def exact_pi_bounds():
    """Machin's formula pi = 16*atan(1/5) - 4*atan(1/239) in exact Fractions."""
    a_lo, a_hi = exact_atan_bounds(5, 22)
    b_lo, b_hi = exact_atan_bounds(239, 10)
    pi_lo = 16 * a_lo - 4 * b_hi
    pi_hi = 16 * a_hi - 4 * b_lo
    assert Fraction(314159265, 10**8) < pi_lo < pi_hi < Fraction(314159266, 10**8)
    return pi_lo, pi_hi


def exact_cos_point_bounds(t: Fraction, n_terms: int = 16):
    """Rigorous Fraction enclosure (lo, hi) for cos(t), 0 <= t <= 2."""
    assert Fraction(0) <= t <= Fraction(2)
    assert n_terms >= 4
    s = Fraction(0)
    t2 = t * t
    num = Fraction(1)
    fact = 1
    prev_term = None
    for m in range(n_terms):
        if m > 0:
            num *= t2
            fact *= (2 * m - 1) * (2 * m)
        term = num / fact
        # For t <= 2, t^2/(2m*(2m-1)) <= 4/12 < 1 for all m >= 2 (and <= 2 for m=1)
        if m >= 2:
            assert prev_term is not None and term < prev_term
        prev_term = term
        if m % 2 == 0:
            s += term
        else:
            s -= term
    next_term = (num * t2) / (fact * (2 * n_terms - 1) * (2 * n_terms))
    assert next_term < prev_term
    if n_terms % 2 == 0:
        return s, s + next_term
    return s - next_term, s


def exact_cos_interval_first_quadrant(t_lo: Fraction, t_hi: Fraction):
    """For 0 <= t_lo <= t_hi <= pi/2, cos is decreasing: cos(t_hi) <= cos(t) <= cos(t_lo)."""
    assert Fraction(0) <= t_lo <= t_hi <= Fraction(16, 10)
    lo, _ = exact_cos_point_bounds(t_hi)
    _, hi = exact_cos_point_bounds(t_lo)
    if lo < Fraction(-1):
        lo = Fraction(-1)
    if hi > Fraction(1):
        hi = Fraction(1)
    assert lo <= hi
    return lo, hi


def build_exact_cos_table(N: int, Q_cos: int):
    """Return integer tables (C_lo, C_hi) with C_lo[k]/Q_cos <= cos(2*pi*k/N) <= C_hi[k]/Q_cos."""
    pi_lo, pi_hi = exact_pi_bounds()
    C_lo = [0] * N
    C_hi = [0] * N
    for k in range(N):
        q4 = 4 * k
        if k == 0:
            lo_f, hi_f = Fraction(1), Fraction(1)
        elif 2 * k == N:
            lo_f, hi_f = Fraction(-1), Fraction(-1)
        elif q4 == N or q4 == 3 * N:
            lo_f, hi_f = Fraction(0), Fraction(0)
        elif q4 < N:
            lo_f, hi_f = exact_cos_interval_first_quadrant(
                (2 * k) * pi_lo / N, (2 * k) * pi_hi / N
            )
        elif q4 < 2 * N:
            c_lo, c_hi = exact_cos_interval_first_quadrant(
                (N - 2 * k) * pi_lo / N, (N - 2 * k) * pi_hi / N
            )
            lo_f, hi_f = -c_hi, -c_lo
        elif q4 < 3 * N:
            c_lo, c_hi = exact_cos_interval_first_quadrant(
                (2 * k - N) * pi_lo / N, (2 * k - N) * pi_hi / N
            )
            lo_f, hi_f = -c_hi, -c_lo
        else:
            lo_f, hi_f = exact_cos_interval_first_quadrant(
                (2 * N - 2 * k) * pi_lo / N, (2 * N - 2 * k) * pi_hi / N
            )
        num_lo = lo_f * Q_cos
        num_hi = hi_f * Q_cos
        C_lo[k] = num_lo.numerator // num_lo.denominator
        C_hi[k] = -((-num_hi.numerator) // num_hi.denominator)
        assert C_lo[k] <= C_hi[k]
    return C_lo, C_hi


def interval_mul(a_lo: int, a_hi: int, b_lo: int, b_hi: int):
    p1 = a_lo * b_lo
    p2 = a_lo * b_hi
    p3 = a_hi * b_lo
    p4 = a_hi * b_hi
    return min(p1, p2, p3, p4), max(p1, p2, p3, p4)


def fold_weight(u: int, N: int) -> int:
    if u == 0 or (N % 2 == 0 and 2 * u == N):
        return 1
    return 2


def is_in_open_body(body: str, coords, m: int) -> bool:
    """Exact integer membership test for (coords / m) in open body Omega."""
    if body == "P8":
        a, b = coords
        assert 0 <= a <= b
        return (b < m) and ((a + b) * (a + b) < 2 * m * m)
    if body == "P12":
        a, b = coords
        assert 0 <= a <= b
        # Regular dodecagon with inradius 1: max(|x|,|y|)<1 and sqrt(3)*max + min < 2
        return (b < m) and (3 * b * b < (2 * m - a) * (2 * m - a))
    if body == "B4_2":
        a, b = coords
        assert 0 <= a <= b
        return (a ** 4 + b ** 4) < (m ** 4)
    if body == "B1_3":
        a, b, c = coords
        assert 0 <= a <= b <= c
        return (a + b + c) < m
    raise ValueError(f"Unknown body: {body}")


def orbit_size_d4(a: int, b: int, N: int) -> int:
    orb = set()
    for x, y in ((a, b), (b, a)):
        for sx in (1, -1):
            for sy in (1, -1):
                orb.add(((sx * x) % N, (sy * y) % N))
    return len(orb)


def orbit_size_b3(a: int, b: int, c: int, N: int) -> int:
    orb = set()
    for x, y, z in (
        (a, b, c),
        (a, c, b),
        (b, a, c),
        (b, c, a),
        (c, a, b),
        (c, b, a),
    ):
        for sx in (1, -1):
            for sy in (1, -1):
                for sz in (1, -1):
                    orb.add(((sx * x) % N, (sy * y) % N, (sz * z) % N))
    return len(orb)


def verify_dft_2d(N: int, grid: list, C_lo: list, C_hi: list):
    H = N // 2 + 1
    w = [fold_weight(u, N) for u in range(H)]
    T1_lo = [[0] * H for _ in range(H)]
    T1_hi = [[0] * H for _ in range(H)]
    for a in range(H):
        row = grid[a]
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

    min_lo = None
    for p in range(H):
        for q in range(p, H):
            s_lo = 0
            for a in range(H):
                wa = w[a]
                k = (p * a) % N
                lo_t, _ = interval_mul(wa * T1_lo[a][q], wa * T1_hi[a][q], C_lo[k], C_hi[k])
                s_lo += lo_t
            if min_lo is None or s_lo < min_lo:
                min_lo = s_lo
    return min_lo


def verify_dft_3d(N: int, grid: list, C_lo: list, C_hi: list):
    H = N // 2 + 1
    w = [fold_weight(u, N) for u in range(H)]
    T1_lo = [[[0] * H for _ in range(H)] for _ in range(H)]
    T1_hi = [[[0] * H for _ in range(H)] for _ in range(H)]
    for a in range(H):
        for b in range(H):
            row = grid[a][b]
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

    T2_lo = [[[0] * H for _ in range(H)] for _ in range(H)]
    T2_hi = [[[0] * H for _ in range(H)] for _ in range(H)]
    for a in range(H):
        for r in range(H):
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
                    lo_t, hi_t = interval_mul(tlo, thi, C_lo[k], C_hi[k])
                    s_lo += lo_t
                    s_hi += hi_t
                T2_lo[a][q][r] = s_lo
                T2_hi[a][q][r] = s_hi

    min_lo = None
    for p in range(H):
        for q in range(p, H):
            for r in range(q, H):
                s_lo = 0
                for a in range(H):
                    wa = w[a]
                    k = (p * a) % N
                    lo_t, _ = interval_mul(wa * T2_lo[a][q][r], wa * T2_hi[a][q][r], C_lo[k], C_hi[k])
                    s_lo += lo_t
                if min_lo is None or s_lo < min_lo:
                    min_lo = s_lo
    return min_lo


def verify_beats_packing_exact(body: str, ub: Fraction):
    """Exact polynomial Fraction verification that ub < Delta(body)."""
    assert ub > 0
    if body == "P8":
        # Reinhardt (1934): Delta(P8) = sqrt(2) - 1/2
        # ub < sqrt(2) - 1/2 <=> (2*ub + 1)^2 < 8
        lhs = (2 * ub + 1) ** 2
        assert lhs < 8, f"P8 failed Reinhardt check: {lhs} >= 8"
    elif body == "B1_3":
        # Minkowski (1904): Delta(B1^3) = 19/108
        assert ub < Fraction(19, 108), f"B1_3 failed Minkowski check: {ub} >= 19/108"
    elif body == "P12":
        # Optimal lattice packing of P12: Delta(P12) = sqrt(3)/2
        # ub < sqrt(3)/2 <=> 4*ub^2 < 3
        lhs = 4 * ub * ub
        assert lhs < 3, f"P12 failed packing check: {lhs} >= 3"
    elif body == "B4_2":
        # Glazunov-Golovanov-Malyshev (1986): Delta(B4^2) = sqrt(sqrt(6) - 3/2)
        # ub < sqrt(sqrt(6) - 3/2) <=> (ub^2 + 3/2)^2 < 6
        lhs = (ub * ub + Fraction(3, 2)) ** 2
        assert lhs < 6, f"B4_2 failed packing check: {lhs} >= 6"
    else:
        raise ValueError(f"Unknown body: {body}")


def verify_certificate_file(cert_path: Path, Q_cos: int = 10**12):
    """Independently verify one JSON certificate file with zero floating-point arithmetic."""
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    body = cert["body"]
    dim = cert["dim"]
    m = cert["m"]
    L = cert["L"]
    N = cert["N"]
    c0_num = cert["c0_num"]
    weights = cert["weights"]

    assert isinstance(m, int) and isinstance(L, int) and isinstance(N, int)
    assert N == m * L and m >= 2 and L >= 2
    assert isinstance(c0_num, int) and c0_num > 0
    H = N // 2 + 1

    # Verify L*Z^d intersects open body Omega only at 0:
    # All four bodies satisfy Omega subset (-1, 1)^d, and L >= 2 ensures every nonzero
    # vector in L*Z^d has infinity-norm >= 2 > 1, hence lies strictly outside Omega.
    assert L >= 2

    C_lo, C_hi = build_exact_cos_table(N, Q_cos)
    seen = set()
    chat0_num = c0_num

    if dim == 2:
        grid = [[0] * H for _ in range(H)]
        grid[0][0] = c0_num
        for entry in weights:
            a, b, v = entry
            assert isinstance(a, int) and isinstance(b, int) and isinstance(v, int)
            assert 0 <= a <= b < H and not (a == 0 and b == 0)
            assert (a, b) not in seen
            seen.add((a, b))
            assert not is_in_open_body(body, (a, b), m), f"Interior point {(a, b)} has nonzero weight!"
            grid[a][b] = v
            grid[b][a] = v
            chat0_num += orbit_size_d4(a, b, N) * v
        min_lo = verify_dft_2d(N, grid, C_lo, C_hi)
    elif dim == 3:
        grid = [[[0] * H for _ in range(H)] for _ in range(H)]
        grid[0][0][0] = c0_num
        for entry in weights:
            a, b, c, v = entry
            assert isinstance(a, int) and isinstance(b, int) and isinstance(c, int) and isinstance(v, int)
            assert 0 <= a <= b <= c < H and not (a == 0 and b == 0 and c == 0)
            assert (a, b, c) not in seen
            seen.add((a, b, c))
            assert not is_in_open_body(body, (a, b, c), m), f"Interior point {(a, b, c)} has nonzero weight!"
            for x, y, z in (
                (a, b, c),
                (a, c, b),
                (b, a, c),
                (b, c, a),
                (c, a, b),
                (c, b, a),
            ):
                grid[x][y][z] = v
            chat0_num += orbit_size_b3(a, b, c, N) * v
        min_lo = verify_dft_3d(N, grid, C_lo, C_hi)
    else:
        raise ValueError(f"Unsupported dim: {dim}")

    assert min_lo >= 0, f"Negative DFT lower bound {min_lo} in {cert_path.name}"
    assert chat0_num > 0
    ub = Fraction((L ** dim) * c0_num, chat0_num)
    assert ub == Fraction(cert["exact_ub_num"], cert["exact_ub_den"])
    verify_beats_packing_exact(body, ub)

    return {
        "name": cert["name"],
        "body": body,
        "dim": dim,
        "m": m,
        "L": L,
        "N": N,
        "nonzero_orbits": len(weights),
        "chat0_num": chat0_num,
        "c0_num": c0_num,
        "ub_exact": ub,
        "min_dft_lo_scaled": min_lo,
    }


def verify_all(cert_dir: Path):
    # First self-audit this verifier file!
    fc, fl, fi = ast_audit(Path(__file__))
    assert (fc, fl, fi) == (0, 0, []), f"AST audit failed: {(fc, fl, fi)}"

    # Verify outer-hull obstruction for P8 at m = 5: 23/25 > sqrt(2) - 1/2
    m5_barrier = Fraction(23, 25)
    assert (2 * m5_barrier + 1) ** 2 > 8

    expected = [
        ("cert_P8_compact_m7L4.json", Fraction(889, 1000)),
        ("cert_P8_record_m12L6.json", Fraction(846, 1000)),
        ("cert_B13_record_m12L3.json", Fraction(17, 100)),
        ("cert_P12_record_m15L6.json", Fraction(841, 1000)),
        ("cert_B4_record_m14L6.json", Fraction(968, 1000)),
    ]
    results = []
    for fname, target_ub in expected:
        res = verify_certificate_file(cert_dir / fname)
        assert res["ub_exact"] <= target_ub, f"{fname}: {res['ub_exact']} > {target_ub}"
        results.append(res)
    return results


def frac_to_decimal_str(f: Fraction, digits: int = 8) -> str:
    """Exact integer decimal formatting with zero floats."""
    scale = 10 ** digits
    scaled = (f.numerator * scale) // f.denominator
    whole = scaled // scale
    rem = scaled % scale
    return f"{whole}.{rem:0{digits}d}"


if __name__ == "__main__":
    cert_dir = Path(__file__).resolve().parent / "certificates"
    results = verify_all(cert_dir)
    print("AST_AUDIT=(0, 0, []) PASS")
    for r in results:
        dec = frac_to_decimal_str(r["ub_exact"], 8)
        print(
            f"[PASS] {r['name']} ({r['body']}, m={r['m']}, L={r['L']}, N={r['N']}, "
            f"orbits={r['nonzero_orbits']}): UB = {r['ub_exact'].numerator}/{r['ub_exact'].denominator} "
            f"(~{dec}), min_dft_lo_scaled={r['min_dft_lo_scaled']} >= 0"
        )
