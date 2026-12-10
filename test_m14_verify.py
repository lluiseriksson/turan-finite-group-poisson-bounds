from fractions import Fraction
from pathlib import Path

import verify_m14_zero_float as v

CERT_DIR = Path(__file__).resolve().parent / "certificates"


def test_ast_zero_float_audit():
    fc, fl, fi = v.ast_audit(Path(v.__file__))
    assert (fc, fl, fi) == (0, 0, [])


def test_p8_compact_and_record():
    r_compact = v.verify_certificate_file(CERT_DIR / "cert_P8_compact_m7L4.json")
    assert r_compact["ub_exact"] < Fraction(889, 1000)
    r_rec = v.verify_certificate_file(CERT_DIR / "cert_P8_record_m12L6.json")
    assert r_rec["ub_exact"] < Fraction(846, 1000)


def test_b13_minkowski_record():
    r = v.verify_certificate_file(CERT_DIR / "cert_B13_record_m12L3.json")
    assert r["ub_exact"] < Fraction(17, 100)
    assert Fraction(17, 100) < Fraction(19, 108)


def test_p12_and_b4_records():
    r12 = v.verify_certificate_file(CERT_DIR / "cert_P12_record_m15L6.json")
    assert r12["ub_exact"] < Fraction(841, 1000)
    r4 = v.verify_certificate_file(CERT_DIR / "cert_B4_record_m14L6.json")
    assert r4["ub_exact"] < Fraction(968, 1000)


def test_outer_hull_m5_obstruction():
    # For P8 on (1/5)Z^2, ceil(5*sqrt(2))/5 = 8/5 -> vol(P8(8/5)/2) = 23/25 > sqrt(2) - 1/2
    assert 7 * 7 < 2 * 5 * 5 < 8 * 8
    vol_half = 1 - Fraction((2 - Fraction(8, 5)) ** 2, 2)
    assert vol_half == Fraction(23, 25)
    assert (2 * vol_half + 1) ** 2 > 8
