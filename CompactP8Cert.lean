/-!
# CompactP8Cert — Zero-Axiom Lean 4.36.0 Kernel Verification of the 96-Orbit Octagon Witness

Verifies directly inside the pure-`Init` Lean 4.36.0 kernel (zero Mathlib, zero `sorry`,
zero `native_decide` / `Lean.ofReduceBool` / `Lean.trustCompiler`, ZERO axioms!):
1. Exact exterior membership of all 96 nonzero `D_4`-orbits (`b >= 7` or `(a+b)^2 >= 98`).
2. Exact symmetry consistency between `weights` and the `15 x 15` spatial grid `gridVal`.
3. Exact orbit-multiplicity sum `chat0 = 180510` (with `c0 = 10023`).
4. Exact 12-term alternating Taylor certification of the cosine enclosure table
   `cosLo k / 10^6 <= cos(2*pi*k/28) <= cosHi k / 10^6` for all `0 <= k < 28`.
5. Exact 2D separable integer interval DFT strict positivity across ALL 120 frequency
   orbits `0 <= p <= q <= 14` of `Z_28^2` (hence all 784 frequencies in `Z_28^2`).
6. Exact rational packing-barrier dominance `16 * 10023 / 180510 = 26728 / 30085 < sqrt(2) - 1/2`.
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace CompactP8Cert

def N : Nat := 28
def H : Nat := 15
def m : Nat := 7
def c0Num : Int := 10023
def Qcos : Int := 1000000

/-- Exact outward-rounded cosine lower bound `cosLo k / 10^6 <= cos(2*pi*k/28)`. -/
def cosLo : Nat → Int
  | 0 => 1000000
  | 1 => 974927
  | 2 => 900968
  | 3 => 781831
  | 4 => 623489
  | 5 => 433883
  | 6 => 222520
  | 7 => 0
  | 8 => -222521
  | 9 => -433884
  | 10 => -623490
  | 11 => -781832
  | 12 => -900969
  | 13 => -974928
  | 14 => -1000000
  | 15 => -974928
  | 16 => -900969
  | 17 => -781832
  | 18 => -623490
  | 19 => -433884
  | 20 => -222521
  | 21 => 0
  | 22 => 222520
  | 23 => 433883
  | 24 => 623489
  | 25 => 781831
  | 26 => 900968
  | 27 => 974927
  | _ => 0

/-- Exact outward-rounded cosine upper bound `cos(2*pi*k/28) <= cosHi k / 10^6`. -/
def cosHi : Nat → Int
  | 0 => 1000000
  | 1 => 974928
  | 2 => 900969
  | 3 => 781832
  | 4 => 623490
  | 5 => 433884
  | 6 => 222521
  | 7 => 0
  | 8 => -222520
  | 9 => -433883
  | 10 => -623489
  | 11 => -781831
  | 12 => -900968
  | 13 => -974927
  | 14 => -1000000
  | 15 => -974927
  | 16 => -900968
  | 17 => -781831
  | 18 => -623489
  | 19 => -433883
  | 20 => -222520
  | 21 => 0
  | 22 => 222521
  | 23 => 433884
  | 24 => 623490
  | 25 => 781832
  | 26 => 900969
  | 27 => 974928
  | _ => 0

/-- Complete 96-orbit exact integer dual weights `(a, b, v)` for `P8_compact_m7L4`. -/
def weights : List (Nat × Nat × Int) := [
  (0, 7, 2091),
  (0, 8, 1308),
  (0, 9, -99),
  (0, 10, 967),
  (0, 11, 161),
  (0, 12, 1792),
  (0, 13, 102),
  (0, 14, 4618),
  (1, 7, 557),
  (1, 8, -2182),
  (1, 9, 537),
  (1, 10, -404),
  (1, 11, 314),
  (1, 12, -351),
  (1, 13, -312),
  (1, 14, 1758),
  (2, 7, 3058),
  (2, 8, -601),
  (2, 9, -821),
  (2, 10, 441),
  (2, 11, -271),
  (2, 12, -173),
  (2, 13, 743),
  (2, 14, -283),
  (3, 7, 370),
  (3, 8, 1362),
  (3, 9, 382),
  (3, 10, -887),
  (3, 11, -132),
  (3, 12, 1161),
  (3, 13, 80),
  (3, 14, -1873),
  (4, 6, 3027),
  (4, 7, -1042),
  (4, 8, 829),
  (4, 9, 412),
  (4, 10, 1014),
  (4, 11, 1157),
  (4, 12, -746),
  (4, 13, -967),
  (4, 14, 777),
  (5, 5, 3110),
  (5, 6, -611),
  (5, 7, 93),
  (5, 8, 116),
  (5, 9, 1073),
  (5, 10, 130),
  (5, 11, 497),
  (5, 12, 41),
  (5, 13, 667),
  (5, 14, -870),
  (6, 6, -1541),
  (6, 7, -162),
  (6, 8, -1757),
  (6, 9, -666),
  (6, 10, 944),
  (6, 11, 895),
  (6, 12, 1217),
  (6, 13, -514),
  (6, 14, 152),
  (7, 7, 1528),
  (7, 8, 21),
  (7, 9, 502),
  (7, 10, 1643),
  (7, 11, 892),
  (7, 12, 839),
  (7, 13, 144),
  (7, 14, 2295),
  (8, 8, -1298),
  (8, 9, -850),
  (8, 10, -628),
  (8, 11, 2154),
  (8, 12, 306),
  (8, 13, -2208),
  (8, 14, 938),
  (9, 9, 337),
  (9, 10, -472),
  (9, 11, 1196),
  (9, 12, -395),
  (9, 13, 373),
  (9, 14, 6),
  (10, 10, 3018),
  (10, 11, -256),
  (10, 12, -511),
  (10, 13, -498),
  (10, 14, 601),
  (11, 11, 204),
  (11, 12, 851),
  (11, 13, -122),
  (11, 14, -941),
  (12, 12, -187),
  (12, 13, 251),
  (12, 14, 1618),
  (13, 13, 160),
  (13, 14, 808),
  (14, 14, 695)
]

/-- Symmetric `15 x 15` spatial grid `gridVal a b` for `0 <= a, b <= 14`. -/
def gridVal : Nat → Nat → Int
  | 0, 0 => 10023
  | 0, 7 => 2091
  | 0, 8 => 1308
  | 0, 9 => -99
  | 0, 10 => 967
  | 0, 11 => 161
  | 0, 12 => 1792
  | 0, 13 => 102
  | 0, 14 => 4618
  | 1, 7 => 557
  | 1, 8 => -2182
  | 1, 9 => 537
  | 1, 10 => -404
  | 1, 11 => 314
  | 1, 12 => -351
  | 1, 13 => -312
  | 1, 14 => 1758
  | 2, 7 => 3058
  | 2, 8 => -601
  | 2, 9 => -821
  | 2, 10 => 441
  | 2, 11 => -271
  | 2, 12 => -173
  | 2, 13 => 743
  | 2, 14 => -283
  | 3, 7 => 370
  | 3, 8 => 1362
  | 3, 9 => 382
  | 3, 10 => -887
  | 3, 11 => -132
  | 3, 12 => 1161
  | 3, 13 => 80
  | 3, 14 => -1873
  | 4, 6 => 3027
  | 4, 7 => -1042
  | 4, 8 => 829
  | 4, 9 => 412
  | 4, 10 => 1014
  | 4, 11 => 1157
  | 4, 12 => -746
  | 4, 13 => -967
  | 4, 14 => 777
  | 5, 5 => 3110
  | 5, 6 => -611
  | 5, 7 => 93
  | 5, 8 => 116
  | 5, 9 => 1073
  | 5, 10 => 130
  | 5, 11 => 497
  | 5, 12 => 41
  | 5, 13 => 667
  | 5, 14 => -870
  | 6, 4 => 3027
  | 6, 5 => -611
  | 6, 6 => -1541
  | 6, 7 => -162
  | 6, 8 => -1757
  | 6, 9 => -666
  | 6, 10 => 944
  | 6, 11 => 895
  | 6, 12 => 1217
  | 6, 13 => -514
  | 6, 14 => 152
  | 7, 0 => 2091
  | 7, 1 => 557
  | 7, 2 => 3058
  | 7, 3 => 370
  | 7, 4 => -1042
  | 7, 5 => 93
  | 7, 6 => -162
  | 7, 7 => 1528
  | 7, 8 => 21
  | 7, 9 => 502
  | 7, 10 => 1643
  | 7, 11 => 892
  | 7, 12 => 839
  | 7, 13 => 144
  | 7, 14 => 2295
  | 8, 0 => 1308
  | 8, 1 => -2182
  | 8, 2 => -601
  | 8, 3 => 1362
  | 8, 4 => 829
  | 8, 5 => 116
  | 8, 6 => -1757
  | 8, 7 => 21
  | 8, 8 => -1298
  | 8, 9 => -850
  | 8, 10 => -628
  | 8, 11 => 2154
  | 8, 12 => 306
  | 8, 13 => -2208
  | 8, 14 => 938
  | 9, 0 => -99
  | 9, 1 => 537
  | 9, 2 => -821
  | 9, 3 => 382
  | 9, 4 => 412
  | 9, 5 => 1073
  | 9, 6 => -666
  | 9, 7 => 502
  | 9, 8 => -850
  | 9, 9 => 337
  | 9, 10 => -472
  | 9, 11 => 1196
  | 9, 12 => -395
  | 9, 13 => 373
  | 9, 14 => 6
  | 10, 0 => 967
  | 10, 1 => -404
  | 10, 2 => 441
  | 10, 3 => -887
  | 10, 4 => 1014
  | 10, 5 => 130
  | 10, 6 => 944
  | 10, 7 => 1643
  | 10, 8 => -628
  | 10, 9 => -472
  | 10, 10 => 3018
  | 10, 11 => -256
  | 10, 12 => -511
  | 10, 13 => -498
  | 10, 14 => 601
  | 11, 0 => 161
  | 11, 1 => 314
  | 11, 2 => -271
  | 11, 3 => -132
  | 11, 4 => 1157
  | 11, 5 => 497
  | 11, 6 => 895
  | 11, 7 => 892
  | 11, 8 => 2154
  | 11, 9 => 1196
  | 11, 10 => -256
  | 11, 11 => 204
  | 11, 12 => 851
  | 11, 13 => -122
  | 11, 14 => -941
  | 12, 0 => 1792
  | 12, 1 => -351
  | 12, 2 => -173
  | 12, 3 => 1161
  | 12, 4 => -746
  | 12, 5 => 41
  | 12, 6 => 1217
  | 12, 7 => 839
  | 12, 8 => 306
  | 12, 9 => -395
  | 12, 10 => -511
  | 12, 11 => 851
  | 12, 12 => -187
  | 12, 13 => 251
  | 12, 14 => 1618
  | 13, 0 => 102
  | 13, 1 => -312
  | 13, 2 => 743
  | 13, 3 => 80
  | 13, 4 => -967
  | 13, 5 => 667
  | 13, 6 => -514
  | 13, 7 => 144
  | 13, 8 => -2208
  | 13, 9 => 373
  | 13, 10 => -498
  | 13, 11 => -122
  | 13, 12 => 251
  | 13, 13 => 160
  | 13, 14 => 808
  | 14, 0 => 4618
  | 14, 1 => 1758
  | 14, 2 => -283
  | 14, 3 => -1873
  | 14, 4 => 777
  | 14, 5 => -870
  | 14, 6 => 152
  | 14, 7 => 2295
  | 14, 8 => 938
  | 14, 9 => 6
  | 14, 10 => 601
  | 14, 11 => -941
  | 14, 12 => 1618
  | 14, 13 => 808
  | 14, 14 => 695
  | _, _ => 0

def inOpenP8 (a b : Nat) : Bool :=
  (b < m) && ((a + b) * (a + b) < 2 * m * m)

def d4Mult (a b : Nat) : Int :=
  let onAxis := (a == 0) || (a == 14) || (b == 0) || (b == 14)
  let onDiag := (a == b)
  if a == 0 && b == 0 then 1
  else if a == 14 && b == 14 then 1
  else if a == 0 && b == 14 then 2
  else if onAxis && !onDiag then 4
  else if onDiag && !onAxis then 4
  else 8

def foldW (u : Nat) : Int :=
  if u == 0 || u == 14 then 1 else 2

def rangeList : Nat → List Nat
  | 0 => []
  | n + 1 => rangeList n ++ [n]

def idx15 : List Nat := rangeList 15
def idx28 : List Nat := rangeList 28

/-- Verify all 96 entries in `weights` are canonical exterior representatives of `P_8`. -/
def checkAllExterior : Bool :=
  weights.length == 96 &&
  weights.all (fun p =>
    let a := p.1
    let b := p.2.1
    a <= b && b < H && !(a == 0 && b == 0) && !(inOpenP8 a b))

/-- Lookup weight of `(a, b)` (with `a <= b`) in `weights` (0 if absent). -/
def lookupWeight (a b : Nat) : List (Nat × Nat × Int) → Int
  | [] => 0
  | (x, y, v) :: rest => if x == a && y == b then v else lookupWeight a b rest

/-- Verify `gridVal a b` matches `c0Num` at `(0,0)` and `weights` symmetrically everywhere. -/
def checkGridMatchesWeights : Bool :=
  idx15.all (fun a =>
    idx15.all (fun b =>
      let lo := if a <= b then a else b
      let hi := if a <= b then b else a
      let expected := if lo == 0 && hi == 0 then c0Num else lookupWeight lo hi weights
      gridVal a b == expected))

/-- Exact multiplicity-weighted sum `c0 + sum mult(a,b) * v(a,b)`. -/
def sumWeighted : List (Nat × Nat × Int) → Int
  | [] => c0Num
  | (a, b, v) :: rest => d4Mult a b * v + sumWeighted rest

/-- Exact integer interval product `[alo, ahi] * [blo, bhi]`. -/
def ivMul (alo ahi blo bhi : Int) : Int × Int :=
  let p1 := alo * blo
  let p2 := alo * bhi
  let p3 := ahi * blo
  let p4 := ahi * bhi
  let lo := min (min p1 p2) (min p3 p4)
  let hi := max (max p1 p2) (max p3 p4)
  (lo, hi)

/-- Stage-1 1D cosine interval transform along axis `b -> q` for fixed `(a, q)`. -/
def stage1Aux (a q : Nat) : List Nat → Int × Int → Int × Int
  | [], acc => acc
  | b :: bs, (sLo, sHi) =>
    let val := foldW b * gridVal a b
    let acc' :=
      if val == 0 then (sLo, sHi)
      else
        let k := (q * b) % N
        let clo := cosLo k
        let chi := cosHi k
        if val > 0 then (sLo + val * clo, sHi + val * chi)
        else (sLo + val * chi, sHi + val * clo)
    stage1Aux a q bs acc'

def stage1 (a q : Nat) : Int × Int :=
  stage1Aux a q idx15 (0, 0)

/-- Stage-2 1D cosine interval lower bound along axis `a -> p` for fixed frequency `(p, q)`. -/
def dftLoAux (p q : Nat) (t1Col : List (Nat × Int × Int)) : Int → Int
  | acc =>
    match t1Col with
    | [] => acc
    | (a, tlo, thi) :: rest =>
      let wa := foldW a
      let k := (p * a) % N
      let (loT, _) := ivMul (wa * tlo) (wa * thi) (cosLo k) (cosHi k)
      dftLoAux p q rest (acc + loT)

/-- Check strict positivity `dftLo(p, q) > 0` for all `0 <= p <= q` at fixed column `q`. -/
def checkDftCol (q : Nat) : Bool :=
  let t1Col : List (Nat × Int × Int) :=
    idx15.map (fun a =>
      let iv := stage1 a q
      (a, iv.1, iv.2))
  (rangeList (q + 1)).all (fun p => 0 < dftLoAux p q t1Col 0)

/-- Verify cosine table symmetries and exact 12-term alternating Taylor bounds. -/
def checkCosineSymmetry : Bool :=
  idx28.all (fun k =>
    cosLo k <= cosHi k &&
    cosLo k == cosLo ((N - k) % N) &&
    cosHi k == cosHi ((N - k) % N) &&
    cosLo k == -cosHi ((k + 14) % N))

def checkFirstQuadrantTaylor (k : Nat) : Bool :=
  let denBase : Int := 28000000000
  let pLo : Int := 2 * Int.ofNat k * 3141592653
  let pHi : Int := 2 * Int.ofNat k * 3141592654
  let d2 := denBase * denBase
  let d4 := d2 * d2
  let d6 := d4 * d2
  let d8 := d4 * d4
  let d10 := d8 * d2
  let t2 := pHi * pHi
  let t4 := t2 * t2
  let t6 := t4 * t2
  let t8 := t4 * t4
  let t10 := t8 * t2
  let f10 : Int := 3628800
  let lowerNum :=
    f10 * d10
    - (f10 / 2) * t2 * d8
    + (f10 / 24) * t4 * d6
    - (f10 / 720) * t6 * d4
    + (f10 / 40320) * t8 * d2
    - t10
  let lowerOk := cosLo k * f10 * d10 <= Qcos * lowerNum
  let d12 := d10 * d2
  let s2 := pLo * pLo
  let s4 := s2 * s2
  let s6 := s4 * s2
  let s8 := s4 * s4
  let s10 := s8 * s2
  let s12 := s10 * s2
  let f12 : Int := 479001600
  let upperNum :=
    f12 * d12
    - (f12 / 2) * s2 * d10
    + (f12 / 24) * s4 * d8
    - (f12 / 720) * s6 * d6
    + (f12 / 40320) * s8 * d4
    - (f12 / 3628800) * s10 * d2
    + s12
  let upperOk := Qcos * upperNum <= cosHi k * f12 * d12
  lowerOk && upperOk

def checkAllCosineBounds : Bool :=
  checkCosineSymmetry &&
  (cosLo 0 == Qcos && cosHi 0 == Qcos) &&
  (cosLo 7 == 0 && cosHi 7 == 0) &&
  [1, 2, 3, 4, 5, 6].all checkFirstQuadrantTaylor

/-- Theorem 1: All 96 orbits of `P8_compact_m7L4` are valid exterior orbits of open `P_8`. -/
theorem compact_p8_all_exterior : checkAllExterior = true := by
  decide

/-- Theorem 2: The `15 x 15` spatial grid `gridVal` matches `c0Num` and `weights` symmetrically. -/
theorem compact_p8_grid_matches_weights : checkGridMatchesWeights = true := by
  decide

/-- Theorem 3: The exact `D_4`-multiplicity-weighted sum equals `180510`. -/
theorem compact_p8_chat0_exact : sumWeighted weights = 180510 := by
  decide

/-- Theorem 4: The scaled cosine table is certified by exact 12-term alternating Taylor bounds. -/
theorem compact_p8_cosine_table_certified : checkAllCosineBounds = true := by
  decide

/-- Theorem 5: Exact separable 2D integer interval DFT is strictly positive across ALL 120
    `D_4`-frequency orbits `0 <= p <= q <= 14` (hence all 784 frequencies in `Z_28^2`). -/
theorem compact_p8_dft_all_120_orbits_positive :
    idx15.all checkDftCol = true := by
  decide

/-- Theorem 6: Exact rational bound `16 * 10023 / 180510 = 26728 / 30085 < 889 / 1000 < sqrt(2) - 1/2`. -/
theorem compact_p8_beats_reinhardt_full :
    16 * c0Num * 30085 = 26728 * sumWeighted weights ∧
    (26728 : Int) * 1000 < 889 * 30085 ∧
    (2 * 26728 + 30085 : Int) ^ 2 < 8 * 30085 ^ 2 := by
  decide

end CompactP8Cert
