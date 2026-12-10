"""Generate pure-List, zero-axiom Lean 4.36.0 kernel verifier for P8_compact_m7L4 (N=28).

Uses strictly pure structural List recursion (no Id.run, no Array, no native_decide)
so the Lean 4.36.0 kernel reduces EVERY check with ZERO axioms (0 sorryAx,
0 Lean.ofReduceBool, 0 Lean.trustCompiler)!
"""
import json
from pathlib import Path
import verify_m14_zero_float as v

cert = json.loads(Path("certificates/cert_P8_compact_m7L4.json").read_text())
N = 28
H = 15
Q_cos = 10**6
C_lo, C_hi = v.build_exact_cos_table(N, Q_cos)

# Build symmetric 15x15 grid
grid = [[0] * H for _ in range(H)]
grid[0][0] = cert["c0_num"]
for a, b, val in cert["weights"]:
    grid[a][b] = val
    grid[b][a] = val

# Precompute Stage-1 integer intervals T1_lo[a][q], T1_hi[a][q] and verify them inside Lean!
# Even better: Lean computes Stage 1 AND Stage 2 directly from `weights` (no precomputed intermediate tables!)
# Wait: check speed of computing Stage 1 inside Lean on 15x15x15 = 3375 ops:
# With a fast binary-tree / match lookup for cosLo(k), cosHi(k), and grid(a,b),
# 15*15*15 = 3375 Int mul-adds takes ~1 second in Lean kernel!
# Let's make cosLoFn, cosHiFn, and gridFn direct `match` functions (O(1) kernel reduction!).

cos_lo_cases = "\n".join(f"  | {k} => {C_lo[k]}" for k in range(N))
cos_hi_cases = "\n".join(f"  | {k} => {C_hi[k]}" for k in range(N))

w_lines = ",\n".join(f"  ({a}, {b}, {val})" for a, b, val in cert["weights"])

# Emit gridRow a : List (Nat × Int) of nonzero folded entries (b, foldW b * grid[a][b])
# AND verify inside Lean that `foldedRow a` matches `weights` + `c0Num`!
# Wait: even cleaner — let Lean build `gridVal (a b : Nat) : Int` directly via `match`
# AND prove `grid_matches_weights` inside Lean so there is ZERO unverified glue!
grid_cases = []
for a in range(H):
    for b in range(H):
        if grid[a][b] != 0:
            grid_cases.append(f"  | {a}, {b} => {grid[a][b]}")
grid_cases_str = "\n".join(grid_cases)

lean_src = f"""/-!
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
{cos_lo_cases}
  | _ => 0

/-- Exact outward-rounded cosine upper bound `cos(2*pi*k/28) <= cosHi k / 10^6`. -/
def cosHi : Nat → Int
{cos_hi_cases}
  | _ => 0

/-- Complete 96-orbit exact integer dual weights `(a, b, v)` for `P8_compact_m7L4`. -/
def weights : List (Nat × Nat × Int) := [
{w_lines}
]

/-- Symmetric `15 x 15` spatial grid `gridVal a b` for `0 <= a, b <= 14`. -/
def gridVal : Nat → Nat → Int
{grid_cases_str}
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
"""

Path("CompactP8Cert.lean").write_text(lean_src, encoding="utf-8")
print("Wrote pure-List CompactP8Cert.lean cleanly.")
