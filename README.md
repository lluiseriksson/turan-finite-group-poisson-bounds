# Breaking Reinhardt's (1934) and Minkowski's (1904) Lattice-Packing Bounds for Turán's Extremal Problem on Non-Tiling Convex Bodies

Verification artifact repository for **Exact Finite-Group Poisson Duality** upper bounds on Turán's extremal constant
$$\mathcal{T}(\Omega) = \sup\left\{\int_\Omega f(x)\, dx : f \in C(\mathbb{R}^d) \text{ positive definite},\; \operatorname{supp}(f) \subseteq \overline{\Omega},\; f(0)=1\right\}$$
for four classical centrally symmetric non-tiling convex bodies:

| Convex Body $\Omega$ | $\operatorname{vol}(\Omega/2)$ | Optimal Lattice Packing $\Delta(\Omega)$ | Certified Exact-$\mathbb{Q}$ Upper Bound | Gap Closed |
| :--- | :---: | :---: | :---: | :---: |
| Regular Octagon $P_8 \subset \mathbb{R}^2$ (compact $m=7,L=4$) | $2(\sqrt{2}-1) \approx 0.828427$ | $\sqrt{2}-\tfrac{1}{2} \approx 0.914214$ (Reinhardt 1934) | $26728 / 30085 \approx 0.888416 < 889/1000$ | $30.1\%$ |
| Regular Octagon $P_8 \subset \mathbb{R}^2$ (record $m=12,L=6$) | $2(\sqrt{2}-1) \approx 0.828427$ | $\sqrt{2}-\tfrac{1}{2} \approx 0.914214$ (Reinhardt 1934) | $9000657 / 10640962 \approx 0.845850 < 423/500$ | **$79.69\%$** |
| 3D Regular Octahedron $B_1^3 \subset \mathbb{R}^3$ ($m=12,L=3$) | $1/6 \approx 0.166667$ | $19/108 \approx 0.175926$ (Minkowski 1904) | $6751134 / 39728009 \approx 0.169934 < 17/100$ | **$64.71\%$** |
| Regular Dodecagon $P_{12} \subset \mathbb{R}^2$ ($m=15,L=6$) | $3(2-\sqrt{3}) \approx 0.803848$ | $\sqrt{3}/2 \approx 0.866025$ | $3600288 / 4284515 \approx 0.840302 < 841/1000$ | **$41.37\%$** |
| 2D $\ell_4$-Ball $B_4^2 \subset \mathbb{R}^2$ ($m=14,L=6$) | $\Gamma(5/4)^2/\Gamma(3/2) \approx 0.927037$ | $\sqrt{\sqrt{6}-3/2} \approx 0.974418$ | $12000924 / 12408145 \approx 0.967181 < 121/125$ | **$15.27\%$** |

## Verification Layers

1. **Zero-Float Exact-$\mathbb{Q}$ Python Verifier (`verify_m14_zero_float.py`, `test_m14_verify.py`):**
   - AST-audited (`ast_audit == (0, 0, [])`): zero `float` calls, zero float literals, zero numerical/floating-point imports.
   - Uses exact Machin $\pi$ enclosures, alternating Taylor cosine enclosures, exact integer exterior membership tests, and exact separable integer interval DFT transforms across all five JSON certificates in `certificates/`.
   - Run: `python verify_m14_zero_float.py && pytest -v -W error test_m14_verify.py`.

2. **Standalone Pure-`Init` Lean 4.36.0 Formalization (`TuranPoissonDual.lean`, `CompactP8Cert.lean`, `AuditAxioms.lean`):**
   - Zero Mathlib imports, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler` (30 theorems; 20 axiom-free).
   - `CompactP8Cert.lean` verifies inside the Lean 4.36.0 kernel all 96 exterior orbits, spatial grid symmetry, orbit sum `180510`, 12-term cosine Taylor enclosures for $\cos(2\pi k/28)$, strict positivity of all 120 separable interval DFT orbits on $\mathbb{Z}_{28}^2$, and Reinhardt dominance `26728/30085 < sqrt(2) - 1/2`.
   - Run: `lean -o TuranPoissonDual.olean TuranPoissonDual.lean && lean -o CompactP8Cert.olean CompactP8Cert.lean && LEAN_PATH=. lean AuditAxioms.lean`.

3. **Certificate Generator & Figures:**
   - `export_m14_certificates.py`: LP solver (HiGHS) + rational rounding + exact origin stabilization.
   - `make_figures_m14.py`: reproduces `figures/fig1_turan_poisson_geometry.pdf` and `figures/fig2_packing_gap_collapse.pdf`.
