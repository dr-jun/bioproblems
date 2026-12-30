import Mathlib

/-!
# On the Existence of Hopf Bifurcations in the Sequential and Distributive Double Phosphorylation Cycle

Formal specification for Carsten Conradi, Elisenda Feliu, and Maya Mincheva (2020),
*Mathematical Biosciences and Engineering* 17(1):494-513 (DOI:10.3934/mbe.2020027),
`arXiv:1905.08129` (`q-bio.MN, math.AG`).

Anchors directly to `2site_hopf_2intermediates-revision_final_unmarked.tex`:
- Section 3.1 (`def:hurwitz` L402-L415, `prop:yang` L437-L458, `thm:hopf` L463-L485):
  Hurwitz matrices, degree-4 purely-imaginary-root criterion, and Definition 1 L415 erratum
  (printed `H_s = a_s H_{s-1}` missing `\det`, corrected to `\det H_s = a_s \det H_{s-1}`).
- Section 3.2 (`prop:correspondence` L572-L610, Remark 7 / rate-scaling L877-L905):
  Stoichiometric Network Analysis convex parameterization `J(h, \lambda) = N diag(E \lambda) Y^T diag(h)`.
- Section 4 & Sections 5.1-5.4 (`\mathcal{N}_1`-`\mathcal{N}_4`, L715-L760, L945-L1185):
  Stoichiometric matrices `N_1`-`N_4`, kinetic order matrices `Y_1`-`Y_4`, flux-cone generators
  `E_1`-`E_4`, three conserved totals (`K_tot, F_tot, S_tot`), printed convex Jacobians `J_1`-`J_4`,
  and exact unimodular `7 x 7 -> 4 x 4` block-triangular characteristic-polynomial reductions.
- Section 5.1 (`prop:analysis`(i) L917-L922, `lem:no-hopf-N1` L991-L1044, `thm:main` L939-L952):
  Exact `a_4 = \lambda^2 c_0` factorization, Maple substitution root `z_1` (L1030-L1035),
  sign-indefiniteness witnesses for `a_4` and `\det H_3`, and global proof `a_4 >= 0 -> \det H_3 > 0`.
- Sections 5.2-5.4 (`prop:analysis`(ii)-(iii) L923-L934, `thm:main` L939-L952):
  Unconditional strict positivity `\det H_1, \det H_2, \det H_3 > 0` for `\mathcal{N}_2, \mathcal{N}_3, \mathcal{N}_4`,
  `a_4` sign classification (multistationary sign change in `\mathcal{N}_2, \mathcal{N}_3`; strict positivity in `\mathcal{N}_4`).
- Section 6 (`\mathcal{N}_f`, L1190-L1264):
  Refutation and repair of the published `E_f^T` erratum (L1206-L1212: deleted backward reactions
  `\kappa_5, \kappa_8` erroneously set to `1` instead of `0`, breaking both `N_full E_f = 0` and
  the `J_f` formula) and exact refutation of the Errami et al. candidate Hopf point (`a_6 < 0`,
  forcing a strictly positive real eigenvalue).
-/

namespace BioProblems.DoublePhosphorylationHopf

/-! ### 1. Hurwitz Matrices and Degree-4 Characteristic Polynomial (L402-L485) -/

/-- 3x3 Hurwitz matrix H_3 of monic degree-4 polynomial z^4 + a1 z^3 + a2 z^2 + a3 z + a4 (L405-L415). -/
def hurwitzMat3 (a1 a2 a3 a4 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a1, 1, 0;
     a3, a2, a1;
     0, a4, a3]

/-- 4x4 Hurwitz matrix H_4 of monic degree-4 polynomial z^4 + a1 z^3 + a2 z^2 + a3 z + a4 (L405-L415). -/
def hurwitzMat4 (a1 a2 a3 a4 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a1, 1, 0, 0;
     a3, a2, a1, 1;
     0, a4, a3, a2;
     0, 0, 0, a4]

/-- 5x5 Hurwitz matrix H_5 of monic degree-6 polynomial z^6 + a1 z^5 + ... + a6 (L405-L415, Sec. 6). -/
def hurwitzMat5 (a1 a2 a3 a4 a5 a6 : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![a1, 1, 0, 0, 0;
     a3, a2, a1, 1, 0;
     a5, a4, a3, a2, a1;
     0, a6, a5, a4, a3;
     0, 0, 0, a6, a5]

/-- 6x6 Hurwitz matrix H_6 of monic degree-6 polynomial z^6 + a1 z^5 + ... + a6 (L405-L415, Sec. 6). -/
def hurwitzMat6 (a1 a2 a3 a4 a5 a6 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![a1, 1, 0, 0, 0, 0;
     a3, a2, a1, 1, 0, 0;
     a5, a4, a3, a2, a1, 1;
     0, a6, a5, a4, a3, a2;
     0, 0, 0, a6, a5, a4;
     0, 0, 0, 0, 0, a6]

/-- Explicit principal Hurwitz determinants for monic degree-4 polynomials (L405-L415). -/
def hurwitzDet1 (a1 : ℝ) : ℝ := a1
def hurwitzDet2 (a1 a2 a3 : ℝ) : ℝ := a1 * a2 - a3
def hurwitzDet3 (a1 a2 a3 a4 : ℝ) : ℝ := a1 * a2 * a3 - a3 ^ 2 - a1 ^ 2 * a4
def hurwitzDet4 (a1 a2 a3 a4 : ℝ) : ℝ := a4 * hurwitzDet3 a1 a2 a3 a4

/-- Monic degree-4 characteristic polynomial over ℂ and ℝ. -/
def monicQuarticC (a1 a2 a3 a4 : ℝ) (z : ℂ) : ℂ :=
  z ^ 4 + (a1 : ℂ) * z ^ 3 + (a2 : ℂ) * z ^ 2 + (a3 : ℂ) * z + (a4 : ℂ)

def monicQuarticR (a1 a2 a3 a4 x : ℝ) : ℝ :=
  x ^ 4 + a1 * x ^ 3 + a2 * x ^ 2 + a3 * x + a4

/-! ### 2. Mass-Action Kinetics and Convex Parameterization (L241-L275, L572-L610) -/

/-- Mass-action monomial vector ψ_j(x) = ∏_i x_i^{Y_{ij}} (L261-L270). -/
def monomialVec {n r : ℕ} (Y : Matrix (Fin n) (Fin r) ℕ) (x : Fin n → ℝ) (j : Fin r) : ℝ :=
  ∏ i : Fin n, (x i) ^ (Y i j)

/-- Mass-action reaction rate vector v_j(κ, x) = κ_j ψ_j(x) (L241-L246). -/
def massActionRate {n r : ℕ} (Y : Matrix (Fin n) (Fin r) ℕ)
    (kappa : Fin r → ℝ) (x : Fin n → ℝ) (j : Fin r) : ℝ :=
  kappa j * monomialVec Y x j

/-- Convex-parameter Jacobian J(h, λ) = N diag(E λ) Y^T diag(h) (eq. (6), L580-L584). -/
def convexJacobian {n r l : ℕ} (N : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℕ)
    (E : Matrix (Fin r) (Fin l) ℝ) (h : Fin n → ℝ) (lam : Fin l → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  N * Matrix.diagonal (E.mulVec lam) * Matrix.transpose (Y.map (Nat.cast : ℕ → ℝ)) * Matrix.diagonal h

/-- Mass-action steady-state Jacobian J(κ, x*) = N diag(v(κ, x*)) Y^T diag(1/x*) (L572-L577). -/
noncomputable def massActionJacobian {n r : ℕ} (N : Matrix (Fin n) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin r) ℕ) (kappa : Fin r → ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  N * Matrix.diagonal (massActionRate Y kappa x) *
    Matrix.transpose (Y.map (Nat.cast : ℕ → ℝ)) * Matrix.diagonal (fun i => (x i)⁻¹)

/-! ### 3. Networks N_1, N_2, N_3, N_4: Stoichiometry, Conservation, Jacobians (L945-L1185) -/

/-- Conservation-law matrix W124 (total K, total F, total S) for N_1, N_2, N_4 (Remark 7, L880). -/
def W124 : Matrix (Fin 3) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 0, 1;
     0, 0, 1, 1, 1, 1, 1]

/-- Conservation-law matrix W3 (total K, free F, total S) for N_3 (Remark 7, L880, Sec. 5.3). -/
def W3 : Matrix (Fin 3) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, 1, 1;
     0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 1, 1, 1]

/-- Unimodular basis change Q124 (top 3 rows = W124) and exact inverse P124 for N_1, N_2, N_4. -/
def Q124 : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 0, 1;
     0, 0, 1, 1, 1, 1, 1;
     0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1]

def P124 : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, -1, 0;
     0, 1, 0, 0, 0, 0, -1;
     0, 0, 1, -1, -1, -1, -1;
     0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1]

/-- Unimodular basis change Q3 (top 3 rows = W3) and exact inverse P3 for N_3. -/
def Q3 : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, 1, 1;
     0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 1, 1, 1;
     0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1]

def P3 : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, -1, -1;
     0, 1, 0, 0, 0, 0, 0;
     0, 0, 1, -1, -1, -1, -1;
     0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1]

/-- Network N_1 (complexes KS_0, FS_2; Section 5.1, L945-L984). -/
def N1 : Matrix (Fin 7) (Fin 6) ℝ :=
  !![-1, 1, 0, 0, 0, 0;
     0, 0, 0, -1, 1, 0;
     -1, 0, 0, 0, 0, 1;
     0, 1, -1, 0, 1, -1;
     0, 0, 1, -1, 0, 0;
     1, -1, 0, 0, 0, 0;
     0, 0, 0, 1, -1, 0]

def Y1 : Matrix (Fin 7) (Fin 6) ℕ :=
  !![1, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 0, 1;
     1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 1;
     0, 0, 0, 1, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0]

def E1 : Matrix (Fin 6) (Fin 2) ℝ :=
  !![1, 0; 1, 0; 0, 1; 0, 1; 0, 1; 1, 0]

def J1Printed (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![-h1, 0, -h3, 0, 0, h6, 0;
     0, -h2 * lam, 0, 0, -h5 * lam, 0, h7 * lam;
     -h1, h2, -h3, h4, 0, 0, 0;
     -h1 * lam, -h2, 0, h4 * (-1 - lam), 0, h6, h7 * lam;
     h1 * lam, -h2 * lam, 0, h4 * lam, -h5 * lam, 0, 0;
     h1, 0, h3, 0, 0, -h6, 0;
     0, h2 * lam, 0, 0, h5 * lam, 0, -h7 * lam]

def J1Red (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-h4 * lam - h4, 0, h1 * lam + h6, h2 + h7 * lam;
     h4 * lam, -h5 * lam, -h1 * lam, h2 * lam;
     -h3, -h3, -h1 - h3 - h6, -h3;
     0, h5 * lam, 0, -h2 * lam - h7 * lam]

/-- Network N_2 (complexes KS_0, FS_1; Section 5.2, L1052-L1088). -/
def N2 : Matrix (Fin 7) (Fin 6) ℝ :=
  !![-1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 1;
     -1, 0, 0, 0, 0, 1;
     0, 1, -1, 1, -1, 0;
     0, 0, 1, -1, 0, 0;
     1, -1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, -1]

def Y2 : Matrix (Fin 7) (Fin 6) ℕ :=
  !![1, 0, 1, 0, 0, 0;
     0, 0, 0, 1, 1, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 1, 0;
     0, 0, 0, 1, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1]

def E2 : Matrix (Fin 6) (Fin 2) ℝ :=
  !![1, 0; 1, 0; 0, 1; 0, 1; 1, 0; 1, 0]

def J2Printed (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![-h1, 0, -h3, 0, 0, h6, 0;
     0, -h2, 0, -h4, 0, 0, h7;
     -h1, 0, -h3, 0, 0, 0, h7;
     -h1 * lam, h2 * (-1 + lam), 0, h4 * (-1 - lam), h5 * lam, h6, 0;
     h1 * lam, -h2 * lam, 0, h4 * lam, -h5 * lam, 0, 0;
     h1, 0, h3, 0, 0, -h6, 0;
     0, h2, 0, h4, 0, 0, -h7]

def J2Red (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-h4 * lam - h4, h5 * lam, h1 * lam + h6, -h2 * lam + h2;
     h4 * lam, -h5 * lam, -h1 * lam, h2 * lam;
     -h3, -h3, -h1 - h3 - h6, -h3;
     h4, 0, 0, -h2 - h7]

/-- Network N_3 (complexes KS_0, KS_1; Section 5.3, L1098-L1134). -/
def N3 : Matrix (Fin 7) (Fin 6) ℝ :=
  !![-1, 1, -1, 1, 0, 0;
     0, 0, 0, 0, 0, 0;
     -1, 0, 0, 0, 0, 1;
     0, 1, -1, 0, 1, -1;
     0, 0, 0, 1, -1, 0;
     1, -1, 0, 0, 0, 0;
     0, 0, 1, -1, 0, 0]

def Y3 : Matrix (Fin 7) (Fin 6) ℕ :=
  !![1, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 1;
     1, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 1;
     0, 0, 0, 0, 1, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0]

def E3 : Matrix (Fin 6) (Fin 2) ℝ :=
  !![1, 0; 1, 0; 0, 1; 0, 1; 0, 1; 1, 0]

def J3Printed (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![h1 * (-1 - lam), 0, -h3, -h4 * lam, 0, h6, h7 * lam;
     0, 0, 0, 0, 0, 0, 0;
     -h1, h2, -h3, h4, 0, 0, 0;
     -h1 * lam, h2 * (-1 + lam), 0, h4 * (-1 - lam), h5 * lam, h6, 0;
     0, -h2 * lam, 0, 0, -h5 * lam, 0, h7 * lam;
     h1, 0, h3, 0, 0, -h6, 0;
     h1 * lam, 0, 0, h4 * lam, 0, 0, -h7 * lam]

def J3Red (h1 _h2 h3 h4 h5 h6 h7 lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-h4 * lam - h4, h5 * lam, h1 * lam + h6, h1 * lam;
     0, -h5 * lam, 0, h7 * lam;
     -h3, -h3, -h1 - h3 - h6, -h1 - h3;
     h4 * lam, 0, -h1 * lam, -h1 * lam - h7 * lam]

/-- Network N_4 (complexes KS_1, FS_1; Section 5.4, L1142-L1178). -/
def N4 : Matrix (Fin 7) (Fin 6) ℝ :=
  !![0, -1, 1, 0, 0, 0;
     0, 0, 0, 0, -1, 1;
     -1, 0, 0, 0, 0, 1;
     1, -1, 0, 1, -1, 0;
     0, 0, 1, -1, 0, 0;
     0, 1, -1, 0, 0, 0;
     0, 0, 0, 0, 1, -1]

def Y4 : Matrix (Fin 7) (Fin 6) ℕ :=
  !![1, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 0;
     1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1]

def E4 : Matrix (Fin 6) (Fin 2) ℝ :=
  !![1, 0; 0, 1; 0, 1; 0, 1; 1, 0; 1, 0]

def J4Printed (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![-h1 * lam, 0, 0, -h4 * lam, 0, h6 * lam, 0;
     0, -h2, 0, -h4, 0, 0, h7;
     -h1, 0, -h3, 0, 0, 0, h7;
     h1 * (1 - lam), h2 * (-1 + lam), h3, h4 * (-1 - lam), h5 * lam, 0, 0;
     0, -h2 * lam, 0, 0, -h5 * lam, h6 * lam, 0;
     h1 * lam, 0, 0, h4 * lam, 0, -h6 * lam, 0;
     0, h2, 0, h4, 0, 0, -h7]

def J4Red (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-h3 - h4 * lam - h4, -h3 + h5 * lam, h1 * lam - h1 - h3, -h2 * lam + h2 - h3;
     0, -h5 * lam, h6 * lam, h2 * lam;
     h4 * lam, 0, -h1 * lam - h6 * lam, 0;
     h4, 0, 0, -h2 - h7]

/-! ### 4. Reduced Characteristic Polynomial Coefficients for N_1, N_2, N_3, N_4 -/

/-- Reduced degree-4 characteristic polynomial coefficients for N_1 (Section 5.1). -/
def a1N1 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  (h1 + h3 + h4 + h6) + lam * (h2 + h4 + h5 + h7)

def a2N1 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  (h1 * h4 + h3 * h4 + h3 * h6 + h4 * h6) +
  lam * (h1 * h2 + h1 * h4 + h1 * h5 + h1 * h7 + h2 * h3 + h2 * h4 + h2 * h6 +
         h3 * h4 + h3 * h5 + h3 * h7 + h4 * h5 + h4 * h6 + h4 * h7 + h5 * h6 + h6 * h7) +
  lam ^ 2 * (h2 * h4 + h4 * h5 + h4 * h7 + h5 * h7)

def a3N1 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  lam * (h1 * h2 * h4 - h1 * h3 * h4 + h1 * h4 * h5 + h1 * h4 * h7 + h2 * h3 * h4 +
         h2 * h3 * h6 + h2 * h4 * h6 + h3 * h4 * h5 + h3 * h4 * h6 + h3 * h4 * h7 +
         h3 * h5 * h6 + h3 * h6 * h7 + h4 * h5 * h6 + h4 * h6 * h7) +
  lam ^ 2 * (h1 * h2 * h4 + h1 * h4 * h5 + h1 * h4 * h7 + h1 * h5 * h7 + h2 * h3 * h4 -
             h2 * h4 * h5 + h2 * h4 * h6 + h3 * h4 * h5 + h3 * h4 * h7 + h3 * h5 * h7 +
             h4 * h5 * h6 + h4 * h5 * h7 + h4 * h6 * h7 + h5 * h6 * h7)

/-- Polynomial c_0 (L1002-L1005) and b_0 (L1012) for network N_1. -/
def c0N1 (h1 h2 h3 h4 h5 h6 h7 : ℝ) : ℝ :=
  -h1 * h2 * h3 * h4 - h1 * h2 * h3 * h5 - h1 * h2 * h4 * h5 - h1 * h3 * h4 * h5 -
  h1 * h3 * h4 * h7 + h1 * h4 * h5 * h7 - h2 * h3 * h4 * h5 + h2 * h3 * h4 * h6 -
  h2 * h4 * h5 * h6 + h3 * h4 * h5 * h6 + h3 * h4 * h5 * h7 + h3 * h4 * h6 * h7 +
  h3 * h5 * h6 * h7 + h4 * h5 * h6 * h7

def b0N1 (h1 h2 h3 h4 h5 h6 h7 : ℝ) : ℝ :=
  (h6 - h1) * (h2 + h5 + h7) * h3 * h4 +
  (h7 - h2) * (h1 + h3 + h6) * h4 * h5 +
  (h6 * h7 - h1 * h2) * h3 * h5

def a4N1 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  lam ^ 2 * c0N1 h1 h2 h3 h4 h5 h6 h7

/-- Root z_1 of c_0 in v_1 from Section 5.1 (L1035). -/
noncomputable def z1N1 (h2 h4 h5 h6 v2 v3 : ℝ) : ℝ :=
  h5 * v2 * (h4 * h5 + 2 * h4 * h6 + h4 * v3 + h6 * h5 + h6 * v3) /
  (2 * h2 * h4 * h5 + 2 * h2 * h4 * v3 + h2 * h5 ^ 2 + h2 * h5 * v3 +
   h4 * h5 ^ 2 + h4 * h5 * v3 + h4 * v2 * v3)

/-- Reduced degree-4 characteristic polynomial coefficients for N_2 (Section 5.2). -/
def a1N2 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  (h1 + h2 + h3 + h4 + h6 + h7) + lam * (h4 + h5)

def a2N2 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  (h1 * h2 + h1 * h4 + h1 * h7 + h2 * h3 + h2 * h6 + h3 * h4 + h3 * h6 +
   h3 * h7 + h4 * h6 + h4 * h7 + h6 * h7) +
  lam * (h1 * h4 + h1 * h5 + 2 * h2 * h4 + h2 * h5 + h3 * h4 + h3 * h5 +
         h4 * h5 + h4 * h6 + h4 * h7 + h5 * h6 + h5 * h7)

def a3N2 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  (h1 * h4 * h7 + h2 * h3 * h6 + h3 * h4 * h6 + h3 * h4 * h7 + h3 * h6 * h7 + h4 * h6 * h7) +
  lam * (2 * h1 * h2 * h4 + h1 * h2 * h5 + h1 * h4 * h5 + h1 * h4 * h7 + h1 * h5 * h7 +
         2 * h2 * h3 * h4 + h2 * h3 * h5 + 2 * h2 * h4 * h6 + h2 * h5 * h6 + h3 * h4 * h5 +
         h3 * h4 * h6 + h3 * h4 * h7 + h3 * h5 * h6 + h3 * h5 * h7 + h4 * h5 * h6 +
         h4 * h5 * h7 + h4 * h6 * h7 + h5 * h6 * h7)

def a4N2 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  lam * (-h1 * h3 * h4 * h7 + h1 * h4 * h5 * h7 + 2 * h2 * h3 * h4 * h6 + h2 * h3 * h5 * h6 +
         h3 * h4 * h5 * h6 + h3 * h4 * h5 * h7 + h3 * h4 * h6 * h7 + h3 * h5 * h6 * h7 +
         h4 * h5 * h6 * h7)

/-- Reduced degree-4 characteristic polynomial coefficients for N_3 (Section 5.3). -/
def a1N3 (h1 _h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  (h1 + h3 + h4 + h6) + lam * (h1 + h4 + h5 + h7)

def a2N3 (h1 _h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  (h1 * h4 + h3 * h4 + h3 * h6 + h4 * h6) +
  lam * (h1 * h3 + 2 * h1 * h4 + h1 * h5 + h1 * h6 + h1 * h7 + h3 * h4 + h3 * h5 +
         h3 * h7 + h4 * h5 + h4 * h6 + h4 * h7 + h5 * h6 + h6 * h7) +
  lam ^ 2 * (h1 * h5 + h4 * h5 + h4 * h7 + h5 * h7)

def a3N3 (h1 _h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  lam * (h1 * h3 * h6 + h1 * h4 * h5 + 2 * h1 * h4 * h6 + h1 * h4 * h7 + h3 * h4 * h5 +
         h3 * h4 * h6 + h3 * h4 * h7 + h3 * h5 * h6 + h3 * h6 * h7 + h4 * h5 * h6 + h4 * h6 * h7) +
  lam ^ 2 * (h1 * h3 * h5 + 2 * h1 * h4 * h5 + h1 * h4 * h7 + h1 * h5 * h6 + h1 * h5 * h7 +
             h3 * h4 * h5 + h3 * h4 * h7 + h3 * h5 * h7 + h4 * h5 * h6 + h4 * h5 * h7 +
             h4 * h6 * h7 + h5 * h6 * h7)

def a4N3 (h1 _h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  lam ^ 2 * (-h1 * h3 * h4 * h7 + h1 * h3 * h5 * h6 + 2 * h1 * h4 * h5 * h6 + h1 * h4 * h5 * h7 +
             h3 * h4 * h5 * h6 + h3 * h4 * h5 * h7 + h3 * h4 * h6 * h7 + h3 * h5 * h6 * h7 +
             h4 * h5 * h6 * h7)

/-- Reduced degree-4 characteristic polynomial coefficients for N_4 (Section 5.4). -/
def a1N4 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  (h2 + h3 + h4 + h7) + lam * (h1 + h4 + h5 + h6)

def a2N4 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  (h2 * h3 + h3 * h4 + h3 * h7 + h4 * h7) +
  lam * (h1 * h2 + h1 * h3 + 2 * h1 * h4 + h1 * h7 + 2 * h2 * h4 + h2 * h5 + h2 * h6 +
         h3 * h4 + h3 * h5 + h3 * h6 + h4 * h5 + h4 * h6 + h4 * h7 + h5 * h7 + h6 * h7) +
  lam ^ 2 * (h1 * h5 + h4 * h5 + h4 * h6 + h5 * h6)

def a3N4 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  lam * (h1 * h2 * h3 + h1 * h2 * h4 + h1 * h3 * h4 + h1 * h3 * h7 + 2 * h1 * h4 * h7 +
         2 * h2 * h3 * h4 + h2 * h3 * h5 + h2 * h3 * h6 + h3 * h4 * h5 + h3 * h4 * h6 +
         h3 * h4 * h7 + h3 * h5 * h7 + h3 * h6 * h7 + h4 * h5 * h7 + h4 * h6 * h7) +
  lam ^ 2 * (h1 * h2 * h4 + h1 * h2 * h5 + h1 * h3 * h5 + 2 * h1 * h4 * h5 + h1 * h5 * h7 +
             h2 * h4 * h5 + 2 * h2 * h4 * h6 + h2 * h5 * h6 + h3 * h4 * h5 + h3 * h4 * h6 +
             h3 * h5 * h6 + h4 * h5 * h6 + h4 * h5 * h7 + h4 * h6 * h7 + h5 * h6 * h7)

def a4N4 (h1 h2 h3 h4 h5 h6 h7 lam : ℝ) : ℝ :=
  lam ^ 2 * (h1 * h2 * h3 * h4 + h1 * h2 * h3 * h5 + h1 * h2 * h4 * h5 + h1 * h3 * h4 * h5 +
             h1 * h3 * h5 * h7 + 2 * h1 * h4 * h5 * h7 + h2 * h3 * h4 * h5 + 2 * h2 * h3 * h4 * h6 +
             h2 * h3 * h5 * h6 + h3 * h4 * h5 * h6 + h3 * h4 * h5 * h7 + h3 * h4 * h6 * h7 +
             h3 * h5 * h6 * h7 + h4 * h5 * h6 * h7)

/-! ### 5. Section 6: Full Irreversible Network N_f, E_f^T Erratum, and Candidate Point (L1190-L1264) -/

/-- Full 9x12 stoichiometric matrix of network N (L687-L692) in Section 6 species order
    (S_0, K, KS_0, S_1, KS_1, S_2, F, FS_2, FS_1; L1213). -/
def NFull : Matrix (Fin 9) (Fin 12) ℝ :=
  !![-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
     -1, 1, 1, -1, 1, 1, 0, 0, 0, 0, 0, 0;
     1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 0;
     0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 1, 1;
     0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1]

/-- Full 9x12 kinetic order matrix Y_full for network N (L687-L692, L1213). -/
def YFull : Matrix (Fin 9) (Fin 12) ℕ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1]

/-- Verbatim printed E_f from Section 6 (L1206-L1212): ERRONEOUSLY sets backward reactions
    κ_5 (row 4, 0-indexed) and κ_8 (row 7, 0-indexed) to 1 in column 2. -/
def EfPrinted : Matrix (Fin 12) (Fin 2) ℝ :=
  !![1, 0; 0, 0; 1, 0; 0, 1; 0, 1; 0, 1; 0, 1; 0, 1; 0, 1; 1, 0; 0, 0; 1, 0]

/-- Corrected E_f for irreversible network N_f (κ_2 = κ_5 = κ_8 = κ_11 = 0; L1202). -/
def EfCorrect : Matrix (Fin 12) (Fin 2) ℝ :=
  !![1, 0; 0, 0; 1, 0; 0, 1; 0, 0; 0, 1; 0, 1; 0, 0; 0, 1; 1, 0; 0, 0; 1, 0]

/-- Printed 9x9 convex Jacobian J_f(h, λ_1, λ_2) from Section 6 (L1215-L1228). -/
def JfPrinted (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) : Matrix (Fin 9) (Fin 9) ℝ :=
  !![-h 0 * lam1, -h 1 * lam1, 0, 0, 0, 0, 0, 0, h 8 * lam1;
     -h 0 * lam1, h 1 * (-lam1 - lam2), h 2 * lam1, -h 3 * lam2, h 4 * lam2, 0, 0, 0, 0;
     h 0 * lam1, h 1 * lam1, -h 2 * lam1, 0, 0, 0, 0, 0, 0;
     0, -h 1 * lam2, h 2 * lam1, h 3 * (-lam1 - lam2), 0, 0, -h 6 * lam1, h 7 * lam2, 0;
     0, h 1 * lam2, 0, h 3 * lam2, -h 4 * lam2, 0, 0, 0, 0;
     0, 0, 0, 0, h 4 * lam2, -h 5 * lam2, -h 6 * lam2, 0, 0;
     0, 0, 0, -h 3 * lam1, 0, -h 5 * lam2, h 6 * (-lam1 - lam2), h 7 * lam2, h 8 * lam1;
     0, 0, 0, 0, 0, h 5 * lam2, h 6 * lam2, -h 7 * lam2, 0;
     0, 0, 0, h 3 * lam1, 0, 0, h 6 * lam1, 0, -h 8 * lam1]

/-- Three conservation laws for N_f (S_tot, K_tot, F_tot) and 9x9 unimodular reduction Qf, Pf. -/
def Wf : Matrix (Fin 3) (Fin 9) ℝ :=
  !![1, 0, 1, 1, 1, 1, 0, 1, 1;
     0, 1, 1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 1, 1]

def Qf : Matrix (Fin 9) (Fin 9) ℝ :=
  !![1, 0, 1, 1, 1, 1, 0, 1, 1;
     0, 1, 1, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 1, 1;
     0, 0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]

def Pf : Matrix (Fin 9) (Fin 9) ℝ :=
  !![1, 0, 0, -1, -1, -1, -1, -1, -1;
     0, 1, 0, -1, 0, -1, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0, 0, -1, -1;
     0, 0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- 6x6 reduced Jacobian J_{f,red} of N_f on the 6-dimensional stoichiometric subspace. -/
def JfRed (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-h 0 * lam1 - h 1 * lam1 - h 2 * lam1, -h 0 * lam1, -h 0 * lam1 - h 1 * lam1, -h 0 * lam1, -h 0 * lam1, -h 0 * lam1;
     h 1 * lam2 + h 2 * lam1, -h 3 * lam1 - h 3 * lam2, h 1 * lam2, 0, h 6 * lam1 + h 7 * lam2, h 6 * lam1;
     -h 1 * lam2, h 3 * lam2, -h 1 * lam2 - h 4 * lam2, 0, 0, 0;
     0, 0, h 4 * lam2, -h 5 * lam2, h 6 * lam2, h 6 * lam2;
     0, 0, 0, h 5 * lam2, -h 6 * lam2 - h 7 * lam2, -h 6 * lam2;
     0, h 3 * lam1, 0, 0, -h 6 * lam1, -h 6 * lam1 - h 8 * lam1]

/-- Exact 25-term constant coefficient a_6(h, λ_1, λ_2) = det(J_{f,red}) of N_f (Section 6). -/
def a6Nf (h : Fin 9 → ℝ) (lam1 lam2 : ℝ) : ℝ :=
  lam1 ^ 3 * lam2 ^ 3 *
    (h 0 * h 1 * h 2 * h 3 * h 5 * h 7 + h 0 * h 1 * h 2 * h 3 * h 6 * h 7 +
     h 0 * h 1 * h 2 * h 5 * h 6 * h 7 + h 0 * h 1 * h 2 * h 5 * h 7 * h 8 -
     h 0 * h 1 * h 3 * h 4 * h 5 * h 8 - h 0 * h 1 * h 3 * h 4 * h 6 * h 8 -
     h 0 * h 1 * h 3 * h 4 * h 7 * h 8 - h 0 * h 1 * h 4 * h 5 * h 6 * h 8 +
     h 0 * h 2 * h 3 * h 4 * h 5 * h 7 + h 0 * h 2 * h 3 * h 4 * h 5 * h 8 +
     2 * h 0 * h 2 * h 3 * h 4 * h 6 * h 7 + h 0 * h 2 * h 3 * h 4 * h 6 * h 8 +
     h 0 * h 2 * h 3 * h 4 * h 7 * h 8 + h 0 * h 2 * h 3 * h 5 * h 6 * h 7 +
     h 0 * h 2 * h 3 * h 5 * h 7 * h 8 + h 0 * h 2 * h 4 * h 5 * h 6 * h 7 +
     h 0 * h 2 * h 4 * h 5 * h 7 * h 8 - h 0 * h 3 * h 4 * h 5 * h 6 * h 8 +
     h 0 * h 3 * h 4 * h 5 * h 7 * h 8 + h 1 * h 2 * h 3 * h 5 * h 6 * h 7 +
     2 * h 1 * h 2 * h 3 * h 5 * h 7 * h 8 - h 1 * h 3 * h 4 * h 5 * h 6 * h 8 +
     h 1 * h 3 * h 4 * h 5 * h 7 * h 8 - h 2 * h 3 * h 4 * h 5 * h 6 * h 8 +
     h 2 * h 3 * h 4 * h 5 * h 7 * h 8)

/-- Exact rationalized Errami et al. candidate point h* from Section 6 (L1232-L1238). -/
noncomputable def hStarNf : Fin 9 → ℝ :=
  ![915394021721585 / 100000000000000000000,
    8438690345203897 / 1000000000000000000000,
    915394021721585 / 100000000000000000000,
    915394021721585 / 100000000000000000000,
    234589 / 10000000000,
    391442 / 100000000,
    625077 / 10000000,
    391442 / 100000000,
    1]

/-! ### 6. Five Substantive Theorem Statements -/

/-- Statement 1: Degree-4 Hurwitz purely-imaginary-root criterion (`prop:yang` L437-L458,
    `thm:hopf` L463-L485), Definition 1 L415 missing-det erratum repair (`\det H_4 = a_4 \det H_3`
    and `\det H_6 = a_6 \det H_5`), and convex parameterization correspondence (`prop:correspondence`
    L572-L610) with positive rate-scaling invariance (L890-L905). -/
def StatementHurwitzHopfCriterionAndConvexParam : Prop :=
  -- (a) Exact Hurwitz determinant identities (and Def 1 L415 missing-det repair)
  (∀ a1 a2 a3 a4 : ℝ,
    (hurwitzMat3 a1 a2 a3 a4).det = hurwitzDet3 a1 a2 a3 a4 ∧
    (hurwitzMat4 a1 a2 a3 a4).det = a4 * (hurwitzMat3 a1 a2 a3 a4).det) ∧
  (∀ a1 a2 a3 a4 a5 a6 : ℝ,
    (hurwitzMat6 a1 a2 a3 a4 a5 a6).det = a6 * (hurwitzMat5 a1 a2 a3 a4 a5 a6).det) ∧
  -- (b) Proposition 1 & Theorem 1 for s = 4: purely imaginary roots iff det H_3 = 0 and a_4 > 0
  (∀ a1 a2 a3 a4 : ℝ, 0 < hurwitzDet1 a1 → 0 < hurwitzDet2 a1 a2 a3 →
    ((∃ ω : ℝ, ω ≠ 0 ∧ monicQuarticC a1 a2 a3 a4 ((ω : ℂ) * Complex.I) = 0) ↔
      (hurwitzDet3 a1 a2 a3 a4 = 0 ∧ 0 < a4)) ∧
    (hurwitzDet3 a1 a2 a3 a4 = 0 → a4 ≤ 0 →
      ∃ r : ℝ, 0 ≤ r ∧ monicQuarticR a1 a2 a3 a4 r = 0 ∧ monicQuarticR a1 a2 a3 a4 (-r) = 0)) ∧
  -- (c) Proposition 2 (convex parameterization correspondence) and scaling invariance (L572-L610, L890-L905)
  (∀ {n r l : ℕ} (N : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℕ)
      (E : Matrix (Fin r) (Fin l) ℝ) (h : Fin n → ℝ) (lam : Fin l → ℝ),
      N * E = 0 → (∀ i, 0 < h i) → (∀ j, 0 < E.mulVec lam j) →
      let xStar : Fin n → ℝ := fun i => (h i)⁻¹
      let kappa : Fin r → ℝ := fun j => monomialVec Y h j * E.mulVec lam j
      (∀ i, 0 < xStar i) ∧ (∀ j, 0 < kappa j) ∧
      massActionRate Y kappa xStar = E.mulVec lam ∧
      N.mulVec (massActionRate Y kappa xStar) = 0 ∧
      massActionJacobian N Y kappa xStar = convexJacobian N Y E h lam) ∧
  (∀ {n r l : ℕ} (N : Matrix (Fin n) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℕ)
      (E : Matrix (Fin r) (Fin l) ℝ) (h : Fin n → ℝ) (lam : Fin l → ℝ) (α : ℝ),
      convexJacobian N Y E h (fun i => α * lam i) = α • convexJacobian N Y E h lam)

/-- Statement 2: Stoichiometry, flux-cone membership, three conserved quantities (`W_k N_k = 0`),
    exact agreement of `convexJacobian` with the printed 7x7 Jacobians `J_1`-`J_4`, and unimodular
    block-triangular factorization `\det(z I_7 - J_k) = z^3 (z^4 + a_1 z^3 + a_2 z^2 + a_3 z + a_4)`
    for all four two-intermediate networks `\mathcal{N}_1`-`\mathcal{N}_4` (L715-L760, L945-L1185). -/
def StatementStoichiometryConservationAndJacobians : Prop :=
  -- Flux cones and conservation laws
  (N1 * E1 = 0 ∧ N2 * E2 = 0 ∧ N3 * E3 = 0 ∧ N4 * E4 = 0) ∧
  (W124 * N1 = 0 ∧ W124 * N2 = 0 ∧ W3 * N3 = 0 ∧ W124 * N4 = 0) ∧
  (Q124 * P124 = 1 ∧ P124 * Q124 = 1 ∧ Q3 * P3 = 1 ∧ P3 * Q3 = 1) ∧
  -- Exact printed convex Jacobians and exact 7x7 characteristic polynomial factorizations
  (∀ h1 h2 h3 h4 h5 h6 h7 lam z : ℝ,
    let h : Fin 7 → ℝ := ![h1, h2, h3, h4, h5, h6, h7]
    let lvec : Fin 2 → ℝ := ![1, lam]
    convexJacobian N1 Y1 E1 h lvec = J1Printed h1 h2 h3 h4 h5 h6 h7 lam ∧
    convexJacobian N2 Y2 E2 h lvec = J2Printed h1 h2 h3 h4 h5 h6 h7 lam ∧
    convexJacobian N3 Y3 E3 h lvec = J3Printed h1 h2 h3 h4 h5 h6 h7 lam ∧
    convexJacobian N4 Y4 E4 h lvec = J4Printed h1 h2 h3 h4 h5 h6 h7 lam ∧
    (z • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J1Printed h1 h2 h3 h4 h5 h6 h7 lam).det =
      z ^ 3 * monicQuarticR (a1N1 h1 h2 h3 h4 h5 h6 h7 lam) (a2N1 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N1 h1 h2 h3 h4 h5 h6 h7 lam) (a4N1 h1 h2 h3 h4 h5 h6 h7 lam) z ∧
    (z • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J2Printed h1 h2 h3 h4 h5 h6 h7 lam).det =
      z ^ 3 * monicQuarticR (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) (a2N2 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N2 h1 h2 h3 h4 h5 h6 h7 lam) (a4N2 h1 h2 h3 h4 h5 h6 h7 lam) z ∧
    (z • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J3Printed h1 h2 h3 h4 h5 h6 h7 lam).det =
      z ^ 3 * monicQuarticR (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) (a2N3 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N3 h1 h2 h3 h4 h5 h6 h7 lam) (a4N3 h1 h2 h3 h4 h5 h6 h7 lam) z ∧
    (z • (1 : Matrix (Fin 7) (Fin 7) ℝ) - J4Printed h1 h2 h3 h4 h5 h6 h7 lam).det =
      z ^ 3 * monicQuarticR (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) (a2N4 h1 h2 h3 h4 h5 h6 h7 lam)
        (a3N4 h1 h2 h3 h4 h5 h6 h7 lam) (a4N4 h1 h2 h3 h4 h5 h6 h7 lam) z)

/-- Statement 3: Network `\mathcal{N}_1` (`KS_0, FS_2`, Section 5.1, `lem:no-hopf-N1` L991-L1044,
    `thm:main` L939-L952): exact `c_0 = b_0` factorization, Maple substitution root `z_1` (L1035),
    sign-indefiniteness witnesses for `a_4` and `\det H_3`, unconditional `\det H_1, \det H_2 > 0`,
    strengthened Proposition 3 (`a_4 >= 0 -> \det H_3 > 0`), and complete exclusion of purely
    imaginary eigenvalues for all positive convex parameters. -/
def StatementNetworkN1NoHopfAndSymmetry : Prop :=
  -- (a) Exact c_0 = b_0 identity (L1002-L1014) and root z_1 identity (L1030-L1035)
  (∀ h1 h2 h3 h4 h5 h6 h7 : ℝ,
    c0N1 h1 h2 h3 h4 h5 h6 h7 = b0N1 h1 h2 h3 h4 h5 h6 h7) ∧
  (∀ h2 h4 h5 h6 v2 v3 : ℝ, 0 < h2 → 0 < h4 → 0 < h5 → 0 < h6 → 0 < v2 → 0 < v3 →
    c0N1 (h6 + z1N1 h2 h4 h5 h6 v2 v3) h2 (h5 + v3) h4 h5 h6 (h2 + v2) = 0) ∧
  -- (b) Sign-indefiniteness witnesses: both a_4 and det H_3 attain positive and negative values
  (0 < a4N1 1 1 1 1 1 2 2 1 ∧
   a4N1 20 1 20 10 1 1 1 1 < 0 ∧
   hurwitzDet3 (a1N1 20 1 20 10 1 1 1 1) (a2N1 20 1 20 10 1 1 1 1)
     (a3N1 20 1 20 10 1 1 1 1) (a4N1 20 1 20 10 1 1 1 1) < 0) ∧
  -- (c) Global Hurwitz positivity (det H_1 > 0, det H_2 > 0), Proposition 3 (a_4 >= 0 => det H_3 > 0),
  --     and Theorem 2 (no purely imaginary roots) for N_1
  (∀ h1 h2 h3 h4 h5 h6 h7 lam : ℝ,
    0 < h1 → 0 < h2 → 0 < h3 → 0 < h4 → 0 < h5 → 0 < h6 → 0 < h7 → 0 < lam →
    let a1 := a1N1 h1 h2 h3 h4 h5 h6 h7 lam
    let a2 := a2N1 h1 h2 h3 h4 h5 h6 h7 lam
    let a3 := a3N1 h1 h2 h3 h4 h5 h6 h7 lam
    let a4 := a4N1 h1 h2 h3 h4 h5 h6 h7 lam
    0 < hurwitzDet1 a1 ∧
    0 < hurwitzDet2 a1 a2 a3 ∧
    (0 ≤ a4 → 0 < hurwitzDet3 a1 a2 a3 a4) ∧
    (∀ ω : ℝ, ω ≠ 0 → monicQuarticC a1 a2 a3 a4 ((ω : ℂ) * Complex.I) ≠ 0))

/-- Statement 4: Networks `\mathcal{N}_2, \mathcal{N}_3, \mathcal{N}_4` (Proposition 2(ii)-(iii)
    L923-L934, Theorem 2 L939-L952, Sections 5.2-5.4): unconditional strict positivity of
    `\det H_1, \det H_2, \det H_3` for all three networks, multistationary `a_4` sign-change
    witnesses in `\mathcal{N}_2, \mathcal{N}_3`, unconditional `a_4 > 0` in `\mathcal{N}_4`,
    and absence of purely imaginary eigenvalues for all positive convex parameters. -/
def StatementNetworksN2N3N4NoHopf : Prop :=
  -- (a) Sign-change witnesses for a_4 in multistationary networks N_2 and N_3
  (0 < a4N2 1 1 1 1 1 1 1 1 ∧ a4N2 10 1 10 10 1 1 10 1 < 0) ∧
  (0 < a4N3 1 1 1 1 1 1 1 1 ∧ a4N3 10 1 10 10 1 1 10 1 < 0) ∧
  -- (b) Unconditional Hurwitz positivity and absence of Hopf roots for N_2, N_3, N_4
  (∀ h1 h2 h3 h4 h5 h6 h7 lam : ℝ,
    0 < h1 → 0 < h2 → 0 < h3 → 0 < h4 → 0 < h5 → 0 < h6 → 0 < h7 → 0 < lam →
    (0 < hurwitzDet1 (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) ∧
     0 < hurwitzDet2 (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) (a2N2 h1 h2 h3 h4 h5 h6 h7 lam)
           (a3N2 h1 h2 h3 h4 h5 h6 h7 lam) ∧
     0 < hurwitzDet3 (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) (a2N2 h1 h2 h3 h4 h5 h6 h7 lam)
           (a3N2 h1 h2 h3 h4 h5 h6 h7 lam) (a4N2 h1 h2 h3 h4 h5 h6 h7 lam) ∧
     ∀ ω : ℝ, ω ≠ 0 →
       monicQuarticC (a1N2 h1 h2 h3 h4 h5 h6 h7 lam) (a2N2 h1 h2 h3 h4 h5 h6 h7 lam)
         (a3N2 h1 h2 h3 h4 h5 h6 h7 lam) (a4N2 h1 h2 h3 h4 h5 h6 h7 lam) ((ω : ℂ) * Complex.I) ≠ 0) ∧
    (0 < hurwitzDet1 (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) ∧
     0 < hurwitzDet2 (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) (a2N3 h1 h2 h3 h4 h5 h6 h7 lam)
           (a3N3 h1 h2 h3 h4 h5 h6 h7 lam) ∧
     0 < hurwitzDet3 (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) (a2N3 h1 h2 h3 h4 h5 h6 h7 lam)
           (a3N3 h1 h2 h3 h4 h5 h6 h7 lam) (a4N3 h1 h2 h3 h4 h5 h6 h7 lam) ∧
     ∀ ω : ℝ, ω ≠ 0 →
       monicQuarticC (a1N3 h1 h2 h3 h4 h5 h6 h7 lam) (a2N3 h1 h2 h3 h4 h5 h6 h7 lam)
         (a3N3 h1 h2 h3 h4 h5 h6 h7 lam) (a4N3 h1 h2 h3 h4 h5 h6 h7 lam) ((ω : ℂ) * Complex.I) ≠ 0) ∧
    (0 < hurwitzDet1 (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) ∧
     0 < hurwitzDet2 (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) (a2N4 h1 h2 h3 h4 h5 h6 h7 lam)
           (a3N4 h1 h2 h3 h4 h5 h6 h7 lam) ∧
     0 < hurwitzDet3 (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) (a2N4 h1 h2 h3 h4 h5 h6 h7 lam)
           (a3N4 h1 h2 h3 h4 h5 h6 h7 lam) (a4N4 h1 h2 h3 h4 h5 h6 h7 lam) ∧
     0 < a4N4 h1 h2 h3 h4 h5 h6 h7 lam ∧
     ∀ ω : ℝ, ω ≠ 0 →
       monicQuarticC (a1N4 h1 h2 h3 h4 h5 h6 h7 lam) (a2N4 h1 h2 h3 h4 h5 h6 h7 lam)
         (a3N4 h1 h2 h3 h4 h5 h6 h7 lam) (a4N4 h1 h2 h3 h4 h5 h6 h7 lam) ((ω : ℂ) * Complex.I) ≠ 0))

/-- Statement 5: Full irreversible network `\mathcal{N}_f` (Section 6, L1190-L1264):
    (a) Formal refutation of the published `E_f^T` erratum (L1206-L1212), proving
        `N_full * EfPrinted ≠ 0` and `convexJacobian NFull YFull EfPrinted h l ≠ JfPrinted h l`
        whenever `h_5 λ_2 ≠ 0`;
    (b) Formal verification of the repaired `EfCorrect` (zeros at deleted backward reactions
        `κ_5, κ_8`), proving `N_full * EfCorrect = 0`, `Wf * NFull = 0`, `Qf * Pf = 1`, and exact
        agreement `convexJacobian NFull YFull EfCorrect h l = JfPrinted h l`;
    (c) Exact refutation of the Errami et al. candidate Hopf point `(h*, (1, 1))` (L1232-L1264):
        `det(J_{f,red}) = a6Nf`, `a6Nf h* 1 1 < 0`, and existence of a strictly positive real root
        of `det(z I_6 - J_{f,red}(h*, 1, 1))` (unstable saddle, not a Hopf bifurcation). -/
def StatementFullIrreversibleErratumAndCandidateRefutation : Prop :=
  -- (a) Published E_f^T erratum (L1206-L1212) refutation
  ((NFull * EfPrinted) 4 1 = -1 ∧ (NFull * EfPrinted) 7 1 = -1 ∧ NFull * EfPrinted ≠ 0) ∧
  (∀ (h : Fin 9 → ℝ) (lam1 lam2 : ℝ),
    (convexJacobian NFull YFull EfPrinted h ![lam1, lam2]) 1 4 -
      (JfPrinted h lam1 lam2) 1 4 = h 4 * lam2 ∧
    (convexJacobian NFull YFull EfPrinted h ![lam1, lam2]) 5 7 -
      (JfPrinted h lam1 lam2) 5 7 = h 7 * lam2) ∧
  -- (b) Corrected E_f^T, conservation laws, and 9x9 -> 6x6 unimodular reduction
  (NFull * EfCorrect = 0 ∧ Wf * NFull = 0 ∧ Qf * Pf = 1 ∧ Pf * Qf = 1) ∧
  (∀ (h : Fin 9 → ℝ) (lam1 lam2 : ℝ),
    convexJacobian NFull YFull EfCorrect h ![lam1, lam2] = JfPrinted h lam1 lam2 ∧
    (∀ i : Fin 3, ∀ j : Fin 9, (Qf * JfPrinted h lam1 lam2 * Pf) (Fin.castAdd 6 i) j = 0) ∧
    (∀ i j : Fin 6, (Qf * JfPrinted h lam1 lam2 * Pf) (Fin.natAdd 3 i) (Fin.natAdd 3 j) =
      JfRed h lam1 lam2 i j) ∧
    (JfRed h lam1 lam2).det = a6Nf h lam1 lam2) ∧
  -- (c) Exact refutation of Section 6 candidate Hopf point (L1232-L1264)
  (a6Nf hStarNf 1 1 < 0 ∧
   ∃ r : ℝ, 0 < r ∧ (r • (1 : Matrix (Fin 6) (Fin 6) ℝ) - JfRed hStarNf 1 1).det = 0)

/-- Non-vacuity witness: concrete degree-4 Hopf boundary polynomial (a_1,a_2,a_3,a_4) = (2,3,2,2)
    with purely imaginary root i, and concrete positive-parameter witness for N_1 with a_4 > 0. -/
theorem nonvacuous :
    (0 < hurwitzDet1 2 ∧ 0 < hurwitzDet2 2 3 2 ∧ hurwitzDet3 2 3 2 2 = 0 ∧
      monicQuarticC 2 3 2 2 Complex.I = 0) ∧
    (0 < a4N1 1 1 1 1 1 2 2 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold hurwitzDet1; norm_num
  · unfold hurwitzDet2; norm_num
  · unfold hurwitzDet3; norm_num
  · unfold monicQuarticC
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
        _ = -1 * Complex.I := by rw [hI2]
        _ = -Complex.I := by ring
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [hI2]
        _ = 1 := by norm_num
    rw [hI4, hI3, hI2]
    norm_num
    ring
  · unfold a4N1 c0N1; norm_num

end BioProblems.DoublePhosphorylationHopf
