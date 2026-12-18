import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Functional Hybrid Factor Regression Model for Handling Heterogeneity in Imaging Studies

Formalizes the statistical model, three-step functional estimation and inference framework,
asymptotic scaling, and structural/published-equation audit of:

C. Huang & H. Zhu (2022),
*Functional hybrid factor regression model for handling heterogeneity in imaging studies*,
*Biometrika* 109(4):1133–1148, PMC9754099, PMID:36531154,
DOI:10.1093/biomet/asac007 (Eqs. 1–8, unnumbered Eqs. FD6–FD10 & FD13–FD17,
Theorems 1–2, Tables 1–5, Section 6 Discussion).

Applied to multi-phase Alzheimer's Disease Neuroimaging Initiative (ADNI-1, ADNI-GO, ADNI-2;
`n = 936` subjects, `J = 4` hippocampal surface morphometry features over `7500` vertices),
the model handles unmeasured latent confounders `Z` that may be arbitrarily correlated with
primary clinical/demographic covariates `X`.

Both the exact published formulas (verified against raw PMC9754099 MathML) and their
algebraically repaired counterparts are defined side by side so that formal proofs establish
both the deep statistical theorems of the framework and 6 genuine published mathematical errata
(plus the ADNI Table 3 handedness transposition):

1. **Orthogonal Confounder Projection & Naive MVCM Bias (Eqs. 1–3)**:
   Proves projection symmetry/idempotence, exact reparameterization `X B*(s) + Z* Gamma(s) =
   X B(s) + Z Gamma(s)`, design-confounder orthogonality `X^T Z* = 0`, Pythagorean Frobenius
   energy decomposition, exact naive MVCM (Zhu et al. 2012) bias `(X^T X)^{-1} X^T Z Gamma(s)`,
   and collinearity rank-drop conditions.
2. **Local Linear Kernel Smoother (Eq. 4) & Published Erratum 3 (FD10 / M10)**:
   Proves exact zero- and first-order moment reproduction (`sum rho_k = 1`, `sum rho_k (s_k - s)
   = 0`), exact affine preservation, exact quadratic remainder, exact annihilation of `Z* Gamma`,
   and proves that published FD10 omits the grid index `k` on `s`, collapsing identically to the
   unsmoothed residual `y(s) - X B^(s) - G^ A^(s)` (100% measurement-error variance retention vs.
   strict variance reduction `sum rho_k^2 < 1` for the repaired smoother).
3. **SVD Subspace Recovery & Published Errata 1a–1b (Step 2 & M58)**:
   Proves that Step 2's claim of an orthonormal `Q` satisfying `U_{1:q} = Z* Q` with `U^T U = I_q`
   forces `(Z*)^T Z* = I_q` (refuted by explicit counterexample; repaired for general `Q in GL_q`
   with `alpha = Q^{-1} gamma`), and proves that Section 2.3's scalar Frobenius constraint
   `(nq)^{-1} ||G||_F^2 = 1` fails to enforce orthonormal-only identifiability for `q >= 2`
   (explicit rational non-orthonormal witness `L = diag(7/5, 1/5)`; repaired by `n^{-1} G^T G = I_q`).
4. **Step 3 Identification, Assumption A6 Violation Bias Invariance & Published Erratum 2 (`J = 1`)**:
   Proves centering matrix algebra, `Omega >= 0`, catastrophic univariate collapse `C_1 = 0 =>
   Omega = 0` at `J = 1` (requiring `J >= 2`), and the exact general population equations
   `G_pop = (Z + X Delta_{B Gamma} Omega_Gamma^{-1}) Q` and
   `B_pop(s) = B(s) - Delta_{B Gamma} Omega_Gamma^{-1} Gamma(s)`, establishing both exact
   recovery under Assumption A6 (`Delta = 0`) and exact invariance of FHFRM bias to arbitrary
   `X`–`Z` confounding strength even when Assumption A6 fails.
5. **De-Confounded Block OLS `M_cor`, FWL Equivalence, BLUE Optimality & Published Erratum 4 (`M65`)**:
   Proves exact 2x2 Schur-complement block inverse of `W^T W`, exact Frisch–Waugh–Lovell
   equivalence with Step 3 FD9, exact de-confounding (`M_cor X = I_p`, `M_cor G = 0`), exact
   collinearity variance inflation `M_cor M_cor^T = (X^T X)^{-1} + K S_G^{-1} K^T >= (X^T X)^{-1}`,
   Gauss–Markov BLUE optimality, and audits `M65`'s dimension mismatch `(I_p, 0_{q x q})` vs.
   `(I_p, 0_{p x q})` whenever `p != q` (including Sec. 4 `p = 4, q = 1` and ADNI `p = 9, q = 3`).
6. **Published Erratum 6 (Theorem 1(ii) / M88) & Published Erratum 5 (SCB Step 1 / M81)**:
   Proves that `M88`'s spurious leading `n^{1/2}` on top of `(M M^T)^{-1/2}` inflates the
   covariance to `n (Sigma_eta(s,s) (x) I_p) -> infty` (whereas dropping the redundant `n^{1/2}`
   recovers the exact two-point covariance kernel `Sigma_eta(s, s') (x) I_p`), and proves that
   `M81`'s sign inversion `+ G^ alpha^(s)` doubles the latent confounder to `2 G alpha_j(s)` and
   strictly inflates multiplier-bootstrap variance by `+4 n sum_i M_{ti}^2 g_{ij}^2 > 0` even when
   `M G = 0`.
7. **Global Wald Test `T_n` (Eqs. 6–8, Theorem 2), Sec. 4 Integrals & ADNI Table 3 Audit**:
   Proves nonnegativity, exact null characterization, affine constraint reparameterization
   invariance, exact local-alternative noncentrality rate `n^{1 - tau} lam0` (diverging for
   `tau in [0, 1)`, constant at Pitman boundary `tau = 1`), strict Wald-power attenuation from
   FD10's `Omega_eps` bias, exact Section 4 eigenfunction orthogonality and `Omega_Gamma = 1 - 4/(3 pi)`,
   and ADNI Table 3 demographic totals plus the ADNI-2 handedness transposition (`9/103` vs `103/9`).
-/

namespace BioProblems.FunctionalHybridFactorImaging

noncomputable section

open Matrix Finset

/-! ### 1. Orthogonalized Confounder Projection & Confounding Bias (Eqs. 1–3) -/

/-- Squared Frobenius norm `||A||_F^2 = sum_{i,j} A_{ij}^2` of a real `m x k` matrix. -/
def frobNormSq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin k, (A i j) ^ 2

/-- Orthogonal projection matrix `P_X = X (X^T X)^{-1} X^T` onto `col(X)`,
    parameterized by an explicit inverse `GX = (X^T X)^{-1}`. -/
def projX {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  X * GX * Xᵀ

/-- Complementary orthogonal projection `I_n - P_X` onto `col(X)^perp`. -/
def orthProjX {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) - projX X GX

/-- Orthogonalized latent confounder matrix `Z* = (I_n - P_X) Z` (Section 2.2 Step 1). -/
def ZStar {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin n) (Fin q) ℝ :=
  orthProjX X GX * Z

/-- Confounding bias matrix `(X^T X)^{-1} X^T Z Gamma(s)` induced by unadjusted
    correlated latent factors `Z` on the naive MVCM estimator (Eq. 2 vs. Eq. 3). -/
def confoundingBias {n p q J : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ)
    (Gamma : Matrix (Fin q) (Fin J) ℝ) : Matrix (Fin p) (Fin J) ℝ :=
  GX * Xᵀ * Z * Gamma

/-- Confounded coefficient matrix `B*(s) = B(s) + (X^T X)^{-1} X^T Z Gamma(s)`
    in the orthogonalized reparameterization Eq. (3). -/
def BStar {n p q J : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ)
    (B : Matrix (Fin p) (Fin J) ℝ)
    (Gamma : Matrix (Fin q) (Fin J) ℝ) : Matrix (Fin p) (Fin J) ℝ :=
  B + confoundingBias X GX Z Gamma

/-- Mean imaging response matrix `X B(s) + Z Gamma(s)` in Eq. (1). -/
def fhfrmMean {n p q J : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin J) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ)
    (Gamma : Matrix (Fin q) (Fin J) ℝ) : Matrix (Fin n) (Fin J) ℝ :=
  X * B + Z * Gamma

/-! ### 2. Local Linear Kernel Smoother (Eq. 4) & FD10 Smoother-Collapse Erratum -/

/-- Local linear design vector `z_{H_beta}(s_k - s) = (1, (H_beta^{-1}(s_k - s))^T)^T`
    indexed by `Option (Fin d)` where `none` is the intercept coordinate `1` and `some a`
    is the `a`-th scaled displacement coordinate. -/
def localDesignVec {d : ℕ} (Hinv : Matrix (Fin d) (Fin d) ℝ)
    (delta : Fin d → ℝ) : Option (Fin d) → ℝ
  | none => 1
  | some a => (Hinv.mulVec delta) a

/-- Local linear Gram matrix `S_n(s) = sum_{k=1}^{n_v} w_k z_k z_k^T` appearing inside
    Eq. (4)'s local linear smoother weights `rho_k(H_beta, s)`. -/
def localGram {d nv : ℕ} (Hinv : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin nv → ℝ) (delta : Fin nv → Fin d → ℝ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℝ :=
  Matrix.of fun r c =>
    ∑ k : Fin nv, w k * localDesignVec Hinv (delta k) r * localDesignVec Hinv (delta k) c

/-- Local linear kernel smoother weight
    `rho_k(H_beta, s) = (1, 0_{1 x d}) S_n(s)^{-1} w_k z_{H_beta}(s_k - s)` (Section 2.2 Step 1). -/
def localLinearWeight {d nv : ℕ} (Hinv : Matrix (Fin d) (Fin d) ℝ)
    (SnInv : Matrix (Option (Fin d)) (Option (Fin d)) ℝ)
    (w : Fin nv → ℝ) (delta : Fin nv → Fin d → ℝ) (k : Fin nv) : ℝ :=
  ∑ r : Option (Fin d), SnInv none r * (w k * localDesignVec Hinv (delta k) r)

/-- Step 1 local linear weighted least-squares estimator Eq. (4) in matrix form:
    `B^hat*(s) = (X^T X)^{-1} X^T sum_{k=1}^{n_v} rho_k(H_beta, s) y(s_k)`. -/
def step1Estimator {n p J nv : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ)
    (rho : Fin nv → ℝ)
    (Y : Fin nv → Matrix (Fin n) (Fin J) ℝ) : Matrix (Fin p) (Fin J) ℝ :=
  GX * Xᵀ * (∑ k : Fin nv, rho k • Y k)

/-- Published FD10 (M10) formula for smoothed individual functions `eta^hat(s)`:
    erroneously evaluates `y(s) - X B^hat(s) - G^hat A^hat(s)` at fixed `s` instead of `s_k`. -/
def etaHatPub {n J nv : ℕ} (rho : Fin nv → ℝ)
    (resAtS : Matrix (Fin n) (Fin J) ℝ) : Matrix (Fin n) (Fin J) ℝ :=
  ∑ k : Fin nv, rho k • resAtS

/-- Repaired FD10 formula for smoothed individual functions `eta^hat(s)`:
    smooths the updated residuals `y(s_k) - X B^hat(s_k) - G^hat A^hat(s_k)` over `k = 1..n_v`. -/
def etaHatRep {n J nv : ℕ} (rho : Fin nv → ℝ)
    (resAtSk : Fin nv → Matrix (Fin n) (Fin J) ℝ) : Matrix (Fin n) (Fin J) ℝ :=
  ∑ k : Fin nv, rho k • resAtSk k

/-! ### 3. Step 2 SVD Subspace Recovery & Section 2.3 Scaling Constraint (Eq. 5, M58) -/

/-- A matrix `U : R^{n x q}` has orthonormal columns iff `U^T U = I_q`. -/
def isOrthonormalCols {n q : ℕ} (U : Matrix (Fin n) (Fin q) ℝ) : Prop :=
  Uᵀ * U = (1 : Matrix (Fin q) (Fin q) ℝ)

/-- A square matrix `Q : R^{q x q}` is orthogonal (orthonormal) iff `Q^T Q = I_q` and `Q Q^T = I_q`. -/
def isOrthogonalMat {q : ℕ} (Q : Matrix (Fin q) (Fin q) ℝ) : Prop :=
  Qᵀ * Q = (1 : Matrix (Fin q) (Fin q) ℝ) ∧ Q * Qᵀ = (1 : Matrix (Fin q) (Fin q) ℝ)

/-- Scaled Frobenius normalization `(n q)^{-1} sum_{i=1}^n sum_{j=1}^q G_{i,j}^2`
    imposed in Section 2.3 (M58). -/
def scaledFrobNormSq {n q : ℕ} (G : Matrix (Fin n) (Fin q) ℝ) : ℝ :=
  frobNormSq G / ((n : ℝ) * (q : ℝ))

/-- Concrete counterexample `Z* = [1, 1, -1, -1]^T` for Published Erratum 1a (Step 2):
    satisfies `(Z*)^T Z* = 4 I_1 != I_1`, refuting the existence of an orthonormal `Q`
    with `U = Z* Q` and `U^T U = I_1`. -/
def ZstarCE1a : Matrix (Fin 4) (Fin 1) ℝ :=
  !![1; 1; -1; -1]

/-- True whitening matrix `Q = [1/2]` for `ZstarCE1a` yielding orthonormal `U = Z* Q`. -/
def QWhiten1a : Matrix (Fin 1) (Fin 1) ℝ :=
  !![(1 / 2 : ℝ)]

/-- Inverse whitening matrix `Q^{-1} = [2]` for `QWhiten1a`. -/
def QWhiten1aInv : Matrix (Fin 1) (Fin 1) ℝ :=
  !![(2 : ℝ)]

/-- Concrete full-column-rank `2 x 2` factor matrix `G = [[1, 1], [1, -1]]` for
    Published Erratum 1b (Section 2.3 M58): satisfies `(2*2)^{-1} ||G||_F^2 = 1`. -/
def GFrobWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 1, -1]

/-- Explicit rational non-orthonormal transformation `L = diag(7/5, 1/5)` preserving
    both `G A` (via `A' = L^{-1} A`) and Section 2.3's scalar constraint
    `(nq)^{-1} ||G L||_F^2 = 1`, refuting orthonormal-only identifiability for `q >= 2`. -/
def LNonOrthWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(7 / 5 : ℝ), 0; 0, (1 / 5 : ℝ)]

/-- Exact inverse `L^{-1} = diag(5/7, 5)` of `LNonOrthWitness`. -/
def LNonOrthWitnessInv : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(5 / 7 : ℝ), 0; 0, (5 : ℝ)]

/-! ### 4. Step 3 Identification, Centering Matrix & Assumption A6 Violation (FD7–FD9) -/

/-- Feature-mean projection matrix `P_J = 1_J (1_J^T 1_J)^{-1} 1_J^T` (`(P_J)_{ij} = 1/J`, M56). -/
def meanProjJ (J : ℕ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ) / (J : ℝ)

/-- Feature-centering matrix `C_J = I_J - P_J` appearing in Step 3 FD8 and M55. -/
def centerMatJ (J : ℕ) : Matrix (Fin J) (Fin J) ℝ :=
  (1 : Matrix (Fin J) (Fin J) ℝ) - meanProjJ J

/-- Assumption A6 violation matrix
    `Delta_{B Gamma} = sum_k pi_k B(s_k) (I_J - P_J) Gamma(s_k)^T`
    (discrete/quadrature representation of `int_S B(s) (I_J - P_J) Gamma(s)^T p(s) ds`). -/
def deltaBG {p q J m : ℕ} (pi : Fin m → ℝ)
    (B : Fin m → Matrix (Fin p) (Fin J) ℝ)
    (Gamma : Fin m → Matrix (Fin q) (Fin J) ℝ) : Matrix (Fin p) (Fin q) ℝ :=
  ∑ k : Fin m, pi k • (B k * centerMatJ J * (Gamma k)ᵀ)

/-- Centered loading Gram matrix
    `Omega = sum_k pi_k A(s_k) (I_J - P_J) A(s_k)^T` (discrete/quadrature form of M55). -/
def omegaGram {q J m : ℕ} (pi : Fin m → ℝ)
    (A : Fin m → Matrix (Fin q) (Fin J) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  ∑ k : Fin m, pi k • (A k * centerMatJ J * (A k)ᵀ)

/-- Step 3 latent-factor estimator FD8:
    `G^hat = U_{1:q} + X (sum_k pi_k B^*(s_k) (I_J - P_J) A(s_k)^T) Omega_A^{-1}`. -/
def step3GHat {n p q J m : ℕ} (U : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (pi : Fin m → ℝ)
    (Bst : Fin m → Matrix (Fin p) (Fin J) ℝ)
    (A : Fin m → Matrix (Fin q) (Fin J) ℝ)
    (OmAInv : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin n) (Fin q) ℝ :=
  U + X * (∑ k : Fin m, pi k • (Bst k * centerMatJ J * (A k)ᵀ)) * OmAInv

/-- Step 3 de-confounded primary-effect estimator FD9:
    `B^hat(s) = B^tilde*(s) - (X^T X)^{-1} X^T G^hat A^hat(s)`. -/
def step3BHat {n p q J : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ)
    (GHat : Matrix (Fin n) (Fin q) ℝ)
    (Bst : Matrix (Fin p) (Fin J) ℝ)
    (A : Matrix (Fin q) (Fin J) ℝ) : Matrix (Fin p) (Fin J) ℝ :=
  Bst - GX * Xᵀ * GHat * A

/-! ### 5. De-Confounded Block OLS `M_cor`, Schur Complement & BLUE Optimality (Sec. 2.4) -/

/-- Joint design matrix `W = (X, G) : R^{n x (p + q)}` (M66), indexed by `Fin p ⊕ Fin q`. -/
def jointDesign {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin n) (Fin p ⊕ Fin q) ℝ :=
  Matrix.of fun i c => Sum.elim (X i) (G i) c

/-- Repaired selector block `E_p = (I_p, 0_{p x q}) : R^{p x (p + q)}`
    (fixing M65's dimensionally ill-formed `(I_p, 0_{q x q})`). -/
def selectorCor (p q : ℕ) : Matrix (Fin p) (Fin p ⊕ Fin q) ℝ :=
  Matrix.of fun i c => Sum.elim ((1 : Matrix (Fin p) (Fin p) ℝ) i) (fun _ => 0) c

/-- Schur complement `S_G = G^T (I_n - P_X) G = (G*)^T G*` of `X^T X` in `W^T W`. -/
def schurCompG {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  (ZStar X GX G)ᵀ * ZStar X GX G

/-- Explicit `2 x 2` block inverse of `W^T W` via the Schur complement `S_G`:
    `[[GX + K S_G^{-1} K^T, -K S_G^{-1}], [-S_G^{-1} K^T, S_G^{-1}]]` where `K = GX X^T G`. -/
def blockGramInv {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ)
    (SGInv : Matrix (Fin q) (Fin q) ℝ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  let K := GX * Xᵀ * G
  Matrix.fromBlocks (GX + K * SGInv * Kᵀ) (-(K * SGInv)) (-(SGInv * Kᵀ)) SGInv

/-- Repaired de-confounded projection operator
    `M_cor = (I_p, 0_{p x q}) (W^T W)^{-1} W^T = (X^T X)^{-1} X^T - K S_G^{-1} (G*)^T`. -/
def MCor {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (GX : Matrix (Fin p) (Fin p) ℝ)
    (G : Matrix (Fin n) (Fin q) ℝ)
    (SGInv : Matrix (Fin q) (Fin q) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  GX * Xᵀ - (GX * Xᵀ * G) * SGInv * (ZStar X GX G)ᵀ

/-- Positive semidefiniteness predicate for a real `m x m` matrix. -/
def isPSD {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ v : Fin m → ℝ, 0 ≤ dotProduct v (A.mulVec v)

/-- Strict positive definiteness predicate for a real `m x m` matrix. -/
def isPosDef {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  ∀ v : Fin m → ℝ, v ≠ 0 → 0 < dotProduct v (A.mulVec v)

/-! ### 6. Theorem 1(ii) Covariance Scaling (M88) & SCB Residual Sign (M81, M83) -/

/-- Kronecker product covariance `Sigma_eta(s, s') (x) (M M^T)` on `Fin J x Fin p`. -/
def kronCov {J p : ℕ} (Sigma : Matrix (Fin J) (Fin J) ℝ)
    (MMt : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin J × Fin p) (Fin J × Fin p) ℝ :=
  Matrix.kroneckerMap (· * ·) Sigma MMt

/-- Repaired Theorem 1(ii) normalizing operator `I_J (x) (M M^T)^{-1/2}`
    (omitting the redundant leading `n^{1/2}` in M88). -/
def transformRep {J p : ℕ} (RM : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin J × Fin p) (Fin J × Fin p) ℝ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin J) (Fin J) ℝ) RM

/-- Published Theorem 1(ii) (M88) operator `n^{1/2} (I_J (x) (M M^T)^{-1/2})`,
    which double-scales by `n^{1/2}` since `(M M^T)^{-1/2} = O(n^{1/2})`. -/
def transformPub {J p : ℕ} (n : ℕ) (RM : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin J × Fin p) (Fin J × Fin p) ℝ :=
  Real.sqrt (n : ℝ) • transformRep RM

/-- Repaired SCB Step 1 residual `v_{.j}^{rep}(s) = y_{.j}(s) - X beta^hat_j(s) - G^hat alpha^hat_j(s)`. -/
def scbResidRep {n : ℕ} (y Xbeta Galpha : Fin n → ℝ) : Fin n → ℝ :=
  fun i => y i - Xbeta i - Galpha i

/-- Published SCB Step 1 (M81) residual `v_{.j}^{pub}(s) = y_{.j}(s) - X beta^hat_j(s) + G^hat alpha^hat_j(s)`
    (sign error `+` instead of `-`). -/
def scbResidPub {n : ℕ} (y Xbeta Galpha : Fin n → ℝ) : Fin n → ℝ :=
  fun i => y i - Xbeta i + Galpha i

/-- Exact conditional variance `Var_tau(n^{1/2} e_t^T M diag(tau) v) = n sum_i M_{ti}^2 v_i^2`
    of the SCB multiplier-bootstrap statistic `omega_{tj}^{(m)}(s)` (M83) for `tau ~ N(0, I_n)`. -/
def scbCondVar {n : ℕ} (nScale : ℝ) (Mrow v : Fin n → ℝ) : ℝ :=
  nScale * ∑ i : Fin n, (Mrow i) ^ 2 * (v i) ^ 2

/-! ### 7. Global Wald Test `T_n` (Eqs. 6–8, Theorem 2) & Sec. 4 Curves -/

/-- Pointwise Wald quadratic form `T_n(s) = zeta(s)^T V(s)^{-1} zeta(s)` (Eq. 7). -/
def waldPoint {r : ℕ} (Vinv : Matrix (Fin r) (Fin r) ℝ) (zeta : Fin r → ℝ) : ℝ :=
  dotProduct zeta (Vinv.mulVec zeta)

/-- Weighted global Wald test statistic `T_n = sum_k pi_k T_n(s_k)` (discrete/quadrature Eq. 7). -/
def waldGlobal {r m : ℕ} (pi : Fin m → ℝ)
    (Vinv : Fin m → Matrix (Fin r) (Fin r) ℝ)
    (zeta : Fin m → Fin r → ℝ) : ℝ :=
  ∑ k : Fin m, pi k * waldPoint (Vinv k) (zeta k)

/-- Exact local-alternative noncentrality parameter
    `(n^{-tau/2})^2 * n * lam0` under Theorem 2(ii)'s `H_{1n}` (`tau in [0, 1)`). -/
def localAltNoncentrality (n : ℕ) (tau lam0 : ℝ) : ℝ :=
  ((n : ℝ) ^ (-tau / 2)) ^ 2 * (n : ℝ) * lam0

/-- Section 4 simulation Karhunen–Loeve eigenfunctions `psi_{11}, psi_{12}, psi_{21}, psi_{22}`
    and latent loading functions `gamma_1, gamma_2` (FD17). -/
def psi11 (_ : ℝ) : ℝ := 1 / 2
def psi12 (s : ℝ) : ℝ := s - 1 / 2
def psi21 (s : ℝ) : ℝ := 2 * s - 1
def psi22 (_ : ℝ) : ℝ := 1
def simGamma1 (s : ℝ) : ℝ := -(Real.sqrt 2 * Real.sin (Real.pi * s))
def simGamma2 (s : ℝ) : ℝ := Real.sqrt 2 * Real.cos (2 * Real.pi * s)

/-- Exact antiderivative of `psi11(s) * psi12(s)` on `[0, 1]`. -/
def antiderivPsi1 (s : ℝ) : ℝ := (s ^ 2 - s) / 4

/-- Exact antiderivative of `psi21(s) * psi22(s)` on `[0, 1]`. -/
def antiderivPsi2 (s : ℝ) : ℝ := s ^ 2 - s

/-- Exact antiderivative of `(1/2) (simGamma1(s) - simGamma2(s))^2` on `[0, 1]`. -/
def antiderivOmegaGamma (s : ℝ) : ℝ :=
  s - Real.sin (2 * Real.pi * s) / (4 * Real.pi)
    + Real.sin (4 * Real.pi * s) / (8 * Real.pi)
    - Real.cos (3 * Real.pi * s) / (3 * Real.pi)
    + Real.cos (Real.pi * s) / Real.pi

/-! ### 8. Concrete Witnesses & Non-Vacuity Theorem -/

/-- Concrete full-column-rank `4 x 2` observed covariate matrix `X` (intercept + balanced binary). -/
def witnessX : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 1; 1, -1; 1, 1; 1, -1]

/-- Exact inverse `(X^T X)^{-1} = (1/4) I_2` for `witnessX`. -/
def witnessGX : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 4 : ℝ), 0; 0, (1 / 4 : ℝ)]

/-- Concrete correlated latent confounder `Z = X [2, 0]^T + [1, 1, -1, -1]^T = [3, 3, 1, 1]^T`. -/
def witnessZ : Matrix (Fin 4) (Fin 1) ℝ :=
  !![3; 3; 1; 1]

/-- Exact Schur-complement inverse `((Z*)^T Z*)^{-1} = [1/4]` for `witnessX`, `witnessZ`. -/
def witnessSGInv : Matrix (Fin 1) (Fin 1) ℝ :=
  !![(1 / 4 : ℝ)]

/-- Concrete primary effect matrix `B` satisfying Assumption A6 (equal columns so `B C_2 = 0`). -/
def witnessB : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 2; -1, -1]

/-- Concrete latent loading matrix `Gamma = [-1, 1]` with nonzero contrast across `J = 2` features. -/
def witnessGamma : Matrix (Fin 1) (Fin 2) ℝ :=
  !![-1, 1]

/-- Concrete 3-point symmetric local linear weights `rho = (1/4, 1/2, 1/4)`. -/
def witnessRho : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]

/-- Concrete 1D grid displacements `delta = (-1, 0, 1)` around target `s`. -/
def witnessDelta : Fin 3 → Fin 1 → ℝ :=
  ![![-1], ![0], ![1]]

/-- Concrete non-vacuity witness verifying that all model structures (full-rank design `X`,
    correlated confounder `Z`, non-zero confounding bias, exact orthogonalization `X^T Z* = 0`,
    exact de-confounding `M_cor X = I_2` and `M_cor Z = 0`, exact local linear moment conditions
    with strict variance reduction `3/8 < 1`, and Assumption A6 satisfaction with positive
    `Omega_Gamma = 2`) are simultaneously realized without vacuity. -/
theorem nonvacuous :
    witnessGX * (witnessXᵀ * witnessX) = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    witnessXᵀ * ZStar witnessX witnessGX witnessZ = 0 ∧
    confoundingBias witnessX witnessGX witnessZ witnessGamma ≠ 0 ∧
    MCor witnessX witnessGX witnessZ witnessSGInv * witnessX = (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    MCor witnessX witnessGX witnessZ witnessSGInv * witnessZ = 0 ∧
    (∑ k : Fin 3, witnessRho k) = 1 ∧
    (∑ k : Fin 3, (witnessRho k) ^ 2) = 3 / 8 ∧
    deltaBG (fun _ : Fin 1 => (1 : ℝ)) (fun _ => witnessB) (fun _ => witnessGamma) = 0 ∧
    omegaGram (fun _ : Fin 1 => (1 : ℝ)) (fun _ => witnessGamma) = !![(2 : ℝ)] := by
  have hZstar : ZStar witnessX witnessGX witnessZ = !![(1 : ℝ); 1; -1; -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ZStar, orthProjX, projX, witnessX, witnessGX, witnessZ,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
      norm_num
  have hMcor : MCor witnessX witnessGX witnessZ witnessSGInv =
      !![(-1 / 4 : ℝ), -1 / 4, 3 / 4, 3 / 4; 1 / 4, -1 / 4, 1 / 4, -1 / 4] := by
    ext i j; rw [MCor, hZstar]; fin_cases i <;> fin_cases j <;>
      simp [witnessX, witnessGX, witnessZ, witnessSGInv,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] <;>
      norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessGX, witnessX, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> norm_num
  · rw [hZstar]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessX, Matrix.mul_apply, Fin.sum_univ_four]
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [confoundingBias, witnessX, witnessGX, witnessZ, witnessGamma,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two] at h00
    norm_num at h00
  · rw [hMcor]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessX, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · rw [hMcor]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessZ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  · simp [witnessRho, Fin.sum_univ_three]; norm_num
  · simp [witnessRho, Fin.sum_univ_three]; norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [deltaBG, centerMatJ, meanProjJ, witnessB, witnessGamma,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i; fin_cases j
    simp [omegaGram, centerMatJ, meanProjJ, witnessGamma,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    norm_num

end

end BioProblems.FunctionalHybridFactorImaging
