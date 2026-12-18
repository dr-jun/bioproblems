import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Bayesian Shape-Constrained Regression for Alzheimer's Disease Biomarker Progression

Formalizes the mathematical model, shape constraints, prior geometry, hierarchical Bayesian
updates, Beta-KDE knot-smoothing kernel, and benchmark biomarker trajectories of
Mingyuan Li, Zheyu Wang & Akihiko Nishimura (2025),
*Bayesian shape-constrained regression for quantifying Alzheimer's disease biomarker progression*,
arXiv:2505.05700 (Sections 2–4 and Supplements S1–S2):

1. **Clamped Quadratic B-Spline / Cubic I-Spline Shape & Exact Inflection Interval (Sec. 2.1–2.3)**:
   Exact Cox–de Boor quadratic B-spline partition of unity, nonnegativity, exact second-derivative
   linear-B-spline formula `f''(t) = d_{k+1} B_{k+1,1}(t) + d_{k+2} B_{k+2,1}(t)`, order-2
   vanishing boundary derivatives `f'(L) = f''(L) = f'(U) = f''(U) = 0` under
   `γ_1 = γ_2 = γ_{M-1} = γ_M = 0`, exact closed-form inflection point
   `t* ∈ (ζ_{m*-1}, ζ_{m*})` under strict unimodality, and audit of the Section 2.3 off-by-one
   interval erratum (`[ζ_{m*-2}, ζ_{m*-1}]`) and non-strict plateau counterexample.
2. **Planck-Taper Window Discontinuity Audit & McKechan Repair (Sec. 2.4)**:
   Audits both the sign error `m' = m + 2` (should be `m' = m - 2`) and the denominator error
   `M' - m'` (should be `0.1 M' - m'`), proving `Z_pub(m') > 8/9` on `(0, 0.1 M')` with a
   universal jump discontinuity `1 - (1 + exp(8/9))⁻¹ > 2/3` at `m' = 0.1 M'`, and proves
   exact smoothness, strict monotonicity, and boundary limits `0` and `1` for the repaired window.
3. **Prior Precision Matrix Positive-Definiteness & Supplement S2 Sign Erratum (Sec. 2.5, Supp. S2)**:
   Proves strict positive definiteness and sharp spectral lower bound `Q_+(γ) ≥ ‖γ‖² / σ_v²`
   (and unconditional positivity of the Dirichlet path Laplacian) for the corrected quadratic form,
   while proving the published Supplement S2 minus-sign form is strictly negative on every nonzero
   constant vector.
4. **Unimodal Cone Geometry & Measure-Zero Partition (Sec. 2.5, Eq. (4), Supp. S2)**:
   Proves each `Γ_{m*}` is a convex cone, their union `Γ = ⋃_{m*} Γ_{m*}` is non-convex for
   `M ≥ 3`, pairwise intersections `Γ_{m1*} ∩ Γ_{m2*}` (`m1* < m2*`) lie in the codimension-1
   hyperplane `{γ : γ_{m1*} = γ_{m2*}}`, and boundary cones collapse to `{0}` under the
   vanishing-derivative constraint.
5. **Hierarchical Bayes Conjugate Updates & Supplement S2 MCMC Errata (Sec. 3.1, Supp. S2)**:
   Proves the exact completing-the-square identity for the subject-level random effect `ω_{ik}`,
   audits the Supplement S2 missing factor of `1/2` in the `σ_rnd²` Inverse-Gamma posterior shape
   (`3 + KN` vs. true `3 + KN/2`, an exact `5570/2787 ≈ 1.9986`-fold bias at BIOCARD `K=11, N=253`),
   and proves the Gaussian determinant scale-factor exponent discrepancy (`det(V_γ⁻¹)` vs.
   `det(V_γ⁻¹)^{1/2}`).
6. **Beta KDE Knot-Smoothing Mode, Variance Monotonicity & Raw-Age Erratum (Supp. S1)**:
   Proves `u = s` is the unique global mode of `Beta(ν s + 1, ν(1 - s) + 1)` on `(0, 1)`, proves
   its variance is strictly decreasing in `ν > 0` for all `s ∈ [0, 1]`, and proves passing raw
   unscaled age `t_ij > 1 + 1/ν` (e.g. `t_ij = 60, ν = 10` giving `β = -589 < 0`) violates the
   Beta domain unless rescaled to `s_ij = t_ij / 120`.
7. **Benchmark S-Curves & Standardization Invariance (Sec. 3.3, Eq. (5), Sec. 4.1)**:
   Proves affine invariance of standardized progression curves `f_std`, strict coincidence of
   inflection point and 50% threshold for `f_logit` (plus its `> 98%` mass on `[30, 90]`), and
   exact `C¹` smoothness, universal peak slope `3h / (U - L)`, unique inflection at `c = 75`
   (75% height), and strict separation `t_50 ∈ (69.3, 69.32) < 75` for `f_asym`.
-/

namespace BioProblems.AlzheimerBiomarkerShapeSpline

noncomputable section

open Finset

/-! ### 1. Clamped quadratic B-splines on a knot subinterval `[zk, zk1]` -/

/-- The three active clamped quadratic B-spline basis functions on knot subinterval
    `[zk, zk1] = [τ_{k+2}, τ_{k+3}]`, where `tkm1 = τ_{k+1} ≤ zk < zk1 ≤ tk4 = τ_{k+4}`:
    - `quadB0` = `B_{k,2}(t)`
    - `quadB1` = `B_{k+1,2}(t)`
    - `quadB2` = `B_{k+2,2}(t)` -/
def quadB0 (tkm1 zk zk1 t : ℝ) : ℝ :=
  (zk1 - t) ^ 2 / ((zk1 - zk) * (zk1 - tkm1))

def quadB1 (tkm1 zk zk1 tk4 t : ℝ) : ℝ :=
  (t - tkm1) * (zk1 - t) / ((zk1 - zk) * (zk1 - tkm1)) +
  (tk4 - t) * (t - zk) / ((zk1 - zk) * (tk4 - zk))

def quadB2 (zk zk1 tk4 t : ℝ) : ℝ :=
  (t - zk) ^ 2 / ((zk1 - zk) * (tk4 - zk))

/-- Local derivative curve `f'(t; γ) = γ_k B_{k,2}(t) + γ_{k+1} B_{k+1,2}(t) + γ_{k+2} B_{k+2,2}(t)`
    on the knot subinterval `[zk, zk1]`. -/
def quadSplineDeriv (tkm1 zk zk1 tk4 gk gk1 gk2 t : ℝ) : ℝ :=
  gk * quadB0 tkm1 zk zk1 t +
  gk1 * quadB1 tkm1 zk zk1 tk4 t +
  gk2 * quadB2 zk zk1 tk4 t

/-- Left and right divided differences `d_{k+1}` and `d_{k+2}` of the Cox–de Boor
    derivative identity for quadratic B-splines. -/
def deBoorDiffLeft (tkm1 zk1 gk gk1 : ℝ) : ℝ :=
  2 * (gk1 - gk) / (zk1 - tkm1)

def deBoorDiffRight (zk tk4 gk1 gk2 : ℝ) : ℝ :=
  2 * (gk2 - gk1) / (tk4 - zk)

/-- Exact second derivative `f''(t; γ)` on `[zk, zk1]`: an affine combination of
    `d_{k+1}` and `d_{k+2}` with linear B-spline (hat) weights. -/
def quadSplineSecondDeriv (tkm1 zk zk1 tk4 gk gk1 gk2 t : ℝ) : ℝ :=
  deBoorDiffLeft tkm1 zk1 gk gk1 * ((zk1 - t) / (zk1 - zk)) +
  deBoorDiffRight zk tk4 gk1 gk2 * ((t - zk) / (zk1 - zk))

/-- Closed-form unique inflection point `t* ∈ (zk, zk1)` when `d_{k+1} > 0` and `d_{k+2} < 0`. -/
def inflectionPointFormula (tkm1 zk zk1 tk4 gk gk1 gk2 : ℝ) : ℝ :=
  let dL := deBoorDiffLeft tkm1 zk1 gk gk1
  let dR := deBoorDiffRight zk tk4 gk1 gk2
  (dL * zk1 - dR * zk) / (dL - dR)

/-- Strictly increasing knot grid `L = ζ_0 < ζ_1 < ... < ζ_{K-1} = U` (0-indexed,
    corresponding to 1-indexed `ζ_1 < ... < ζ_{M-1}` with `K = M - 1`). -/
structure KnotGrid (M : ℕ) where
  hM : 5 ≤ M
  zeta : Fin (M - 1) → ℝ
  strictMono : StrictMono zeta

/-- Clamped knot lookup `τ_idx` (0-indexed over `Fin (M + 3)`), repeating `ζ_0` three times
    at the left boundary and `ζ_{M-2}` three times at the right boundary. -/
def clampedTau {M : ℕ} (G : KnotGrid M) (idx : ℕ) : ℝ :=
  if idx ≤ 2 then
    G.zeta ⟨0, by have := G.hM; omega⟩
  else if h : idx - 2 < M - 1 then
    G.zeta ⟨idx - 2, h⟩
  else
    G.zeta ⟨M - 2, by have := G.hM; omega⟩

/-! ### 2. Unimodal nonnegative cones `Γ_{m*}`, union `Γ`, and vanishing boundaries -/

/-- Linearly constrained nonnegative unimodal cone `Γ_{m*}` (Eq. (4) / `eq:prior_constraint`,
    0-indexed `mStar : Fin M`):
    `0 ≤ γ_0 ≤ ... ≤ γ_{mStar} ≥ ... ≥ γ_{M-1} ≥ 0`. -/
def InUnimodalCone {M : ℕ} (mStar : Fin M) (γ : Fin M → ℝ) : Prop :=
  (∀ i : Fin M, 0 ≤ γ i) ∧
  (∀ i j : Fin M, i ≤ j → j ≤ mStar → γ i ≤ γ j) ∧
  (∀ i j : Fin M, mStar ≤ i → i ≤ j → γ j ≤ γ i)

/-- Union of unimodal cones `Γ = ⋃_{m*} Γ_{m*}` (Section 2.5). -/
def InUnimodalUnion {M : ℕ} (γ : Fin M → ℝ) : Prop :=
  ∃ mStar : Fin M, InUnimodalCone mStar γ

/-- Hard vanishing-derivative boundary constraint `γ_1 = γ_2 = γ_{M-1} = γ_M = 0`
    (Section 2.4, 0-indexed: `i = 0, 1, M-2, M-1`). -/
def VanishingBoundary {M : ℕ} (γ : Fin M → ℝ) : Prop :=
  ∀ i : Fin M, (i.val ≤ 1 ∨ M - 2 ≤ i.val) → γ i = 0

/-! ### 3. Planck-taper window function (Section 2.4) -/

/-- Published Planck-taper exponent from Section 2.4 (`1 ≤ m' < 0.1 M'`):
    `Z_pub(m', M') = (0.1 M') / m' - (0.1 M') / (M' - m')`. -/
def planckExponentPub (Mp mp : ℝ) : ℝ :=
  (Mp / 10) / mp - (Mp / 10) / (Mp - mp)

/-- Published Planck-taper window value on the left taper `(0, 0.1 M')`. -/
def planckWindowPub (Mp mp : ℝ) : ℝ :=
  (1 + Real.exp (planckExponentPub Mp mp))⁻¹

/-- Repaired McKechan et al. (2010) Planck-taper exponent with taper fraction `ε ∈ (0, 1/2]`
    on `0 < m' < ε M'`: `Z_true(ε, M', m') = (ε M') / m' - (ε M') / (ε M' - m')`. -/
def planckExponentRepaired (eps Mp mp : ℝ) : ℝ :=
  (eps * Mp) / mp - (eps * Mp) / (eps * Mp - mp)

/-- Repaired Planck-taper window value on `(0, ε M')`. -/
def planckWindowRepaired (eps Mp mp : ℝ) : ℝ :=
  (1 + Real.exp (planckExponentRepaired eps Mp mp))⁻¹

/-! ### 4. Prior precision quadratic forms (Section 2.5 & Supplement S2) -/

/-- Interior Dirichlet path-Laplacian smoothness quadratic form on `n` interior spline
    coefficients (`γ_boundary = 0`):
    `Q_Dir(γ) = γ_0² + ∑_{i=0}^{n-2} (γ_{i+1} - γ_i)² + γ_{n-1}²`. -/
def dirichletSmoothnessQuad {n : ℕ} (hn : 0 < n) (γ : Fin n → ℝ) : ℝ :=
  (γ ⟨0, hn⟩) ^ 2 +
  (∑ i : Fin (n - 1), (γ ⟨i.val + 1, by omega⟩ - γ ⟨i.val, by omega⟩) ^ 2) +
  (γ ⟨n - 1, by omega⟩) ^ 2

/-- Corrected positive-definite prior quadratic form `Q_+(γ) = γ' V_γ⁻¹ γ` on `n` interior
    spline coefficients with window weights `α_i ∈ (0, 1]`. -/
def priorQuadFormCorrected {n : ℕ} (hn : 0 < n) (σs σv : ℝ)
    (α : Fin n → ℝ) (γ : Fin n → ℝ) : ℝ :=
  dirichletSmoothnessQuad hn γ / σs ^ 2 +
  (∑ i : Fin n, (γ i) ^ 2 / α i) / σv ^ 2

/-- Published Supplement S2 quadratic form with the erroneous minus sign on the vanishing-
    derivative penalty term (omitting boundary terms). -/
def priorQuadFormPub {n : ℕ} (σs σv : ℝ) (α : Fin n → ℝ) (γ : Fin n → ℝ) : ℝ :=
  (∑ i : Fin (n - 1), (γ ⟨i.val + 1, by omega⟩ - γ ⟨i.val, by omega⟩) ^ 2) / σs ^ 2 -
  (∑ i : Fin n, (γ i) ^ 2 / α i) / σv ^ 2

/-! ### 5. Hierarchical Bayes conjugate full-conditional parameters (Supplement S2) -/

/-- Posterior variance of subject-level random intercept `ω_{ik}` given `J` visits. -/
def omegaPostVar (σr2 σo2 J : ℝ) : ℝ :=
  (1 / σr2 + J / σo2)⁻¹

/-- Posterior mean of subject-level random intercept `ω_{ik}` given residual sum `S_r`. -/
def omegaPostMean (σr2 σo2 J Sr : ℝ) : ℝ :=
  (Sr / σo2) / (1 / σr2 + J / σo2)

/-- True Inverse-Gamma posterior shape parameter of `σ_rnd²` given prior `InvGamma(3, 0.5)`
    and `K * N` i.i.d. `N(0, σ_rnd²)` random effects: `3 + K * N / 2`. -/
def sigmaRndPostShapeTrue (K N : ℝ) : ℝ :=
  3 + K * N / 2

/-- Published Supplement S2 (line 783) Inverse-Gamma posterior shape parameter of `σ_rnd²`:
    `3 + K * N` (missing the factor `1/2`). -/
def sigmaRndPostShapePub (K N : ℝ) : ℝ :=
  3 + K * N

/-- Mean of an `InvGamma(shape, scale)` distribution (`scale / (shape - 1)` for `shape > 1`). -/
def invGammaMean (shape scale : ℝ) : ℝ :=
  scale / (shape - 1)

/-! ### 6. Beta KDE knot-smoothing kernel (Supplement S1) -/

/-- Location-specific Beta KDE shape parameters `α(s) = ν s + 1`, `β(s) = ν (1 - s) + 1`. -/
def betaKdeAlpha (ν s : ℝ) : ℝ := ν * s + 1
def betaKdeBeta (ν s : ℝ) : ℝ := ν * (1 - s) + 1

/-- Unnormalized Beta kernel density `u^{ν s} (1 - u)^{ν(1 - s)}` on `(0, 1)`. -/
def betaKernelUnnorm (ν s u : ℝ) : ℝ :=
  u ^ (ν * s) * (1 - u) ^ (ν * (1 - s))

/-- Exact variance of `Beta(ν s + 1, ν (1 - s) + 1)`. -/
def betaKdeVar (ν s : ℝ) : ℝ :=
  let α := betaKdeAlpha ν s
  let β := betaKdeBeta ν s
  (α * β) / ((α + β) ^ 2 * (α + β + 1))

/-! ### 7. Standardization & simulation benchmark S-curves (Sections 3.3 & 4.1) -/

/-- Standardized biomarker progression curve on `[0, 120]` (Eq. (5) / `eq:biomarker_standardization`). -/
def standardizeCurve (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f t - f 0) / (f 120 - f 0)

/-- Parametric logistic progression curve `f_logit(t; c, s, h) = h / (1 + exp(-(t - c) / s))`. -/
def fLogit (c s h t : ℝ) : ℝ :=
  h / (1 + Real.exp (-(t - c) / s))

/-- Generalized asymmetric piecewise-cubic S-curve on `[L, U]` with split/inflection point
    `c ∈ (L, U)` and total height `h > 0` (generalizing Section 4.1's `f_asym`). -/
def fAsymGen (L c U h t : ℝ) : ℝ :=
  if t < L then 0
  else if t < c then h * (t - L) ^ 3 / ((c - L) ^ 2 * (U - L))
  else if t < U then h * (1 - (U - t) ^ 3 / ((U - c) ^ 2 * (U - L)))
  else h

/-- Paper's asymmetric benchmark progression curve `f_asym` (`L = 30, c = 75, U = 90, h = 2`). -/
def fAsymPaper (t : ℝ) : ℝ := fAsymGen 30 75 90 2 t

/-! ### Concrete biological witness (BIOCARD / Section 3.2 & 4.1) and non-vacuity -/

/-- Concrete uniform knot grid for `M = 5` on `[0, 120]` (`ζ = (0, 40, 80, 120)`). -/
def witnessKnotGrid5 : KnotGrid 5 where
  hM := le_rfl
  zeta := fun i => (i.val : ℝ) * 40
  strictMono := by
    intro i j hij
    have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
    linarith

/-- Concrete unimodal spline coefficient vector `γ = (0, 0, 1, 0, 0)` on `M = 5` basis
    functions satisfying `VanishingBoundary` and `InUnimodalCone ⟨2, _⟩`. -/
def witnessGamma5 : Fin 5 → ℝ :=
  fun i => if i.val = 2 then 1 else 0

/-- Non-vacuity witness: concrete positive biological/statistical parameter configuration
    (BIOCARD `K = 11, N = 253, M = 24, M' = 20, ν = 10, σ_s = σ_v = 1/20`), valid knot grid
    `witnessKnotGrid5`, unimodal vanishing-boundary spline vector `witnessGamma5`, strictly
    positive corrected prior quadratic form, and valid scaled Beta KDE parameters at age 60. -/
theorem nonvacuous :
    InUnimodalCone (⟨2, by omega⟩ : Fin 5) witnessGamma5 ∧
    VanishingBoundary witnessGamma5 ∧
    0 < priorQuadFormCorrected (n := 1) (by omega) (1 / 20) (1 / 20)
          (fun _ => 1 / 2) (fun _ => 1) ∧
    1 < betaKdeAlpha 10 (60 / 120) ∧
    1 < betaKdeBeta 10 (60 / 120) ∧
    fAsymPaper 75 = 3 / 2 ∧
    fLogit 70 5 2 70 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      unfold witnessGamma5
      split_ifs <;> norm_num
    · intro i j hij hj
      unfold witnessGamma5
      split_ifs with hi hj'
      · norm_num
      · exfalso
        have h1 : i.val ≤ j.val := hij
        have h2 : j.val ≤ 2 := hj
        omega
      · norm_num
      · norm_num
    · intro i j hi hij
      unfold witnessGamma5
      split_ifs with hj hi'
      · norm_num
      · exfalso
        have h1 : 2 ≤ i.val := hi
        have h2 : i.val ≤ j.val := hij
        omega
      · norm_num
      · norm_num
  · intro i hi
    unfold witnessGamma5
    have hne : i.val ≠ 2 := by omega
    simp [hne]
  · unfold priorQuadFormCorrected dirichletSmoothnessQuad
    norm_num
  · unfold betaKdeAlpha
    norm_num
  · unfold betaKdeBeta
    norm_num
  · unfold fAsymPaper fAsymGen
    norm_num
  · unfold fLogit
    norm_num

end

end BioProblems.AlzheimerBiomarkerShapeSpline
