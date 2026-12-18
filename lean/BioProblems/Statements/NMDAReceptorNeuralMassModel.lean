import Mathlib

/-!
# Next-Generation Neural Mass Model with Nonlinear NMDA Magnesium Block: Lorentzian Reduction, Kuramoto Conformal Map, and Published-Equation Audits

Source: Sheheitli H, Jirsa V (2024),
*Incorporating slow NMDA-type receptors with nonlinear voltage-dependent magnesium block in a
next generation neural mass model: derivation and dynamics*,
*Journal of Computational Neuroscience* **52**(3), 207–222,
`DOI:10.1007/s10827-024-00874-2` (`PMC11327200`, `PMID:38967732`).

We formalize four core mathematical components of the Sheheitli–Jirsa neural mass model,
including formal audits of four distinct published errata in Section 2 and Section 3:

1. **Nonlinear Voltage-Dependent `Mg²⁺` Block & NMDA Current (`TargetMagnesiumBlockAndNMDACurrent`)**:
   For the Jahr–Stevens `Mg²⁺` block `B(V) = (1 + (mg₀ / k₀) exp(V / V₀))⁻¹` with `mg₀, k₀ > 0`
   and `V₀ < 0` (`1/V₀ = -0.062 mV⁻¹`), prove `0 < B(V) < 1`, exact `HasDerivAt`, strict
   monotonicity `B'(V) > 0` (voltage-gated coincidence detector), and for the dimensionless NMDA
   current `f_N(v) = (e_N - v) / (1 + c exp(-γ (v - 1)))` (`c, γ > 0`), prove exact sign flip at
   reversal `v = e_N`, exact `HasDerivAt`, and strictly negative slope `f_N'(e_N) < 0` at reversal.
2. **Lorentzian Continuity-Equation Reduction & Sign-Erratum Audit (`TargetLorentzianContinuityAudit`)**:
   Section 2 prints the Lorentzian ansatz with a minus sign in the denominator:
   `ρ_pub(v) = x / (π ((v - y)² - x²))` (and `g_pub(η) = Δ / (π ((η - η̄)² - Δ²))`), and prints
   `∂v̇/∂v = 2v - α - g_A - g_G - g_N ∂f_N/∂v` (wrong sign on `g_N`). We prove:
   - For all `x > 0` and `|v - y| < x`, `ρ_pub(v) < 0` (at center `v = y`, `ρ_pub(y) = -1/(πx) < 0`),
     violating non-negativity of a probability density, whereas the true Cauchy–Lorentz density
     `ρ_true(v) = x / (π ((v - y)² + x²))` is strictly positive everywhere;
   - Under the exact quadratic velocity `v̇ = c₂ v² + c₁ v + c₀` (`c₂ = 1 + g_N p₂`,
     `c₁ = -α - g_A - g_G + g_N p₁`), the true derivative is `2 c₂ v + c₁` (`+g_N ∂f_N/∂v`) and the
     Montbrió–Ott–Antonsen flow `ẋ = c₁ x + 2 c₂ x y`, `ẏ = c₁ y + c₂ (y² - x²) + c₀` annihilates
     the true continuity residual identically (`∂_t ρ_true + ∂_v (ρ_true v̇) = 0`), whereas the
     printed minus-sign density leaves an exact nonzero numerator residual `4 x³ (y - v) c₂`.
3. **Conformal Kuramoto Order Parameter Map (`TargetKuramotoConformalBijection`)**:
   For `W = π r + i v` and `Z = (1 - W̄)/(1 + W̄)`, prove the exact modulus identity
   `1 - |Z|² = 4 π r / ((1 + π r)² + v²)`, showing `r > 0 ↔ |Z| < 1` (open unit disk),
   `r = 0 ↔ |Z| = 1` (full synchrony), and `Z = 0 ↔ (r = 1/π ∧ v = 0)` (complete asynchrony).
4. **Published Cortical Fit Sign Erratum & Synaptic Timescale Audit (`TargetCorticalPiecewiseSignAudit`)**:
   Section 3.1 prints `b₂ = +1.158` instead of `-1.158` for the cortical piecewise-quadratic NMDA
   fit (`V_r = -82.66 mV`), violating continuity at both knots (`v₀ = 0.582`, `v₁ = 1.112`) and
   reversal (`v = 1`): `b_pub(1) = 2.321` vs `b_fix(1) = 0.005`, jump `> 0.78` at `v₀` and `> 2.86`
   at `v₁` vs `< 0.0003` after restoring `-1.158`. Also proves Eqs. (4d)/(5d)'s typo `τ_A` for `τ_N`
   distorts NMDAR decay speed by `160 / 6 = 80 / 3 > 26`.
-/

noncomputable section

namespace BioProblems.Statements.NMDAReceptorNeuralMassModel

/-- Dimensional Jahr–Stevens nonlinear `Mg²⁺` block `B(V)`. -/
def mgBlock (mg0 k0 v0 V : ℝ) : ℝ :=
  (1 + (mg0 / k0) * Real.exp (V / v0))⁻¹

/-- Exact derivative `B'(V)` of the `Mg²⁺` block. -/
def mgBlockDeriv (mg0 k0 v0 V : ℝ) : ℝ :=
  -((mg0 / k0) * (1 / v0) * Real.exp (V / v0)) / (1 + (mg0 / k0) * Real.exp (V / v0)) ^ 2

/-- Dimensionless nonlinear NMDA current `f_N(v) = (e_N - v) / (1 + c exp(-γ (v - 1)))`. -/
def fNMDA (eN c gamma v : ℝ) : ℝ :=
  (eN - v) * (1 + c * Real.exp (-gamma * (v - 1)))⁻¹

/-- Exact derivative `f_N'(v)` (matching Sec. 2). -/
def fNMDADeriv (eN c gamma v : ℝ) : ℝ :=
  -(1 + c * Real.exp (-gamma * (v - 1)))⁻¹ +
    c * gamma * (eN - v) * Real.exp (-gamma * (v - 1)) /
      (1 + c * Real.exp (-gamma * (v - 1))) ^ 2

/-- True Cauchy–Lorentz membrane-potential density vs published minus-sign typo. -/
def lorentzTrue (x y v : ℝ) : ℝ :=
  x / (Real.pi * ((v - y) ^ 2 + x ^ 2))

def lorentzPrinted (x y v : ℝ) : ℝ :=
  x / (Real.pi * ((v - y) ^ 2 - x ^ 2))

/-- Algebraic numerator of `π · ((v-y)² + x²)² · (∂_t ρ_true + ∂_v (ρ_true · (c₂ v² + c₁ v + c₀)))`. -/
def contResidualTrueNum (c2 c1 c0 x y v dx dy : ℝ) : ℝ :=
  let D := (v - y) ^ 2 + x ^ 2
  let vdot := c2 * v ^ 2 + c1 * v + c0
  let dvdot := 2 * c2 * v + c1
  (dx * D + x * (2 * (v - y) * dy - 2 * x * dx)) +
    (x * dvdot * D - 2 * x * (v - y) * vdot)

/-- Algebraic numerator of `π · ((v-y)² - x²)² · (∂_t ρ_pub + ∂_v (ρ_pub · (c₂ v² + c₁ v + c₀)))`. -/
def contResidualPrintedNum (c2 c1 c0 x y v dx dy : ℝ) : ℝ :=
  let D := (v - y) ^ 2 - x ^ 2
  let vdot := c2 * v ^ 2 + c1 * v + c0
  let dvdot := 2 * c2 * v + c1
  (dx * D + x * (2 * (v - y) * dy + 2 * x * dx)) +
    (x * dvdot * D - 2 * x * (v - y) * vdot)

/-- Real and imaginary parts of the Kuramoto conformal map `Z = (1 - W̄) / (1 + W̄)` for `W = π r + i v`. -/
def kuramotoRe (r v : ℝ) : ℝ :=
  (1 - (Real.pi * r) ^ 2 - v ^ 2) / ((1 + Real.pi * r) ^ 2 + v ^ 2)

def kuramotoIm (r v : ℝ) : ℝ :=
  (2 * v) / ((1 + Real.pi * r) ^ 2 + v ^ 2)

def kuramotoNormSq (r v : ℝ) : ℝ :=
  kuramotoRe r v ^ 2 + kuramotoIm r v ^ 2

/-- Cortical piecewise-quadratic NMDA polynomials (`V_r = -82.66 mV`, Sec. 3.1). -/
def corticalA (v : ℝ) : ℝ :=
  (27 : ℝ) / 1000 + (106 / 1000) * v + (89 / 1000) * v ^ 2

def corticalB (b2 v : ℝ) : ℝ :=
  -(396 : ℝ) / 1000 + (1559 / 1000) * v + b2 * v ^ 2

def corticalC (v : ℝ) : ℝ :=
  (1038 : ℝ) / 1000 - (1018 / 1000) * v

/-- Target 1: Nonlinear `Mg²⁺` block monotonicity & dimensionless NMDA current calculus. -/
def TargetMagnesiumBlockAndNMDACurrent : Prop :=
  (∀ mg0 k0 v0 V : ℝ, 0 < mg0 → 0 < k0 → v0 < 0 →
    0 < mgBlock mg0 k0 v0 V ∧ mgBlock mg0 k0 v0 V < 1 ∧
    HasDerivAt (mgBlock mg0 k0 v0) (mgBlockDeriv mg0 k0 v0 V) V ∧
    0 < mgBlockDeriv mg0 k0 v0 V) ∧
  (∀ eN c gamma v : ℝ, 0 < c → 0 < gamma →
    fNMDA eN c gamma eN = 0 ∧
    (0 < fNMDA eN c gamma v ↔ v < eN) ∧
    (fNMDA eN c gamma v < 0 ↔ eN < v) ∧
    HasDerivAt (fNMDA eN c gamma) (fNMDADeriv eN c gamma v) v ∧
    fNMDADeriv eN c gamma eN < 0)

/-- Target 2: True Lorentzian continuity-equation reduction & published minus-sign refutation. -/
def TargetLorentzianContinuityAudit : Prop :=
  (∀ x y v : ℝ, 0 < x → 0 < lorentzTrue x y v ∧ lorentzTrue x y y = 1 / (Real.pi * x)) ∧
  (∀ x y v : ℝ, 0 < x → |v - y| < x → lorentzPrinted x y v < 0) ∧
  (∀ x y : ℝ, 0 < x → lorentzPrinted x y y = -1 / (Real.pi * x)) ∧
  (∀ c2 c1 c0 x y v : ℝ,
    let dx := c1 * x + 2 * c2 * x * y
    let dy := c1 * y + c2 * (y ^ 2 - x ^ 2) + c0
    contResidualTrueNum c2 c1 c0 x y v dx dy = 0 ∧
    contResidualPrintedNum c2 c1 c0 x y v dx dy = 4 * x ^ 3 * (y - v) * c2) ∧
  (∀ c2 c1 c0 x y v : ℝ, 0 < x → v ≠ y → c2 ≠ 0 →
    let dx := c1 * x + 2 * c2 * x * y
    let dy := c1 * y + c2 * (y ^ 2 - x ^ 2) + c0
    contResidualPrintedNum c2 c1 c0 x y v dx dy ≠ 0)

/-- Target 3: Exact Kuramoto order-parameter conformal mapping from `{r ≥ 0}` to the unit disk. -/
def TargetKuramotoConformalBijection : Prop :=
  ∀ r v : ℝ, 0 ≤ r →
    1 - kuramotoNormSq r v = (4 * Real.pi * r) / ((1 + Real.pi * r) ^ 2 + v ^ 2) ∧
    (0 < r → kuramotoNormSq r v < 1) ∧
    (r = 0 → kuramotoNormSq r v = 1) ∧
    ((kuramotoRe r v = 0 ∧ kuramotoIm r v = 0) ↔ (r = 1 / Real.pi ∧ v = 0))

/-- Target 4: Cortical NMDA piecewise-fit sign erratum (`b₂ = +1.158` vs `-1.158`) & `τ_N / τ_A` ratio. -/
def TargetCorticalPiecewiseSignAudit : Prop :=
  let v0 : ℝ := 582 / 1000
  let v1 : ℝ := 1112 / 1000
  let b2Pub : ℝ := 1158 / 1000
  let b2Fix : ℝ := -1158 / 1000
  -- At reversal v = 1 (exact f_N(1) = 0): published error > 2.32, corrected error = 0.005
  |corticalB b2Pub 1| = 2321 / 1000 ∧
  |corticalB b2Fix 1| = 5 / 1000 ∧
  -- At left knot v₀ = 0.582: published discontinuity > 0.78, corrected mismatch < 0.0003
  (78 / 100 : ℝ) < |corticalB b2Pub v0 - corticalA v0| ∧
  |corticalB b2Fix v0 - corticalA v0| < (3 / 10000 : ℝ) ∧
  -- At right knot v₁ = 1.112: published discontinuity > 2.86, corrected mismatch < 0.0003
  (286 / 100 : ℝ) < |corticalB b2Pub v1 - corticalC v1| ∧
  |corticalB b2Fix v1 - corticalC v1| < (3 / 10000 : ℝ) ∧
  -- Synaptic timescale ratio τ_N / τ_A = 160 ms / 6 ms = 80/3 > 26 (Eqs. 4d & 5d typo audit)
  (160 : ℝ) / 6 = 80 / 3 ∧ (26 : ℝ) < (160 : ℝ) / 6

/-- Non-vacuity witness using the physiological Jahr–Stevens parameters (`mg₀=1, k₀=3.57, V₀=-1/0.062`). -/
theorem nonvacuous :
    ∃ mg0 k0 v0 eN c gamma x y r : ℝ,
      0 < mg0 ∧ 0 < k0 ∧ v0 < 0 ∧ 0 < c ∧ 0 < gamma ∧ 0 < x ∧ 0 < r ∧
      lorentzPrinted x y y < 0 ∧ 0 < lorentzTrue x y y ∧
      fNMDA eN c gamma eN = 0 := by
  refine ⟨1, 357 / 100, -(1000 / 62), 1, 100 / 357, 512 / 100, 1, 0, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num
  · unfold lorentzPrinted
    have hpi : 0 < Real.pi := Real.pi_pos
    have hden : Real.pi * ((0 - 0) ^ 2 - 1 ^ 2) = -Real.pi := by ring
    rw [hden]
    exact div_neg_of_pos_of_neg (by norm_num) (by linarith)
  · unfold lorentzTrue
    have hpi : 0 < Real.pi := Real.pi_pos
    have hden : Real.pi * ((0 - 0) ^ 2 + 1 ^ 2) = Real.pi := by ring
    rw [hden]
    exact div_pos (by norm_num) hpi
  · unfold fNMDA
    simp

end BioProblems.Statements.NMDAReceptorNeuralMassModel
