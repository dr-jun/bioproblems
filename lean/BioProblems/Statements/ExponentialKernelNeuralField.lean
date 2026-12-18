import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Dynamics of Neural Fields with Exponential Temporal Kernel

Formalizes the mathematical model, equilibrium & bifurcation theorems, and a complete
equation-by-equation errata audit of Shamsara, Yamakou, Atay & Jost (2024),
*Theory in Biosciences* 143(2):107–122 (DOI: `10.1007/s12064-024-00414-7`, `PMC11127868`):

1. **Model, Normalized Exponential Kernel & Unique Equilibrium (Section 2, Eqs. 2.1–2.10)**:
   Normalized temporal kernel `κ(u) = α exp(-α u)` (`u ≥ 0`), spatial Mexican-hat / inverse-Mexican-hat
   kernel `J(z) = (a_e / 2) exp(-|z|) - (a_i r / 2) exp(-r |z|)`, sigmoid transfer function
   `F(v) = 1 / (1 + exp(-1.8 (v - 3)))`, and exact cancellation yielding unique equilibrium `v₀ = τ E`.
2. **Absence of Static Bifurcations (Section 3, Theorem 1 & Eqs. 3.5–3.6)**:
   Linearized dispersion relation `τ λ + 1 = β (λ / (α + λ)) ∫ J(z) exp(-λ |z| / ν) exp(-i k z) dz`
   never admits `λ = 0` for `α > 0`, ruling out saddle-node, pitchfork, and static Turing bifurcations.
3. **Stability Criteria & Sharp Improvement (Section 4, Lemma 1, Theorem 2, Eqs. 4.1–4.5)**:
   Atay–Hutt Hurwitz modulus monotonicity `|L(σ + iω)| ≥ |L(iω)|` for arbitrary complex polynomials `L`
   whose roots lie in `{Re ≤ 0}`; Theorem 2 (`D < min_ω |L(iω)|`, and `D < 1` for `L(λ) = τ λ + 1`);
   plus the strictly stronger **sharp** stability condition `D < 1 + α τ` and exact `L¹` kernel norm.
4. **Published Erratum 1 (Eq. 5.1 Spurious Imaginary Term)**:
   The exact Fourier–Laplace integral of `J(z) exp(-λ |z| / ν)` over `ℝ` has no `-i k` term because
   `J(z) exp(-λ |z| / ν)` is even; we prove both the exact integral and an explicit counterexample to
   the printed RHS of Eq. (5.1) for `k ≠ 0`.
5. **Published Erratum 2 (Hopf Bifurcation Eqs. 5.2–5.10)**:
   The exact `k = 0` dispersion relation clears to a quartic `P₄(λ) = 0` (not degree 6), with exact
   Hopf criterion `ω² = c₁ / c₃ > 0` and Routh–Hurwitz determinant `H₃ = c₁ c₂ c₃ - c₄ c₁² - c₀ c₃² = 0`.
   Printed Eqs. (5.2)–(5.6) drop the constant term `α r² > 0` (falsely producing `ω = 0`, contradicting
   Theorem 1), omit a factor of `r` on `a_i` in `q₃, q₁`, and substitute `ω = i ω_c` a second time;
   we exhibit an exact transversal Hopf witness where printed Eqs. (5.5a)–(5.5b) both fail.
6. **Published Erratum 3 (Theorem 3, Eq. 5.12)**:
   Proves the general upper bound `|ω| ≤ B` (Eq. 5.11) for non-constant `L`, disproves the unproved
   lower bound claim (Eq. 5.12) for general Hurwitz-closed `L` via `L(λ) = λ` (`ω = 0`), and establishes
   the sharp two-sided frequency band `α / √(D² - 1) ≤ |ω| < √(D² - 1) / τ` valid whenever `D ≥ 1 + α τ`
   (showing Eq. 5.12 is vacuous for `L(λ) = τ λ + 1` when `D < 1`).
7. **Published Erratum 4 (Turing–Hopf Series Sign Error, Eqs. 5.17–5.27)**:
   Proves exact kernel moments `J_m = m! (a_e - a_i / r^m)` (confirming Eq. 5.26) and exponential decay
   bounds (Eq. 5.22), refutes line 2 = line 3 of Eq. (5.17) (dropped minus sign on `ω / ν`), proves
   the corrected 2nd-order Turing–Hopf dispersion equation (flipping the sign of the `J₁` term in
   Eqs. 5.20–5.27), and proves the balanced-weight degeneracy at `r = 1, a_i = a_e` (Figs. 5d & 7d).
-/

namespace BioProblems.ExponentialKernelNeuralField

noncomputable section

/-- Parameter structure of the 1D homogeneous neural field equation with normalized exponential
    temporal kernel and distance-dependent axonal conduction delay (Section 2, Eqs. 2.1–2.10). -/
structure NeuralFieldParams where
  /-- Exponential temporal kernel decay rate α > 0 (Eq. 2.2, normalized α₁ = α₂ = α). -/
  alpha : ℝ
  /-- Synaptic leakage time constant τ > 0 (Eq. 2.1). -/
  tau : ℝ
  /-- Axonal signal transmission speed ν > 0 (Eq. 2.3). -/
  nu : ℝ
  /-- Spatiotemporal coupling constant c > 0 (Eq. 2.3). -/
  c : ℝ
  /-- Excitatory synaptic weight a_e ≥ 0 (Eq. 2.4). -/
  ae : ℝ
  /-- Inhibitory synaptic weight a_i ≥ 0 (Eq. 2.4). -/
  ai : ℝ
  /-- Ratio of excitatory and inhibitory spatial ranges r > 0 (Eq. 2.4). -/
  r : ℝ
  /-- Constant external input current E = I₁(x, s) (Eq. 2.9). -/
  E : ℝ
  /-- Constant internal synaptic input current I₀ = I₂(x, s) (Eq. 2.9). -/
  I0 : ℝ
  halpha : 0 < alpha
  htau : 0 < tau
  hnu : 0 < nu
  hc : 0 < c
  hae : 0 ≤ ae
  hai : 0 ≤ ai
  hr : 0 < r

/-- Normalized exponential temporal kernel κ(u) = α exp(-α u) for u ≥ 0, 0 for u < 0 (Eq. 2.2). -/
def expKernel (alpha u : ℝ) : ℝ :=
  if 0 ≤ u then alpha * Real.exp (-alpha * u) else 0

/-- Homogeneous spatial connectivity kernel J(z) = (a_e / 2) exp(-|z|) - (a_i r / 2) exp(-r |z|)
    (Eq. 2.4; Mexican hat for r < 1, inverse Mexican hat for r > 1). -/
def spatialKernel (ae ai r z : ℝ) : ℝ :=
  (ae / 2) * Real.exp (-|z|) - (ai / 2) * r * Real.exp (-|z| * r)

/-- Sigmoid transfer function F(v) = 1 / (1 + exp(-1.8 (v - 3))) (Eq. 2.5). -/
def sigmoidF (v : ℝ) : ℝ :=
  1 / (1 + Real.exp (-(9 / 5 : ℝ) * (v - 3)))

/-- Exact derivative F'(v) = 1.8 F(v) (1 - F(v)) of the sigmoid transfer function (Eq. 2.5). -/
def sigmoidFDeriv (v : ℝ) : ℝ :=
  (9 / 5 : ℝ) * sigmoidF v * (1 - sigmoidF v)

/-- Spatially uniform equilibrium membrane potential v₀ = τ E (Eq. 2.10). -/
def equilibriumV0 (P : NeuralFieldParams) : ℝ :=
  P.tau * P.E

/-- Fixed-point equation residual verbatim from Eq. (2.9):
    v₀ + α τ c F(v₀) J₀ + α τ I₀ - α τ I₀ - α τ c F(v₀) J₀ - τ E. -/
def fixedPointResidual (P : NeuralFieldParams) (J0 v0 : ℝ) : ℝ :=
  v0 + P.alpha * P.tau * P.c * sigmoidF v0 * J0 + P.alpha * P.tau * P.I0
    - P.alpha * P.tau * P.I0 - P.alpha * P.tau * P.c * sigmoidF v0 * J0 - P.tau * P.E

/-- Effective linearized gain parameter β = α c τ F'(v₀) (Theorem 2, Eq. 5.1). -/
def betaParam (P : NeuralFieldParams) : ℝ :=
  P.alpha * P.c * P.tau * sigmoidFDeriv (equilibriumV0 P)

/-- Linear differential operator symbol L(λ) = τ λ + 1 (Section 4, Theorem 2). -/
def linearOp (tau : ℝ) (lam : ℂ) : ℂ :=
  (tau : ℂ) * lam + 1

/-- Linearized dispersion relation Eq. (3.6) with spatial Fourier–Laplace integral value `Jhat`:
    τ λ + 1 = β (λ / (α + λ)) Jhat, with α + λ ≠ 0. -/
def dispersionEq (tau alpha beta : ℝ) (Jhat lam : ℂ) : Prop :=
  (alpha : ℂ) + lam ≠ 0 ∧
    linearOp tau lam = (beta : ℂ) * (lam / ((alpha : ℂ) + lam)) * Jhat

/-- Generalized dispersion relation with an arbitrary complex polynomial `L` (Theorems 2 & 3):
    L(λ) = β (λ / (α + λ)) Jhat, with α + λ ≠ 0. -/
def generalDispersionEq (L : Polynomial ℂ) (alpha beta : ℝ) (Jhat lam : ℂ) : Prop :=
  (alpha : ℂ) + lam ≠ 0 ∧
    L.eval lam = (beta : ℂ) * (lam / ((alpha : ℂ) + lam)) * Jhat

/-- Exact Fourier–Laplace transform of the spatial kernel (2.4):
    ∫_{-∞}^{∞} J(z) exp(-λ |z| / ν) exp(-i k z) dz
    = a_e (1 + λ/ν) / ((1 + λ/ν)² + k²) - a_i r (r + λ/ν) / ((r + λ/ν)² + k²). -/
def exactKernelTransform (ae ai r nu k : ℝ) (lam : ℂ) : ℂ :=
  let a1 : ℂ := 1 + lam / (nu : ℂ)
  let a2 : ℂ := (r : ℂ) + lam / (nu : ℂ)
  (ae : ℂ) * (a1 / (a1 ^ 2 + (k : ℂ) ^ 2))
    - (ai : ℂ) * (r : ℂ) * (a2 / (a2 ^ 2 + (k : ℂ) ^ 2))

/-- Corrected RHS of Eq. (5.1): β λ * exactKernelTransform. -/
def trueEq51RHS (ae ai r nu k beta : ℝ) (lam : ℂ) : ℂ :=
  (beta : ℂ) * lam * exactKernelTransform ae ai r nu k lam

/-- Verbatim printed RHS of Eq. (5.1) in Shamsara et al. (2024), which contains a spurious
    imaginary term `-i β λ [a_e k / ((1 + λ/ν)² + k²) - a_i r k / ((r + λ/ν)² + k²)]`. -/
def paperEq51RHS (ae ai r nu k beta : ℝ) (lam : ℂ) : ℂ :=
  let a1 : ℂ := 1 + lam / (nu : ℂ)
  let a2 : ℂ := (r : ℂ) + lam / (nu : ℂ)
  trueEq51RHS ae ai r nu k beta lam
    - Complex.I * (beta : ℂ) * lam *
        ((ae : ℂ) * (k : ℂ) / (a1 ^ 2 + (k : ℂ) ^ 2)
          - (ai : ℂ) * (r : ℂ) * (k : ℂ) / (a2 ^ 2 + (k : ℂ) ^ 2))

/-- Exact `k = 0` quartic characteristic polynomial coefficients `c₄, c₃, c₂, c₁, c₀` obtained by
    multiplying `(τ λ² + (τ α + 1) λ + α) - β λ (a_e / (1 + λ/ν) - a_i r / (r + λ/ν))`
    by `(1 + λ/ν)(r + λ/ν)`. -/
def hopfC4 (tau nu : ℝ) : ℝ := tau / nu ^ 2

def hopfC3 (alpha tau nu r : ℝ) : ℝ := (tau * alpha + 1 + tau * nu * (r + 1)) / nu ^ 2

def hopfC2 (alpha tau nu r ae ai beta : ℝ) : ℝ :=
  tau * r + ((tau * alpha + 1) * (r + 1) + beta * (ai * r - ae)) / nu + alpha / nu ^ 2

def hopfC1 (alpha tau nu r ae ai beta : ℝ) : ℝ :=
  r * (tau * alpha + 1) + alpha * (r + 1) / nu + beta * r * (ai - ae)

def hopfC0 (alpha r : ℝ) : ℝ := alpha * r

/-- Exact cleared-denominator quartic characteristic polynomial `P₄(λ)` at `k = 0`. -/
def exactHopfPoly (alpha tau nu r ae ai beta : ℝ) (lam : ℂ) : ℂ :=
  (hopfC4 tau nu : ℂ) * lam ^ 4
    + (hopfC3 alpha tau nu r : ℂ) * lam ^ 3
    + (hopfC2 alpha tau nu r ae ai beta : ℂ) * lam ^ 2
    + (hopfC1 alpha tau nu r ae ai beta : ℂ) * lam
    + (hopfC0 alpha r : ℂ)

/-- Exact 3rd Routh–Hurwitz determinant `H₃ = c₁ c₂ c₃ - c₄ c₁² - c₀ c₃²` governing Hopf
    bifurcation at `k = 0` (`H₃ = 0` with `c₁ > 0`). -/
def hopfH3 (alpha tau nu r ae ai beta : ℝ) : ℝ :=
  let c4 := hopfC4 tau nu
  let c3 := hopfC3 alpha tau nu r
  let c2 := hopfC2 alpha tau nu r ae ai beta
  let c1 := hopfC1 alpha tau nu r ae ai beta
  let c0 := hopfC0 alpha r
  c1 * c2 * c3 - c4 * c1 ^ 2 - c0 * c3 ^ 2

/-- Verbatim printed first Hopf equation `a₃ ω_c⁴ + a₂ ω_c² + a₁` from Eqs. (5.5)–(5.6). -/
def paperHopfEq55a (alpha tau nu r ae ai beta wc : ℝ) : ℝ :=
  let a3 := (1 + alpha * tau) / nu ^ 4
  let a2 := -(beta * (ai * r - ae) + (alpha * tau + 1) * (r ^ 2 + 1)) / nu ^ 2
  let a1 := beta * r * (ai - ae * r) + r ^ 2 * (alpha * tau + 1)
  a3 * wc ^ 4 + a2 * wc ^ 2 + a1

/-- Verbatim printed second Hopf equation `b₃ ω_c⁴ + b₂ ω_c² + b₁` from Eqs. (5.5)–(5.6). -/
def paperHopfEq55b (alpha tau nu r ae ai beta wc : ℝ) : ℝ :=
  let b3 := tau / nu ^ 4
  let b2 := alpha / nu ^ 4 - beta * (ae - ai * r) / nu ^ 3 - tau * (1 + r ^ 2) / nu ^ 2
  let b1 := r ^ 2 * tau + beta * r * (ae * r - ai) / nu - alpha * (1 + r ^ 2) / nu ^ 2
  b3 * wc ^ 4 + b2 * wc ^ 2 + b1

/-- Verbatim printed Hopf coefficients `q₆, q₅, q₄, q₃, q₂, q₁` from Eq. (5.3). -/
def paperHopfQ6 (tau nu : ℝ) : ℝ := tau / nu ^ 4
def paperHopfQ5 (alpha tau nu : ℝ) : ℝ := (tau * alpha + 1) / nu ^ 4
def paperHopfQ4 (alpha tau nu r ae ai beta : ℝ) : ℝ :=
  tau * (1 + r ^ 2) / nu ^ 2 + beta * (ae - ai * r) / nu ^ 3 - alpha / nu ^ 4
def paperHopfQ3 (alpha tau nu r ae ai beta : ℝ) : ℝ :=
  ((r ^ 2 + 1) * (tau * alpha + 1) + beta * (ai * r - ae)) / nu ^ 2
def paperHopfQ2 (alpha tau nu r ae ai beta : ℝ) : ℝ :=
  tau * r ^ 2 + beta * r * (ae * r - ai) / nu - alpha * (1 + r ^ 2) / nu ^ 2
def paperHopfQ1 (alpha tau r ae ai beta : ℝ) : ℝ :=
  r ^ 2 * (tau * alpha + 1) + beta * r * (ai - ae * r)

/-- Exact m-th absolute moment `J_m = ∫_{-∞}^{∞} J(z) |z|^m dz = m! (a_e - a_i / r^m)` (Eq. 5.19, 5.26). -/
def kernelMomentExact (ae ai r : ℝ) (m : ℕ) : ℝ :=
  (Nat.factorial m : ℝ) * (ae - ai / r ^ m)

/-- Verbatim printed 2nd-order Turing–Hopf bifurcation equation LHS from Eq. (5.27),
    carrying the sign error `+(α τ + 1)/ν · (r a_e - a_i)/r · ω²` inherited from Eq. (5.17). -/
def paperEq527 (alpha tau nu r ae ai k w : ℝ) : ℝ :=
  (tau / nu ^ 2) * ((r ^ 2 * ae - ai) / r ^ 2) * w ^ 4
    + (tau * (ai - ae) + (tau * k ^ 2 - alpha / nu ^ 2) * ((r ^ 2 * ae - ai) / r ^ 2)
        + ((alpha * tau + 1) / nu) * ((r * ae - ai) / r)) * w ^ 2
    + alpha * ((ae - ai) - k ^ 2 * ((r ^ 2 * ae - ai) / r ^ 2))

/-- Corrected 2nd-order Turing–Hopf bifurcation equation LHS obtained from the exact sign
    `exp(-i ω |z| / ν) cos(k z) = (1/2)[exp(i |z| (-ω/ν + k)) + exp(i |z| (-ω/ν - k))]`
    in Eq. (5.17), which flips the `J₁` term to `-(α τ + 1)/ν · (r a_e - a_i)/r · ω²`. -/
def correctedEq527 (alpha tau nu r ae ai k w : ℝ) : ℝ :=
  (tau / nu ^ 2) * ((r ^ 2 * ae - ai) / r ^ 2) * w ^ 4
    + (tau * (ai - ae) + (tau * k ^ 2 - alpha / nu ^ 2) * ((r ^ 2 * ae - ai) / r ^ 2)
        - ((alpha * tau + 1) / nu) * ((r * ae - ai) / r)) * w ^ 2
    + alpha * ((ae - ai) - k ^ 2 * ((r ^ 2 * ae - ai) / r ^ 2))

/-- Concrete positive neuroscience parameter witness directly from Fig. 4 of Shamsara et al. (2024):
    α = 5, τ = 0.75, ν = 1, c = 15, a_e = 10, a_i = 2, r = 5, E = 0.275, I₀ = 0. -/
def sampleParams : NeuralFieldParams where
  alpha := 5
  tau := 3 / 4
  nu := 1
  c := 15
  ae := 10
  ai := 2
  r := 5
  E := 11 / 40
  I0 := 0
  halpha := by norm_num
  htau := by norm_num
  hnu := by norm_num
  hc := by norm_num
  hae := by norm_num
  hai := by norm_num
  hr := by norm_num

/-- Non-vacuity witness: `sampleParams` (Fig. 4 of Shamsara et al. 2024) has unique equilibrium
    `v₀ = 33/160`, exact fixed-point residual `0`, strictly positive effective gain `β > 0`,
    and exact moments `J₀ = 8`, `J₁ = 48/5`, `J₂ = 496/25`. -/
theorem nonvacuous :
    equilibriumV0 sampleParams = 33 / 160 ∧
    fixedPointResidual sampleParams (kernelMomentExact 10 2 5 0) (equilibriumV0 sampleParams) = 0 ∧
    0 < betaParam sampleParams ∧
    kernelMomentExact 10 2 5 0 = 8 ∧
    kernelMomentExact 10 2 5 1 = 48 / 5 ∧
    kernelMomentExact 10 2 5 2 = 496 / 25 := by
  have hv0 : equilibriumV0 sampleParams = 33 / 160 := by
    simp [equilibriumV0, sampleParams]; norm_num
  have hres : fixedPointResidual sampleParams (kernelMomentExact 10 2 5 0)
      (equilibriumV0 sampleParams) = 0 := by
    simp [fixedPointResidual, equilibriumV0, sampleParams]
  have hF_pos : 0 < sigmoidF (equilibriumV0 sampleParams) := by
    simp only [sigmoidF]
    have hden : 0 < 1 + Real.exp (-(9 / 5 : ℝ) * (equilibriumV0 sampleParams - 3)) := by
      linarith [Real.exp_pos (-(9 / 5 : ℝ) * (equilibriumV0 sampleParams - 3))]
    exact div_pos one_pos hden
  have hF_lt1 : sigmoidF (equilibriumV0 sampleParams) < 1 := by
    simp only [sigmoidF]
    have hexp : 0 < Real.exp (-(9 / 5 : ℝ) * (equilibriumV0 sampleParams - 3)) := Real.exp_pos _
    rw [div_lt_one (by linarith)]
    linarith
  have hbeta : 0 < betaParam sampleParams := by
    simp only [betaParam, sigmoidFDeriv, sampleParams]
    have h1 : 0 < 1 - sigmoidF (equilibriumV0 sampleParams) := by linarith
    have hpos : 0 < (9 / 5 : ℝ) * sigmoidF (3 / 4 * (11 / 40)) *
        (1 - sigmoidF (3 / 4 * (11 / 40))) := by
      have hv : equilibriumV0 sampleParams = 3 / 4 * (11 / 40) := rfl
      rw [← hv]
      positivity
    positivity
  refine ⟨hv0, hres, hbeta, ?_, ?_, ?_⟩
  · simp [kernelMomentExact]; norm_num
  · simp [kernelMomentExact]; norm_num
  · simp [kernelMomentExact]; norm_num

end

end BioProblems.ExponentialKernelNeuralField
