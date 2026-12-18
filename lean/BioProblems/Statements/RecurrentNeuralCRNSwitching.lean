import Mathlib

/-!
# Recurrent Neural Chemical Reaction Networks: Chemical Perceptron Normal Hyperbolicity, Bifurcation Benchmarks, Certified Toggle/XOR Switching, and Published-Formula Audit

Source: Alexander Dack, Tomislav Plesa & Thomas E. Ouldridge (2026),
*Recurrent neural chemical reaction networks trained to switch dynamical behaviours
through learned bifurcations*, `arXiv:2602.02374` (`q-bio.MN`, `math.DS`).

We formalize the core mathematical theory and trained chemical reaction networks of Dack,
Plesa & Ouldridge (2026) across four theorem groups, including machine-verified dynamical
certification of the paper's actual trained toggle/XOR RNCRNs and a rigorous audit of
three genuine published-paper errata:

1. **Chemical Perceptron Equilibrium, Uniform Normal Hyperbolicity, ReLU Approximation &
   Activation/Boundary Audits** (`TargetChemicalPerceptronAndActivationAudit`, Secs. 2–4 & App. D.2):
   - For any `γ > 0, τ > 0` and affine input `A ∈ ℝ`, the fast chemical perceptron ODE
     `μ y' = γ + A y - τ y²` has unique positive equilibrium
     `σ_{γ,τ}(A) = (A + √(A² + 4τγ)) / (2τ) > 0`, exact quadratic factorization
     `γ + A y - τ y² = -τ (y - σ_{γ,τ}(A)) (y + γ / (τ σ_{γ,τ}(A)))`, global attraction
     on `[0, ∞)`, and uniformly normally hyperbolic Fenichel contraction rate
     `∂(γ + Ay - τy²)/∂y |_{y = σ} = -√(A² + 4τγ) ≤ -2√(τγ) < 0`.
   - Exact derivatives `σ'_{γ,τ}(A) ∈ (0, 1/τ)`, strict convexity `σ''_{γ,τ}(A) = 2γ/(A² + 4τγ)^(3/2) > 0`,
     reciprocal duality `σ_{γ,τ}(A) · σ_{γ,τ}(-A) = γ/τ`, and sharp uniform ReLU error bound
     `max(A, 0)/τ < σ_{γ,τ}(A) ≤ max(A, 0)/τ + √(γ/τ)` (attained at `A = 0`).
   - Strict positive-orthant invariance of the RNCRN boundary faces (`x_i = 0 ⇒ x_i' = β_i > 0`,
     `y_j = 0 ⇒ y_j' = γ_j/μ > 0`), and **Published Erratum #1a (Eq. 32 / `eq:full_rncrn_w_AD`)**:
     printing `x₁ ∑ α_{i,j} y_j` instead of `x_i ∑ α_{i,j} y_j` breaks positive-orthant
     invariance on the face `x_i = 0` (`i ≥ 2`).
   - **Published Erratum #1b (Eq. 31 / `eq:full_chemical_activation_fn`, App. D.2)**:
     printed `σ^{pub}_{γ,τ}(A) = (A² + √(A² + 4τγ)) / (2τ)` has exact steady-state residual
     `-A(A - 1)(A² - A + 2√(A² + 4τγ)) / (4τ)`, solving `γ + Ay - τy² = 0` **iff** `A ∈ {0, 1}`,
     is even (`σ^{pub}(-A) = σ^{pub}(A)`), non-monotone (`σ^{pub}(-1) > σ^{pub}(0)`), and
     diverges quadratically (`≥ A²/(2τ)`) as `A → -∞`.

2. **Exact Analysis of All Three Benchmark Target Bifurcation Systems**
   (`TargetCanonicalBifurcationSystems`, Secs. 2 & 3, Eqs. 2, 8, 9):
   - **Transcritical CRN (Eq. 2)**: exact equilibrium branch exchange at `α₂ = α₁`.
   - **Shifted Supercritical Hopf Target (Eq. 8)**: exact radial Lyapunov law
     `d/dt ((x₁ - 5)² + (x₂ - 5)²) = 2 r² (λ₁ - 2 - r²)`, global attraction to `(5, 5)` for
     `λ₁ ≤ 2`, unstable focus + globally attracting limit cycle `r² = λ₁ - 2` for `λ₁ > 2`,
     and exact positive-quadrant containment iff `λ₁ < 27`.
   - **Shifted Planar Homoclinic Target (Eq. 9)**: `(5, 5)` is a hyperbolic saddle with strictly
     negative Andronov-Leontovich saddle quantity (`tr(J) = λ₁ - 18/5 < 0, det(J) = 31/25 - 4λ₁/5 < 0`)
     for all `λ₁ ∈ (31/20, 18/5)` (covering `[1.9, 2.1]` and `λ₁ = 2`); at criticality `λ₁ = 2`,
     all three equilibria are exact positive rationals: saddle `(5, 5)`, enclosed unstable focus
     `(217/45, 13/3)` (`tr = 4/15 > 0, det = 59/75 > 0, tr² - 4 det = -692/225 < 0`), and outer
     stable node `(365/64, 89/16)` (`tr = -127/40 < 0, det = 531/800 > 0, tr² - 4 det = (109/40)²`).

3. **Machine-Verified Bistability, Global Unistability & XOR Switching of the Trained RNCRNs**
   (`TargetTrainedToggleAndXORClassification`, Sec. 4 & App. B, Eqs. 10, 14, 21–24):
   - Exact equilibria and linear stability of the piecewise target (Eq. 10).
   - For the paper's actual 3-perceptron trained toggle RNCRN (`eq:reduced_toogle_piecewise_ex_rncrn`):
     (a) at `λ₁ = 0`, certified sign changes at `x = 1, 3, 6, 8` prove existence of at least three
         distinct positive equilibria `x₁* ∈ (1, 3), x₂* ∈ (3, 6), x₃* ∈ (6, 8)` (bistability);
     (b) at `λ₁ = 1`, certified strict negative slope `g₁'(x, 1) < 0` for **ALL** `x ≥ 0`
         together with `g₁(4, 1) > 0 > g₁(5, 1)` proves a **unique** positive equilibrium
         `x* ∈ (4, 5)` on `[0, ∞)` (global unistability).
   - For the paper's actual 4-perceptron chemical XOR classifier (`eq:modular_sac`):
     certified nonlinear XOR separation on the four quadrant centers of `[0, 2]²`:
     `r_XOR(1/2, 1/2) < 1/100`, `r_XOR(3/2, 3/2) < 1/100`, while
     `r_XOR(1/2, 3/2) > 9/10` and `r_XOR(3/2, 1/2) > 9/10`.

4. **Data-Defined Limit Cycle Padding Geometry (Algorithm 1) & Pulse-Drug Classifier Audit**
   (`TargetDataDefinedPaddingAndPulseClassifierAudit`, Sec. 5 & App. C.5):
   - Exact inward radial contraction `⟨Q_k^± - P, W_k^±⟩ = -k δ η exp(κ δ k) < 0`,
     Pythagorean norm `‖W_k^±‖² = η² (1 + exp(2 κ δ k))`, and strict positive-quadrant margin
     `≥ 4/5 > 0` for Section 5.1's circular limit cycle (`a = 1, b = (2, 2), K = 20, δ = 1/100`).
   - **Published Erratum #2 (Sec. 5.4 & App. C.5 pulse-drug classifier)**:
     for the published 3-perceptron classifier `r_pulse(λ₁)`, prove `r_pulse(0) < 1/50`,
     `r_pulse(1/4) < 1/50`, and `r_pulse(3) > 1`, formally certifying BOTH the 10× switching
     threshold mismatch (`0.25` in Eqs. `eq:equ_osc`/`eq:target_Glu_R` vs `≈ 2.5` in Sec. 5.4
     text and trained weights) AND the inverted target polarity (`r̄: 1 → 0.1` in Eq. `eq:target_Glu_R`
     vs `r_pulse: 0.01 → 1.03` matching Step 1's `r₂ = 0.1` equilibrium and `r₁ = 1` oscillation).
-/

noncomputable section

namespace BioProblems.Statements.RecurrentNeuralCRNSwitching

/-- Fast chemical perceptron RHS `F_perc(A, γ, τ, y) = γ + A y - τ y²`. -/
def percRHS (A gam tau y : ℝ) : ℝ :=
  gam + A * y - tau * y ^ 2

/-- True chemical activation function `σ_{γ,τ}(A) = (A + √(A² + 4τγ)) / (2τ)`. -/
def sigmaTrue (gam tau A : ℝ) : ℝ :=
  (A + Real.sqrt (A ^ 2 + 4 * tau * gam)) / (2 * tau)

/-- Exact first and second derivatives of `sigmaTrue`. -/
def sigmaTrueDeriv (gam tau A : ℝ) : ℝ :=
  (1 + A / Real.sqrt (A ^ 2 + 4 * tau * gam)) / (2 * tau)

def sigmaTrueSecondDeriv (gam tau A : ℝ) : ℝ :=
  2 * gam / (Real.sqrt (A ^ 2 + 4 * tau * gam)) ^ 3

/-- Printed chemical activation function in Eq. (`eq:full_chemical_activation_fn`, App. D.2),
    containing the published `A²` erratum in place of `A`. -/
def sigmaPub (gam tau A : ℝ) : ℝ :=
  (A ^ 2 + Real.sqrt (A ^ 2 + 4 * tau * gam)) / (2 * tau)

/-- Benchmark 1: Transcritical mass-action CRN RHS (Eq. 2). -/
def transcriticalRHS (a1 a2 a3 x : ℝ) : ℝ :=
  (a2 - a1) * x - a3 * x ^ 2

/-- Benchmark 2: Shifted supercritical Hopf normal form (Eq. 8). -/
def hopfF1 (lam x1 x2 : ℝ) : ℝ :=
  (lam - 2 - (x1 - 5) ^ 2 - (x2 - 5) ^ 2) * (x1 - 5) - (x2 - 5)

def hopfF2 (lam x1 x2 : ℝ) : ℝ :=
  (lam - 2 - (x1 - 5) ^ 2 - (x2 - 5) ^ 2) * (x2 - 5) + (x1 - 5)

/-- Benchmark 3: Shifted planar homoclinic bifurcation target (Eq. 9) and its 2×2 Jacobian. -/
def homF1 (lam x1 x2 : ℝ) : ℝ :=
  (lam - 14 / 5) * (x1 - 5) + (x2 - 5) - (6 / 5) * (x1 - 5) * (x2 - 5) + (3 / 2) * (x2 - 5) ^ 2

def homF2 (x1 x2 : ℝ) : ℝ :=
  (x1 - 5) - (4 / 5) * (x2 - 5) - (4 / 5) * (x2 - 5) ^ 2

def homJac (lam x1 x2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(lam - 14 / 5) - (6 / 5) * (x2 - 5), 1 - (6 / 5) * (x1 - 5) + 3 * (x2 - 5);
     1, -(4 / 5) - (8 / 5) * (x2 - 5)]

/-- Piecewise unistable-bistable target vector fields (Eq. 10). -/
def targetUni (x : ℝ) : ℝ := 30 - 6 * x

def targetBi (x : ℝ) : ℝ := -((x - 2) * (x - 5) * (x - 8))

/-- Trained 3-perceptron toggle RNCRN reduced vector field `g₁(x, λ)` (App. B.1,
    `eq:reduced_toogle_piecewise_ex_rncrn`) and its exact `x`-derivative. -/
def toggleA1 (x lam : ℝ) : ℝ := (137501 / 1000) * x - (477661 / 1000) * lam - 1513810 / 1000
def toggleA2 (x lam : ℝ) : ℝ := -(249394 / 1000) * x - (21494744 / 1000) * lam - 220319 / 1000
def toggleA3 (x lam : ℝ) : ℝ := -(225249 / 1000) * x - (1876261 / 1000) * lam + 854494 / 1000

def toggleRNCRN (x lam : ℝ) : ℝ :=
  357 / 10
    - (54403 / 1000) * x * sigmaTrue (52618 / 1000) (90515 / 1000) (toggleA1 x lam)
    + (188696 / 1000) * x * sigmaTrue (179420 / 1000) (12931 / 1000) (toggleA2 x lam)
    - (112261 / 1000) * x * sigmaTrue (130184 / 1000) (1122973 / 1000) (toggleA3 x lam)

def toggleRNCRNDeriv (x lam : ℝ) : ℝ :=
  -(54403 / 1000) *
      (sigmaTrue (52618 / 1000) (90515 / 1000) (toggleA1 x lam) +
        x * (137501 / 1000) * sigmaTrueDeriv (52618 / 1000) (90515 / 1000) (toggleA1 x lam))
    + (188696 / 1000) *
      (sigmaTrue (179420 / 1000) (12931 / 1000) (toggleA2 x lam) +
        x * (-(249394 / 1000)) * sigmaTrueDeriv (179420 / 1000) (12931 / 1000) (toggleA2 x lam))
    - (112261 / 1000) *
      (sigmaTrue (130184 / 1000) (1122973 / 1000) (toggleA3 x lam) +
        x * (-(225249 / 1000)) * sigmaTrueDeriv (130184 / 1000) (1122973 / 1000) (toggleA3 x lam))

/-- Trained 4-perceptron chemical XOR classifier `r_XOR(λ₁, λ₂)` (App. B.2, `eq:modular_sac`). -/
def xorZ1 (l1 l2 : ℝ) : ℝ := sigmaTrue (1 / 100) 1 ((2726 / 1000) * l1 - (3025 / 1000) * l2 + 296 / 1000)
def xorZ2 (l1 l2 : ℝ) : ℝ := sigmaTrue (1 / 100) 1 ((2259 / 1000) * l1 + (57 / 1000) * l2 - 2328 / 1000)
def xorZ3 (l1 l2 : ℝ) : ℝ := sigmaTrue (1 / 100) 1 (-(51 / 1000) * l1 - (2511 / 1000) * l2 + 2582 / 1000)
def xorZ4 (l1 l2 : ℝ) : ℝ := sigmaTrue (1 / 100) 1 ((158 / 1000) * l1 - (156 / 1000) * l2 + 666 / 1000)

def rXOR (l1 l2 : ℝ) : ℝ :=
  sigmaTrue (1 / 100) 1
    ((4528 / 1000) * xorZ1 l1 l2 - (5719 / 1000) * xorZ2 l1 l2
      - (5648 / 1000) * xorZ3 l1 l2 + (777 / 1000) * xorZ4 l1 l2 + 682 / 1000)

/-- Trained 3-perceptron pulse-drug classifier `r_pulse(λ₁)` (App. C.5, line 2191). -/
def pulseZ1 (l1 : ℝ) : ℝ := sigmaTrue 1 1 (-(3899 / 1000) * l1 + 10786 / 1000)
def pulseZ2 (l1 : ℝ) : ℝ := sigmaTrue 1 1 (-(4832 / 1000) * l1 + 11864 / 1000)
def pulseZ3 (l1 : ℝ) : ℝ := sigmaTrue 1 1 (-(5089 / 1000) * l1 + 12527 / 1000)

def rPulse (l1 : ℝ) : ℝ :=
  sigmaTrue 1 1
    ((5960 / 1000) * pulseZ1 l1 - (5255 / 1000) * pulseZ2 l1
      - (7505 / 1000) * pulseZ3 l1 + 436 / 1000)

/-- Target 1: Chemical perceptron normal hyperbolicity, ReLU approximation, boundary invariance,
    and published errata audit of Eq. (`eq:full_chemical_activation_fn`) & Eq. (`eq:full_rncrn_w_AD`). -/
def TargetChemicalPerceptronAndActivationAudit : Prop :=
  -- Unique positive equilibrium, exact factorization, global attraction & Fenichel contraction rate
  (∀ gam tau A : ℝ, 0 < gam → 0 < tau →
    0 < sigmaTrue gam tau A ∧
    percRHS A gam tau (sigmaTrue gam tau A) = 0 ∧
    (∀ y : ℝ, percRHS A gam tau y =
      -tau * (y - sigmaTrue gam tau A) * (y + gam / (tau * sigmaTrue gam tau A))) ∧
    (∀ y : ℝ, 0 ≤ y → (percRHS A gam tau y = 0 ↔ y = sigmaTrue gam tau A)) ∧
    (∀ y : ℝ, 0 ≤ y → (0 < percRHS A gam tau y ↔ y < sigmaTrue gam tau A)) ∧
    (∀ y : ℝ, 0 ≤ y → (percRHS A gam tau y < 0 ↔ sigmaTrue gam tau A < y)) ∧
    A - 2 * tau * sigmaTrue gam tau A = -Real.sqrt (A ^ 2 + 4 * tau * gam) ∧
    A - 2 * tau * sigmaTrue gam tau A ≤ -(2 * Real.sqrt (tau * gam))) ∧
  -- Smoothness, strict monotonicity, strict convexity, reciprocal duality & sharp ReLU error bound
  (∀ gam tau A : ℝ, 0 < gam → 0 < tau →
    HasDerivAt (sigmaTrue gam tau) (sigmaTrueDeriv gam tau A) A ∧
    HasDerivAt (sigmaTrueDeriv gam tau) (sigmaTrueSecondDeriv gam tau A) A ∧
    0 < sigmaTrueDeriv gam tau A ∧
    sigmaTrueDeriv gam tau A < 1 / tau ∧
    0 < sigmaTrueSecondDeriv gam tau A ∧
    sigmaTrue gam tau A * sigmaTrue gam tau (-A) = gam / tau ∧
    max A 0 / tau < sigmaTrue gam tau A ∧
    sigmaTrue gam tau A ≤ max A 0 / tau + Real.sqrt (gam / tau)) ∧
  (∀ gam tau : ℝ, 0 < gam → 0 < tau →
    sigmaTrue gam tau 0 - max 0 0 / tau = Real.sqrt (gam / tau)) ∧
  -- Positive-orthant inward boundary flow vs Eq. (`eq:full_rncrn_w_AD`) `x₁` index erratum
  (∀ beta gam mu A sumY : ℝ, 0 < beta → 0 < gam → 0 < mu →
    beta + 0 * sumY = beta ∧ 0 < beta + 0 * sumY ∧
    (gam + A * 0 - 0 ^ 2) / mu = gam / mu ∧ 0 < (gam + A * 0 - 0 ^ 2) / mu) ∧
  (∃ beta x1 sumY : ℝ, 0 < beta ∧ 0 < x1 ∧ beta + x1 * sumY < 0) ∧
  -- Published Erratum #1b: Eq. (`eq:full_chemical_activation_fn`) `A²` activation bug
  (∀ gam tau A : ℝ, 0 < gam → 0 < tau →
    percRHS A gam tau (sigmaPub gam tau A) =
      -(A * (A - 1) * (A ^ 2 - A + 2 * Real.sqrt (A ^ 2 + 4 * tau * gam)) / (4 * tau)) ∧
    0 < A ^ 2 - A + 2 * Real.sqrt (A ^ 2 + 4 * tau * gam) ∧
    (percRHS A gam tau (sigmaPub gam tau A) = 0 ↔ A = 0 ∨ A = 1) ∧
    sigmaPub gam tau (-A) = sigmaPub gam tau A ∧
    A ^ 2 / (2 * tau) < sigmaPub gam tau A) ∧
  (percRHS (-1) 1 1 (sigmaPub 1 1 (-1)) = -(1 + Real.sqrt 5) ∧
   sigmaPub 1 1 0 < sigmaPub 1 1 (-1))

/-- Target 2: Exact bifurcation analysis of all three benchmark ODEs (Eqs. 2, 8, 9). -/
def TargetCanonicalBifurcationSystems : Prop :=
  -- Eq. (2) transcritical exchange of stability
  (∀ a1 a2 a3 : ℝ, 0 < a3 →
    (∀ x : ℝ, transcriticalRHS a1 a2 a3 x = 0 ↔ x = 0 ∨ x = (a2 - a1) / a3) ∧
    HasDerivAt (transcriticalRHS a1 a2 a3) (a2 - a1) 0 ∧
    HasDerivAt (transcriticalRHS a1 a2 a3) (-(a2 - a1)) ((a2 - a1) / a3)) ∧
  -- Eq. (8) shifted supercritical Hopf normal form: exact radial Lyapunov law & quadrant containment
  (∀ lam x1 x2 : ℝ,
    let r2 := (x1 - 5) ^ 2 + (x2 - 5) ^ 2
    2 * (x1 - 5) * hopfF1 lam x1 x2 + 2 * (x2 - 5) * hopfF2 lam x1 x2 =
      2 * r2 * (lam - 2 - r2)) ∧
  (∀ lam x1 x2 : ℝ, lam ≤ 2 → (x1 ≠ 5 ∨ x2 ≠ 5) →
    2 * (x1 - 5) * hopfF1 lam x1 x2 + 2 * (x2 - 5) * hopfF2 lam x1 x2 < 0) ∧
  (∀ lam : ℝ, 2 < lam →
    (∀ x1 x2 : ℝ, (x1 - 5) ^ 2 + (x2 - 5) ^ 2 = lam - 2 →
      2 * (x1 - 5) * hopfF1 lam x1 x2 + 2 * (x2 - 5) * hopfF2 lam x1 x2 = 0) ∧
    ((∀ x1 x2 : ℝ, (x1 - 5) ^ 2 + (x2 - 5) ^ 2 = lam - 2 → 0 < x1 ∧ 0 < x2) ↔ lam < 27)) ∧
  -- Eq. (9) shifted homoclinic target: saddle quantity & exact rational equilibrium triple at λ₁ = 2
  (∀ lam : ℝ,
    homF1 lam 5 5 = 0 ∧ homF2 5 5 = 0 ∧
    Matrix.trace (homJac lam 5 5) = lam - 18 / 5 ∧
    Matrix.det (homJac lam 5 5) = 31 / 25 - (4 / 5) * lam ∧
    (31 / 20 < lam ∧ lam < 18 / 5 →
      Matrix.det (homJac lam 5 5) < 0 ∧ Matrix.trace (homJac lam 5 5) < 0)) ∧
  -- Criticality λ₁ = 2: saddle (5, 5), enclosed unstable focus (217/45, 13/3), outer stable node (365/64, 89/16)
  (homF1 2 (217 / 45) (13 / 3) = 0 ∧ homF2 (217 / 45) (13 / 3) = 0 ∧
   Matrix.trace (homJac 2 (217 / 45) (13 / 3)) = 4 / 15 ∧
   Matrix.det (homJac 2 (217 / 45) (13 / 3)) = 59 / 75 ∧
   (Matrix.trace (homJac 2 (217 / 45) (13 / 3))) ^ 2 -
     4 * Matrix.det (homJac 2 (217 / 45) (13 / 3)) = -(692 / 225) ∧
   homF1 2 (365 / 64) (89 / 16) = 0 ∧ homF2 (365 / 64) (89 / 16) = 0 ∧
   Matrix.trace (homJac 2 (365 / 64) (89 / 16)) = -(127 / 40) ∧
   Matrix.det (homJac 2 (365 / 64) (89 / 16)) = 531 / 800 ∧
   (Matrix.trace (homJac 2 (365 / 64) (89 / 16))) ^ 2 -
     4 * Matrix.det (homJac 2 (365 / 64) (89 / 16)) = (109 / 40) ^ 2)

/-- Target 3: Machine-verified bistability at `λ₁ = 0`, global unistability at `λ₁ = 1`, and
    nonlinear chemical XOR separation of the actual trained RNCRNs from Appendix B. -/
def TargetTrainedToggleAndXORClassification : Prop :=
  -- Piecewise target (Eq. 10) equilibria and stability
  ((∀ x : ℝ, targetUni x = 0 ↔ x = 5) ∧
   (∀ x : ℝ, targetBi x = 0 ↔ x = 2 ∨ x = 5 ∨ x = 8) ∧
   HasDerivAt targetUni (-6) 5 ∧
   HasDerivAt targetBi (-18) 2 ∧ HasDerivAt targetBi 9 5 ∧ HasDerivAt targetBi (-18) 8) ∧
  -- Trained 3-perceptron toggle RNCRN (App. B.1): certified bistability at λ₁ = 0 (≥ 3 equilibria)
  (0 < toggleRNCRN 1 0 ∧ toggleRNCRN 3 0 < 0 ∧ 0 < toggleRNCRN 6 0 ∧ toggleRNCRN 8 0 < 0 ∧
   (∃ x1 x2 x3 : ℝ, 1 < x1 ∧ x1 < 3 ∧ 3 < x2 ∧ x2 < 6 ∧ 6 < x3 ∧ x3 < 8 ∧
     toggleRNCRN x1 0 = 0 ∧ toggleRNCRN x2 0 = 0 ∧ toggleRNCRN x3 0 = 0)) ∧
  -- Trained 3-perceptron toggle RNCRN (App. B.1): certified global unistability on [0, ∞) at λ₁ = 1
  ((∀ x : ℝ, HasDerivAt (fun u => toggleRNCRN u 1) (toggleRNCRNDeriv x 1) x) ∧
   (∀ x : ℝ, 0 ≤ x → toggleRNCRNDeriv x 1 < 0) ∧
   0 < toggleRNCRN 4 1 ∧ toggleRNCRN 5 1 < 0 ∧
   (∃! x : ℝ, 0 ≤ x ∧ toggleRNCRN x 1 = 0) ∧
   (∀ x : ℝ, 0 ≤ x → toggleRNCRN x 1 = 0 → 4 < x ∧ x < 5)) ∧
  -- Trained 4-perceptron XOR classifier (App. B.2): certified nonlinear separation on [0, 2]²
  (rXOR (1 / 2) (1 / 2) < 1 / 100 ∧ rXOR (3 / 2) (3 / 2) < 1 / 100 ∧
   9 / 10 < rXOR (1 / 2) (3 / 2) ∧ 9 / 10 < rXOR (3 / 2) (1 / 2))

/-- Target 4: Algorithm 1 data-defined limit-cycle padding geometry & published erratum audit
    of Section 5.4 / Appendix C.5 pulse-drug classifier threshold and polarity inversion. -/
def TargetDataDefinedPaddingAndPulseClassifierAudit : Prop :=
  -- Algorithm 1 exact radial inward contraction and Pythagorean norm for any unit frame (v̂, n̂)
  (∀ v1 v2 n1 n2 eta delta kappa k : ℝ,
    v1 ^ 2 + v2 ^ 2 = 1 → n1 ^ 2 + n2 ^ 2 = 1 → v1 * n1 + v2 * n2 = 0 →
    0 < eta → 0 < delta → 0 < kappa → 0 < k →
    let wPlus1 := eta * v1 - eta * n1 * Real.exp (kappa * delta * k)
    let wPlus2 := eta * v2 - eta * n2 * Real.exp (kappa * delta * k)
    let wMinus1 := eta * v1 + eta * n1 * Real.exp (kappa * delta * k)
    let wMinus2 := eta * v2 + eta * n2 * Real.exp (kappa * delta * k)
    (k * delta * n1) * wPlus1 + (k * delta * n2) * wPlus2 =
      -(k * delta * eta * Real.exp (kappa * delta * k)) ∧
    (-(k * delta * n1)) * wMinus1 + (-(k * delta * n2)) * wMinus2 =
      -(k * delta * eta * Real.exp (kappa * delta * k)) ∧
    -(k * delta * eta * Real.exp (kappa * delta * k)) < 0 ∧
    wPlus1 ^ 2 + wPlus2 ^ 2 = eta ^ 2 * (1 + Real.exp (2 * kappa * delta * k)) ∧
    wMinus1 ^ 2 + wMinus2 ^ 2 = eta ^ 2 * (1 + Real.exp (2 * kappa * delta * k))) ∧
  -- Positive-quadrant containment for Sec. 5.1 circle (a = 1, b = (2, 2), K = 20, δ = 1/100)
  (∀ s n1 n2 k : ℝ, n1 ^ 2 + n2 ^ 2 = 1 → |k| ≤ 20 →
    4 / 5 ≤ (2 + Real.cos s) + k * (1 / 100) * n1 ∧
    4 / 5 ≤ (2 + Real.sin s) + k * (1 / 100) * n2) ∧
  -- Published Erratum #2: App. C.5 pulse classifier outputs low (< 1/50) on [0, 0.25] and high (> 1) at λ₁ = 3,
  -- refuting Eq. (`eq:target_Glu_R`)'s r̄ = 1 on [0, 0.25] / r̄ = 0.1 on (0.25, ∞) & 10× threshold slip
  (rPulse 0 < 1 / 50 ∧ rPulse (1 / 4) < 1 / 50 ∧ 1 < rPulse 3)

/-- Non-vacuity witness: positive RNCRN rate constants `(β, γ, τ, μ) = (1, 1, 1, 1/10)` and
    homoclinic criticality parameter `λ₁ = 2 ∈ (31/20, 18/5)`. -/
theorem nonvacuous :
    ∃ beta gam tau mu lam : ℝ,
      0 < beta ∧ 0 < gam ∧ 0 < tau ∧ 0 < mu ∧
      31 / 20 < lam ∧ lam < 18 / 5 ∧
      0 < sigmaTrue gam tau 0 := by
  refine ⟨1, 1, 1, 1 / 10, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · unfold sigmaTrue
    have hpos : (0 : ℝ) < Real.sqrt (0 ^ 2 + 4 * 1 * 1) := Real.sqrt_pos.mpr (by norm_num)
    linarith

end BioProblems.Statements.RecurrentNeuralCRNSwitching
