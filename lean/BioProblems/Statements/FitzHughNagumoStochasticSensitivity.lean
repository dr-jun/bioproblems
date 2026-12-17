import Mathlib

/-!
# Weak-Noise-Induced Transitions and Stochastic Sensitivity in the Bistable FitzHugh–Nagumo Neuron

Source: Yamakou ME, Jost J (2018),
*Weak-noise-induced transitions with inhibition and modulation of neural oscillations*,
*Biological Cybernetics* 112(5):445–463, DOI `10.1007/s00422-018-0770-1`, `PMC6153713`.

We formalize the FitzHugh–Nagumo slow-fast bifurcation analysis (Eqs. 1–6, A.1–A.29) and the
Bashkirtseva–Ryashko stochastic sensitivity matrix theory (Eqs. 9–30), proving three theorem groups
including a two-part published-formula audit:

1. **General Exact Stochastic Sensitivity Matrix `Ω(a, b, c, ε)` & Specialization to Eqs. (11), (12), (16)**
   (`TargetStochasticSensitivityMatrixAndSpecialization`):
   - Solves the 2D continuous Lyapunov equation `J_0 Ω + Ω J_0ᵀ + G = 0` (Eqs. 9–10) in exact closed form
     for arbitrary `(a, b, c, ε)` with `a + c ε ≠ 0` and `a c + b ≠ 0`;
   - Proves `Ω` is symmetric positive definite (`Ω₁₁ > 0, det Ω > 0`) for `b, c, ε > 0, a c + b > 0`
     **if and only if** `ε > ε_{hp} = -a / c` (Eq. 6);
   - At the paper's bistable parameters `(a, b, c) = (-1/20, 1, 2)` (`ε > 1/40`), proves `Ω` reduces
     identically to Eq. (11), its eigenvalues match Eq. (12), and its inverse `Ω⁻¹` matches Eq. (16)
     (`Ω Ω⁻¹ = I₂`, yielding the Mahalanobis metric Eq. 17).
2. **Slow-Fast Cubic Fold Points & Algebraic Hopf Curve Elimination**
   (`TargetSlowFastFoldsAndHopfElimination`):
   - Proves `a² - a + 1 > 0` for all `a ∈ ℝ`, the fold points `v_± = (a + 1)/3 ± √(a² - a + 1)/3`
     are the exact roots of `dw/dv = -3 v² + 2(a + 1) v - a = 0` (Eqs. A.19, A.28–A.29), and
     `v_- < 0 ↔ a < 0`;
   - Proves the exact algebraic equivalence of the squared Hopf bifurcation equation (Eq. A.22)
     and the paper's Eq. (A.23).
3. **Two-Part Published-Paper Audit (Eq. 13 Eigenvectors & Eqs. 20–21/24 Normal Projector)**
   (`TargetPublishedEigenvectorAndProjectorAudit`):
   - **Audit 1 (Eq. 13 Eigenvector Error & Exact Correction)**: For all `ε > 1/40`, the corrected
     eigenvectors `U_{1,2}^{corr}(ε) = (0.2 ε / (-3 ε - 0.9 ∓ √(25 ε² + 5.4 ε + 0.81)), 0.05)ᵀ`
     satisfy `Ω U_{1,2}^{corr} = λ_{1,2} U_{1,2}^{corr}` identically. By contrast, Eq. (13) prints
     `0.04 ε / (-0.3 ε - 0.9 ∓ √(...))` (a `5×` numerator error and `10×` denominator coefficient
     error), which fails `Ω U₁ = λ₁ U₁` at the exact rational witness `ε = 1/5`
     (where `√(25 ε² + 5.4 ε + 0.81) = 17/10`).
   - **Audit 2 (Eqs. 20–21 & 24 Tangent-vs-Normal Projector Confusion)**: Eq. (21) defines the
     unnormalized tangent rank-1 matrix `P_{pub} = v vᵀ` with `v = (f, ε g)ᵀ`, which is neither
     idempotent (`P_{pub}² = ‖v‖² P_{pub}`) nor orthogonal to the orbit tangent (`P_{pub} v = ‖v‖² v ≠ 0`,
     violating `Θ v = 0` for `Θ = μ P`). Replacing `P_{pub}` with the true unit-normal projector
     `P_⊥ = q qᵀ` built from Eq. (28)'s `q = (-ε g, f)ᵀ / ‖v‖` satisfies `P_⊥² = P_⊥`, `P_⊥ v = 0`,
     and `P_⊥ diag(1, 0) P_⊥ = β(t) P_⊥` with `β(t) = ε² g² / (f² + ε² g²)` (reproducing Eq. 30).
-/

noncomputable section

namespace BioProblems.Statements.FitzHughNagumoStochasticSensitivity

/-- General closed-form entries of the 2D Lyapunov solution `Ω(a, b, c, ε)` for Eqs. (9)–(10). -/
def om11Gen (a b c eps : ℝ) : ℝ :=
  (a * c + b + c ^ 2 * eps) / (2 * (a + c * eps) * (a * c + b))

def om12Gen (a b c eps : ℝ) : ℝ :=
  (b * c * eps) / (2 * (a + c * eps) * (a * c + b))

def om22Gen (a b c eps : ℝ) : ℝ :=
  (b ^ 2 * eps) / (2 * (a + c * eps) * (a * c + b))

/-- Published specialized entries of `Ω(ε)` at `(a, b, c) = (-1/20, 1, 2)` (Eq. 11). -/
def om11Pub (eps : ℝ) : ℝ := (4 * eps + 9 / 10) / ((36 / 10) * eps - 9 / 100)
def om12Pub (eps : ℝ) : ℝ := eps / ((18 / 10) * eps - 45 / 1000)
def om22Pub (eps : ℝ) : ℝ := eps / ((36 / 10) * eps - 9 / 100)

/-- Published inverse `Ω⁻¹(ε)` entries (Eq. 16). -/
def omInv11Pub (eps : ℝ) : ℝ := 4 * eps - 1 / 10
def omInv12Pub (eps : ℝ) : ℝ := -8 * eps + 2 / 10
def omInv22Pub (eps : ℝ) : ℝ := (16 * eps ^ 2 + (32 / 10) * eps - 9 / 100) / eps

/-- Discriminant radical `D(ε) = √(25 ε² + 5.4 ε + 0.81)` in Eqs. (12)–(13). -/
def eigRad (eps : ℝ) : ℝ := Real.sqrt (25 * eps ^ 2 + (54 / 10) * eps + 81 / 100)

/-- Published eigenvalues `λ₁(ε), λ₂(ε)` of `Ω(ε)` (Eq. 12). -/
def lam1Pub (eps : ℝ) : ℝ := (5 * eps + 9 / 10 - eigRad eps) / ((72 / 10) * eps - 18 / 100)
def lam2Pub (eps : ℝ) : ℝ := (5 * eps + 9 / 10 + eigRad eps) / ((72 / 10) * eps - 18 / 100)

/-- Published first component of `U₁(ε)` (Eq. 13) vs exact corrected first components. -/
def u1PubFirst (eps : ℝ) : ℝ :=
  ((4 / 100) * eps) / (-(3 / 10) * eps - 9 / 10 - eigRad eps)

def u1CorrFirst (eps : ℝ) : ℝ :=
  ((2 / 10) * eps) / (-3 * eps - 9 / 10 - eigRad eps)

def u2CorrFirst (eps : ℝ) : ℝ :=
  ((2 / 10) * eps) / (-3 * eps - 9 / 10 + eigRad eps)

/-- Cubic nullcline fold points `v_± = (a + 1)/3 ± (1/3) √(a² - a + 1)` (Eqs. A.19, A.29). -/
def vFoldMinus (a : ℝ) : ℝ := (a + 1) / 3 - (1 / 3) * Real.sqrt (a ^ 2 - a + 1)
def vFoldPlus (a : ℝ) : ℝ := (a + 1) / 3 + (1 / 3) * Real.sqrt (a ^ 2 - a + 1)

/-- Target 1: General Lyapunov solution, SPD iff `ε > -a/c`, and specialization Eqs. (11), (12), (16). -/
def TargetStochasticSensitivityMatrixAndSpecialization : Prop :=
  (∀ a b c eps : ℝ, a + c * eps ≠ 0 → a * c + b ≠ 0 →
    let o11 := om11Gen a b c eps
    let o12 := om12Gen a b c eps
    let o22 := om22Gen a b c eps
    (-2 * a * o11 - 2 * o12 + 1 = 0) ∧
    b * eps * o11 + (-a - c * eps) * o12 - o22 = 0 ∧
    2 * b * eps * o12 - 2 * c * eps * o22 = 0 ∧
    o11 * o22 - o12 ^ 2 = b ^ 2 * eps / (4 * (a + c * eps) ^ 2 * (a * c + b))) ∧
  (∀ a b c eps : ℝ, 0 < b → 0 < c → 0 < eps → 0 < a * c + b →
    ((0 < om11Gen a b c eps ∧ 0 < om11Gen a b c eps * om22Gen a b c eps - om12Gen a b c eps ^ 2) ↔
      -a / c < eps)) ∧
  (∀ eps : ℝ, 1 / 40 < eps →
    om11Gen (-1 / 20) 1 2 eps = om11Pub eps ∧
    om12Gen (-1 / 20) 1 2 eps = om12Pub eps ∧
    om22Gen (-1 / 20) 1 2 eps = om22Pub eps ∧
    lam1Pub eps + lam2Pub eps = om11Pub eps + om22Pub eps ∧
    lam1Pub eps * lam2Pub eps = om11Pub eps * om22Pub eps - om12Pub eps ^ 2 ∧
    om11Pub eps * omInv11Pub eps + om12Pub eps * omInv12Pub eps = 1 ∧
    om11Pub eps * omInv12Pub eps + om12Pub eps * omInv22Pub eps = 0 ∧
    om12Pub eps * omInv11Pub eps + om22Pub eps * omInv12Pub eps = 0 ∧
    om12Pub eps * omInv12Pub eps + om22Pub eps * omInv22Pub eps = 1)

/-- Target 2: Slow-fast fold points (`v_- < 0 ↔ a < 0`) and exact Hopf elimination Eq. (A.23). -/
def TargetSlowFastFoldsAndHopfElimination : Prop :=
  (∀ a : ℝ,
    0 < a ^ 2 - a + 1 ∧
    -3 * (vFoldMinus a) ^ 2 + 2 * (a + 1) * (vFoldMinus a) - a = 0 ∧
    -3 * (vFoldPlus a) ^ 2 + 2 * (a + 1) * (vFoldPlus a) - a = 0 ∧
    (vFoldMinus a < 0 ↔ a < 0)) ∧
  (∀ a b c eps : ℝ, c ≠ 0 →
    let r := b / c
    ((1 / 4) * (a - 1) ^ 4 + (3 * r - eps * c) ^ 2 - (a - 1) ^ 2 * (3 * r - eps * c) =
      (1 / 4) * (a - 1) ^ 2 * (a + 1) ^ 2 - (a + 1) ^ 2 * r) ↔
    ((a - 1) ^ 2 * (-a - 2 * r) + 4 * a * r + 9 * r ^ 2 + eps ^ 2 * c ^ 2 =
      eps * (-(a - 1) ^ 2 * c + 6 * b)))

/-- Target 3: Audit of Eq. (13) eigenvectors (with exact rational witness `ε = 1/5`) and
    Eqs. (20)–(21)/(24)/(30) tangent-vs-normal projector correction. -/
def TargetPublishedEigenvectorAndProjectorAudit : Prop :=
  (∀ eps : ℝ, 1 / 40 < eps →
    om11Pub eps * u1CorrFirst eps + om12Pub eps * (1 / 20) = lam1Pub eps * u1CorrFirst eps ∧
    om12Pub eps * u1CorrFirst eps + om22Pub eps * (1 / 20) = lam1Pub eps * (1 / 20) ∧
    om11Pub eps * u2CorrFirst eps + om12Pub eps * (1 / 20) = lam2Pub eps * u2CorrFirst eps ∧
    om12Pub eps * u2CorrFirst eps + om22Pub eps * (1 / 20) = lam2Pub eps * (1 / 20)) ∧
  (eigRad (1 / 5) = 17 / 10 ∧
    om11Pub (1 / 5) * u1PubFirst (1 / 5) + om12Pub (1 / 5) * (1 / 20) ≠
      lam1Pub (1 / 5) * u1PubFirst (1 / 5)) ∧
  (∀ f eg : ℝ,
    let s := f ^ 2 + eg ^ 2
    0 < s →
    let p11 := f ^ 2
    let p12 := f * eg
    let p22 := eg ^ 2
    let q11 := eg ^ 2 / s
    let q12 := -(f * eg) / s
    let q22 := f ^ 2 / s
    let beta := eg ^ 2 / s
    -- Published tangent matrix `P_pub` maps tangent `(f, eg)` to `s • (f, eg) ≠ 0`
    (p11 * f + p12 * eg = s * f ∧ p12 * f + p22 * eg = s * eg ∧ (s * f ≠ 0 ∨ s * eg ≠ 0)) ∧
    -- Corrected normal projector `P_⊥ = q qᵀ` is idempotent, orthogonal to `(f, eg)`,
    -- and satisfies `P_⊥ diag(1, 0) P_⊥ = β P_⊥` (Eq. 30)
    (q11 * q11 + q12 * q12 = q11 ∧ q11 * q12 + q12 * q22 = q12 ∧ q12 * q12 + q22 * q22 = q22) ∧
    (q11 * f + q12 * eg = 0 ∧ q12 * f + q22 * eg = 0) ∧
    (q11 * q11 = beta * q11 ∧ q11 * q12 = beta * q12 ∧ q12 * q12 = beta * q22))

/-- Non-vacuity witness: Yamakou & Jost (2018) bistable parameter set `a = -0.05, b = 1, c = 2`
    at `ε = 0.2 > ε_{hp} = 0.025`. -/
theorem nonvacuous :
    ∃ a b c eps : ℝ,
      a = -1 / 20 ∧ b = 1 ∧ c = 2 ∧ eps = 1 / 5 ∧
      0 < b ∧ 0 < c ∧ 0 < eps ∧ 0 < a * c + b ∧ -a / c < eps := by
  refine ⟨-1 / 20, 1, 2, 1 / 5, rfl, rfl, rfl, rfl, ?_⟩
  norm_num

end BioProblems.Statements.FitzHughNagumoStochasticSensitivity
