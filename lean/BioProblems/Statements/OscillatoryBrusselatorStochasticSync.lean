import Mathlib

/-!
# Stability and Synchronisation in Modelling an Oscillatory Stochastic Reaction Network

Formal specification for Frederick Truman-Williams (2024),
arXiv:2412.17093 (math.DS, math.PR).
Encodes the Brusselator reaction-rate equations (RRE), unique positive equilibrium (a, b/a)
and Hopf bifurcation threshold b_c = 1 + a^2 (Eq. eq:Fbrus, L381-L386), the Chemical Langevin
Equation (CLE) noise matrix F(x) and strictly positive-definite diffusion covariance
D(x) = F(x) F(x)^T (L387-L391), the Euler-Maruyama discrete-time fixed point and Jacobian
(L382-L385), memoryless RDS with absorption cocycle and cemetery invariance (Theorem rdSthm,
L335-L370), and the Linear Noise Approximation (LNA) two-parameter diffeomorphism flow with
exact noise-independence of perturbations (Theorems stochdiffthm & mftlethm, L496-L533).
-/

namespace BioProblems.OscillatoryBrusselatorStochasticSync

/-- Deterministic Brusselator reaction-rate vector field (L383-L384). -/
def brussRhs1 (a b x1 x2 : ℝ) : ℝ :=
  a - (1 + b) * x1 + x1 ^ 2 * x2

def brussRhs2 (b x1 x2 : ℝ) : ℝ :=
  b * x1 - x1 ^ 2 * x2

/-- Jacobian of the Brusselator RRE at equilibrium (a, b/a). -/
def brussEqJac (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b - 1, a ^ 2; -b, -(a ^ 2)]

/-- Brusselator CLE noise matrix F(x) in R^{2 x 4} (Eq. eq:Fbrus, L387-L390). -/
noncomputable def brussNoiseMat (tau Omega a b x1 x2 : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  let s := Real.sqrt (tau / Omega)
  Matrix.of (fun i j =>
    match i.val, j.val with
    | 0, 0 => s * Real.sqrt a
    | 0, 1 => -s * Real.sqrt x1
    | 0, 2 => -s * Real.sqrt (b * x1)
    | 0, 3 => s * x1 * Real.sqrt x2
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => s * Real.sqrt (b * x1)
    | 1, 3 => -s * x1 * Real.sqrt x2
    | _, _ => 0)

/-- Closed-form CLE diffusion covariance matrix D(x) = F(x) * F(x)^T. -/
noncomputable def brussDiffMat (tau Omega a b x1 x2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := tau / Omega
  !![r * (a + (1 + b) * x1 + x1 ^ 2 * x2), -r * (b * x1 + x1 ^ 2 * x2);
     -r * (b * x1 + x1 ^ 2 * x2), r * (b * x1 + x1 ^ 2 * x2)]

/-- Euler-Maruyama deterministic update F_0(x) = x + tau * f(x) (L382-L385). -/
def eulerStep1 (a b tau x1 x2 : ℝ) : ℝ :=
  x1 + brussRhs1 a b x1 x2 * tau

def eulerStep2 (b tau x1 x2 : ℝ) : ℝ :=
  x2 + brussRhs2 b x1 x2 * tau

/-- Absorbing random dynamical system iteration varphi_n(omega, x) (Eq. varphi, L335-L341). -/
noncomputable def rdsFlow {Omega X : Type*} (M : Set X) (theta : Omega → Omega)
    (f : Omega → X → X) : ℕ → Omega → X → X
  | 0, _, x => x
  | n + 1, w, x =>
      let prev := rdsFlow M theta f n w x
      letI := Classical.propDecidable (prev ∈ M)
      if prev ∈ M then f (theta^[n] w) prev else prev

/-- LNA two-parameter affine stochastic flow Psi_{s,t}(omega*)(x) (Eq. eq:LNAflow, L496). -/
def lnaFlow {d : ℕ} (z : ℝ → (Fin d → ℝ)) (C : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (eta : ℝ → ℝ → (Fin d → ℝ)) (s t : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => z t i + (C s t).mulVec (fun j => x j - z s j) i + eta s t i

/-- Statement 1: Unique positive Brusselator equilibrium (a, b/a), exact Jacobian determinant a^2 > 0
    and trace b - 1 - a^2, yielding exact Hopf threshold b_c = 1 + a^2 (L381-L386). -/
def StatementBrusselatorHopfEquilibrium : Prop :=
  ∀ a b x1 x2 : ℝ, 0 < a → 0 < b →
    (0 < x1 → (brussRhs1 a b x1 x2 = 0 ∧ brussRhs2 b x1 x2 = 0 ↔ x1 = a ∧ x2 = b / a)) ∧
    (brussEqJac a b).det = a ^ 2 ∧
    0 < (brussEqJac a b).det ∧
    (brussEqJac a b).trace = b - 1 - a ^ 2 ∧
    ((brussEqJac a b).trace < 0 ↔ b < 1 + a ^ 2)

/-- Statement 2: Exact CLE diffusion covariance D(x) = F(x) * F(x)^T, symmetry, and strict
    positive definiteness det(D(x)) = (tau/Omega)^2 * (a + x1) * (b*x1 + x1^2*x2) > 0 (L387-L391). -/
def StatementCLEDiffusionCovariance : Prop :=
  ∀ tau Omega a b x1 x2 : ℝ, 0 < tau → 0 < Omega → 0 < a → 0 < b → 0 < x1 → 0 ≤ x2 →
    brussNoiseMat tau Omega a b x1 x2 * (brussNoiseMat tau Omega a b x1 x2).transpose =
      brussDiffMat tau Omega a b x1 x2 ∧
    (brussDiffMat tau Omega a b x1 x2).det =
      (tau / Omega) ^ 2 * (a + x1) * (b * x1 + x1 ^ 2 * x2) ∧
    0 < (brussDiffMat tau Omega a b x1 x2).det ∧
    0 < (brussDiffMat tau Omega a b x1 x2).trace

/-- Statement 3: Euler-Maruyama fixed-point invariance F_0(a, b/a) = (a, b/a) and exact
    discrete-step Jacobian trace and determinant (L382-L385). -/
def StatementEulerMaruyamaFixedPoint : Prop :=
  ∀ a b tau : ℝ, 0 < a →
    eulerStep1 a b tau a (b / a) = a ∧
    eulerStep2 b tau a (b / a) = b / a ∧
    let Jstep : Matrix (Fin 2) (Fin 2) ℝ := 1 + tau • brussEqJac a b
    Jstep.trace = 2 + tau * (b - 1 - a ^ 2) ∧
    Jstep.det = 1 + tau * (b - 1 - a ^ 2) + tau ^ 2 * a ^ 2

/-- Statement 4: Absorbing RDS cemetery invariance and exact cocycle property
    varphi_{n+m}(omega, x) = varphi_n(theta^m omega, varphi_m(omega, x)) (Theorem rdSthm, L335-L370). -/
def StatementAbsorbingRDSCocycle : Prop :=
  ∀ {Omega X : Type*} (M : Set X) (theta : Omega → Omega) (f : Omega → X → X)
    (w : Omega) (x : X) (m n : ℕ),
    (rdsFlow M theta f m w x ∉ M → rdsFlow M theta f (m + n) w x = rdsFlow M theta f m w x) ∧
    rdsFlow M theta f (m + n) w x = rdsFlow M theta f n (theta^[m] w) (rdsFlow M theta f m w x)

/-- Statement 5: LNA two-parameter flow identity, composition law, and exact noise-independence
    of tangent separation Psi_{s,t}(x) - Psi_{s,t}(y) = C(s,t)(x - y) (Theorems stochdiffthm & mftlethm, L496-L533). -/
def StatementLNAFlowAndNoiseIndependence : Prop :=
  ∀ {d : ℕ} (z : ℝ → (Fin d → ℝ)) (C : ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (eta1 eta2 : ℝ → ℝ → (Fin d → ℝ)) (s u t : ℝ) (x y : Fin d → ℝ),
    (C s s = 1 → eta1 s s = 0 → lnaFlow z C eta1 s s x = x) ∧
    (C u t * C s u = C s t →
      (∀ i, eta1 s t i = (C u t).mulVec (eta1 s u) i + eta1 u t i) →
      lnaFlow z C eta1 u t (lnaFlow z C eta1 s u x) = lnaFlow z C eta1 s t x) ∧
    (∀ i, lnaFlow z C eta1 s t x i - lnaFlow z C eta1 s t y i =
      (C s t).mulVec (fun j => x j - y j) i) ∧
    (∀ i, lnaFlow z C eta1 s t x i - lnaFlow z C eta1 s t y i =
      lnaFlow z C eta2 s t x i - lnaFlow z C eta2 s t y i)

theorem nonvacuous :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (brussEqJac a b).trace = 0 ∧ (brussEqJac a b).det = a ^ 2 := by
  refine ⟨1, 2, one_pos, by norm_num, ?_, ?_⟩
  · unfold brussEqJac
    simp [Matrix.trace]
    norm_num
  · unfold brussEqJac
    simp [Matrix.det_fin_two_of]

end BioProblems.OscillatoryBrusselatorStochasticSync
