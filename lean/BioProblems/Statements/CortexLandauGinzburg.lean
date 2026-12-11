import Mathlib

/-!
# Landau–Ginzburg Mean-Field Theory of Cortex Dynamics: Tricriticality & Edge of Synchronization

Source: di Santo S, Villegas P, Burioni R, Muñoz MA (2018),
*Landau-Ginzburg theory of cortex dynamics: Scale-free avalanches emerge at the edge of
synchronization*, Proc. Natl. Acad. Sci. U.S.A. 115(7):E1356–E1365
(`DOI: 10.1073/pnas.1712989115`, `arXiv:1801.10356`).

We formalize the mesoscopic single-unit cortical activity (`ρ`) and synaptic-resource (`R`)
Landau–Ginzburg ODE (Eqs. 1–2):
`dρ/dt = (-a + R) ρ + b ρ² - ρ³ + h`,
`dR/dt = (ξ - R) / τ_R - R ρ / τ_D`.

We establish three core phase-diagram theorems governing cortical down-states, up/down
bistability (Scenario B), and oscillatory synchronization (Scenario A):
1. **Synaptic Resource Invariance & Down-State Stability Threshold**: For `ρ ≥ 0`, the synaptic
   resource strip `R ∈ [0, ξ]` is positively invariant; at `h = 0`, the quiescent down-state
   `(0, ξ)` has exact Jacobian eigenvalues `ξ - a` and `-1/τ_R`, losing linear stability at the
   exact threshold `ξ_c = a`.
2. **Exact Active-State Cubic Reduction & Tricritical Bistability Boundary**: Eliminating
   `R*(ρ) = ξ / (1 + α ρ)` (`α = τ_R / τ_D`) reduces active steady states (`h = 0, ρ > 0`) to
   `P(ρ) = α ρ³ + (1 - α b) ρ² + (α a - b) ρ + (a - ξ) = 0`. When `b > α a` (slow synaptic
   depletion, Scenario B), a strictly positive up-state coexists already at `ξ = a` (and below);
   when `b ≤ α a` and `α b ≤ 1`, no positive active state can exist for `ξ ≤ a`.
3. **Exact Active-State Jacobian & Sharp Necessary Condition for Hopf Synchronization**:
   At every active steady state `(ρ*, R*)` (`h = 0, ρ* > 0`), the exact Jacobian trace satisfies
   `tr(J) = -2 (ρ* - (b - 1/τ_D)/4)² + ((b - 1/τ_D)² - 8/τ_R)/8`. Consequently, Hopf
   oscillatory instability (`tr(J) > 0`) is strictly impossible unless `b > 1/τ_D` and
   `τ_R (b - 1/τ_D)² > 8` — pinning down the exact parameter barrier for the edge of
   cortical synchronization.
-/

namespace BioProblems.Statements.CortexLandauGinzburg

/-- Positive biophysical parameters of the cortical Landau–Ginzburg model (Eqs. 1–2). -/
structure CortexLGParams where
  a : ℝ
  b : ℝ
  xi : ℝ
  tauR : ℝ
  tauD : ℝ
  h_a : 0 < a
  h_b : 0 < b
  h_xi : 0 < xi
  h_tauR : 0 < tauR
  h_tauD : 0 < tauD

/-- Dimensionless recovery-to-depletion timescale ratio `α = τ_R / τ_D`. -/
noncomputable def alpha (p : CortexLGParams) : ℝ :=
  p.tauR / p.tauD

/-- Cortical activity ODE RHS (Eq. 1): `dρ/dt = (-a + R) ρ + b ρ² - ρ³ + h`. -/
def drho (p : CortexLGParams) (h rho R : ℝ) : ℝ :=
  (-p.a + R) * rho + p.b * rho ^ 2 - rho ^ 3 + h

/-- Synaptic resource ODE RHS (Eq. 2): `dR/dt = (ξ - R)/τ_R - R ρ / τ_D`. -/
noncomputable def dR (p : CortexLGParams) (rho R : ℝ) : ℝ :=
  (p.xi - R) / p.tauR - R * rho / p.tauD

/-- Synaptic resource nullcline `R*(ρ) = ξ / (1 + α ρ)` solving `dR/dt = 0`. -/
noncomputable def RNullcline (p : CortexLGParams) (rho : ℝ) : ℝ :=
  p.xi / (1 + alpha p * rho)

/-- Reduced active-equilibrium cubic polynomial (Eqs. 1–2 at `h = 0`, `ρ > 0`). -/
noncomputable def activePoly (p : CortexLGParams) (rho : ℝ) : ℝ :=
  alpha p * rho ^ 3 + (1 - alpha p * p.b) * rho ^ 2 + (alpha p * p.a - p.b) * rho + (p.a - p.xi)

/-- Exact 2×2 Jacobian entries of `(drho, dR)` at `(rho, R)`. -/
def jac11 (p : CortexLGParams) (rho R : ℝ) : ℝ :=
  -p.a + R + 2 * p.b * rho - 3 * rho ^ 2

def jac12 (rho : ℝ) : ℝ := rho

noncomputable def jac21 (p : CortexLGParams) (R : ℝ) : ℝ :=
  -R / p.tauD

noncomputable def jac22 (p : CortexLGParams) (rho : ℝ) : ℝ :=
  -(1 / p.tauR + rho / p.tauD)

noncomputable def jacTrace (p : CortexLGParams) (rho R : ℝ) : ℝ :=
  jac11 p rho R + jac22 p rho

noncomputable def jacDet (p : CortexLGParams) (rho R : ℝ) : ℝ :=
  jac11 p rho R * jac22 p rho - jac12 rho * jac21 p R

/-- Target 1: Synaptic-resource strip invariance and down-state `(0, ξ)` stability threshold. -/
def TargetDownStateAndInvariance : Prop :=
  (∀ (p : CortexLGParams) (rho : ℝ), 0 ≤ rho →
    0 < dR p rho 0 ∧ dR p rho p.xi ≤ 0) ∧
  (∀ (p : CortexLGParams),
    drho p 0 0 p.xi = 0 ∧ dR p 0 p.xi = 0 ∧
    jac11 p 0 p.xi = p.xi - p.a ∧ jac12 0 = 0 ∧ jac22 p 0 = -(1 / p.tauR) ∧
    (p.xi < p.a → jacTrace p 0 p.xi < 0 ∧ 0 < jacDet p 0 p.xi) ∧
    (p.a < p.xi → jacDet p 0 p.xi < 0))

/-- Target 2: Exact active-equilibrium cubic reduction and tricritical bistability criterion. -/
def TargetActiveCubicAndTricriticality : Prop :=
  (∀ (p : CortexLGParams) (rho : ℝ), 0 ≤ rho →
    dR p rho (RNullcline p rho) = 0 ∧
    drho p 0 rho (RNullcline p rho) = -(rho * activePoly p rho) / (1 + alpha p * rho)) ∧
  (∀ (p : CortexLGParams), p.xi = p.a → alpha p * p.a < p.b →
    ∃ rhoStar : ℝ, 0 < rhoStar ∧
      drho p 0 rhoStar (RNullcline p rhoStar) = 0 ∧
      dR p rhoStar (RNullcline p rhoStar) = 0) ∧
  (∀ (p : CortexLGParams) (rho : ℝ),
    p.xi ≤ p.a → p.b ≤ alpha p * p.a → alpha p * p.b ≤ 1 → 0 < rho →
    0 < activePoly p rho)

/-- Target 3: Exact active-state trace/determinant reduction and sharp necessary condition
`τ_R (b - 1/τ_D)² > 8` for oscillatory Hopf synchronization. -/
def TargetHopfSynchronizationBarrier : Prop :=
  (∀ (p : CortexLGParams) (rho R : ℝ),
    0 < rho → drho p 0 rho R = 0 →
    jacTrace p rho R =
      -2 * (rho - (p.b - 1 / p.tauD) / 4) ^ 2 + ((p.b - 1 / p.tauD) ^ 2 - 8 / p.tauR) / 8 ∧
    jacDet p rho R =
      (2 * rho ^ 2 - p.b * rho) * (1 / p.tauR + rho / p.tauD) + rho * R / p.tauD) ∧
  (∀ (p : CortexLGParams) (rho R : ℝ),
    0 < rho → drho p 0 rho R = 0 →
    p.tauR * (p.b - 1 / p.tauD) ^ 2 ≤ 8 →
    jacTrace p rho R ≤ 0) ∧
  (∀ (p : CortexLGParams) (rho R : ℝ),
    0 < rho → drho p 0 rho R = 0 →
    p.b ≤ 1 / p.tauD →
    jacTrace p rho R < 0)

/-- Non-vacuity witness using the nominal Fig. 1 parameters of di Santo et al. (2018):
`a = 0.6`, `b = 1.3`, `ξ = 1.6`, `τ_R = 1000`, `τ_D = 62.5` (Scenario A Hopf regime). -/
theorem nonvacuous :
    ∃ p : CortexLGParams, 8 < p.tauR * (p.b - 1 / p.tauD) ^ 2 := by
  refine ⟨{
    a := 3 / 5, b := 13 / 10, xi := 8 / 5, tauR := 1000, tauD := 125 / 2
    h_a := by norm_num
    h_b := by norm_num
    h_xi := by norm_num
    h_tauR := by norm_num
    h_tauD := by norm_num
  }, ?_⟩
  norm_num

end BioProblems.Statements.CortexLandauGinzburg
