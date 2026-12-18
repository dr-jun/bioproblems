import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Deterministic 3D Tsodyks-Markram Short-Term Synaptic Plasticity Model:
# Invariant Domain, Dissipativity, Equilibria, Bifurcations, and Shilnikov Saddle-Focus Theory

Formalizes the deterministic 3D Tsodyks-Markram (TM) short-term synaptic plasticity (STSP)
mean-field ODE studied in Cortes, Desroches, Rodrigues, Veltz, Munoz, and Sejnowski (2013),
*Proc. Natl. Acad. Sci. USA* 110(41):16610-16615 (`arXiv:1309.7966`):

  tau * E'(t) = -E(t) + g(J * u(t) * x(t) * E(t) + I0)
  x'(t)       = (1 - x(t)) / tauD - u(t) * E(t) * x(t)
  u'(t)       = U * E(t) * (1 - u(t)) - (u(t) - U) / tauF

with smooth rectifying gain function `g(z) = alpha * log (1 + exp (z / alpha))`.

Definitions cover:
1. Biophysical parameter structure `TMParams` and the exact Table S1 parameter set
   `cortes2013Params` (`tau = 0.013`, `tauD = 0.2`, `tauF = 1.5`, `U = 0.3`, `J = 3.07`, `alpha = 1.5`).
2. Vector field `(tmRHS_E, tmRHS_x, tmRHS_u)`, equilibrium predicate `isEquilibrium`,
   1D equilibrium reduction `(uEq, xEq, recDrive, I0Eq, dI0Eq)`, and excitation-inhibition balance ratio.
3. Exact 3x3 equilibrium Jacobian `tmJacEq` and cubic characteristic invariants
   `(charC2, charC1, charC0, hopfQty, shilnikovPoly, cubicDisc)` providing root-free algebraic
   characterizations of Routh-Hurwitz stability, Hopf bifurcations, classic Shilnikov saddle-foci
   (`lam1 > 0 > rho`, `sigma = lam1 + rho > 0`), and tame opposite-direction saddle-foci
   (`lam1 < 0 < rho`, `sigma > 0`).
-/

namespace BioProblems.TsodyksMarkramSTPBifurcation

noncomputable section

/-- Positive biophysical parameters of the continuous-time Tsodyks-Markram STSP ODE
    (Cortes et al. 2013, Materials and Methods, p. 5 & Table S1). -/
structure TMParams where
  /-- Membrane / activity integration time constant tau > 0 (seconds). -/
  tau : ℝ
  /-- Synaptic depression recovery time constant tauD > 0 (seconds). -/
  tauD : ℝ
  /-- Synaptic facilitation decay time constant tauF > 0 (seconds). -/
  tauF : ℝ
  /-- Baseline release probability U in (0, 1). -/
  U : ℝ
  /-- Recurrent excitatory synaptic coupling strength J > 0. -/
  J : ℝ
  /-- Gain function softness/amplification parameter alpha > 0. -/
  alpha : ℝ
  htau : 0 < tau
  htauD : 0 < tauD
  htauF : 0 < tauF
  hU_pos : 0 < U
  hU_lt_one : U < 1
  hJ : 0 < J
  halpha : 0 < alpha

/-- Exact Table S1 parameter values of Cortes et al. (2013) (Fig. 2, J = 3.07; also confirmed
    in co-author R. Veltz's BifurcationKit.jl Tsodyks-Markram neural mass benchmark):
    tau = 0.013 s, tauD = 0.2 s, tauF = 1.5 s, U = 0.3, J = 3.07, alpha = 1.5. -/
def cortes2013Params : TMParams where
  tau := 13 / 1000
  tauD := 1 / 5
  tauF := 3 / 2
  U := 3 / 10
  J := 307 / 100
  alpha := 3 / 2
  htau := by norm_num
  htauD := by norm_num
  htauF := by norm_num
  hU_pos := by norm_num
  hU_lt_one := by norm_num
  hJ := by norm_num
  halpha := by norm_num

/-- Smooth rectifying gain function g(z) = alpha * log (1 + exp (z / alpha))
    (Cortes et al. 2013, Model, p. 2). -/
def gain (alpha z : ℝ) : ℝ :=
  alpha * Real.log (1 + Real.exp (z / alpha))

/-- Exact derivative g'(z) = 1 / (1 + exp (-z / alpha)) of the gain function. -/
def gainDeriv (alpha z : ℝ) : ℝ :=
  1 / (1 + Real.exp (-z / alpha))

/-- Excitatory population rate ODE right-hand side dE/dt
    (Cortes et al. 2013, Materials and Methods, p. 5). -/
def tmRHS_E (P : TMParams) (I0 E x u : ℝ) : ℝ :=
  (-E + gain P.alpha (P.J * u * x * E + I0)) / P.tau

/-- Synaptic depression ODE right-hand side dx/dt
    (Cortes et al. 2013, Materials and Methods, p. 5). -/
def tmRHS_x (P : TMParams) (E x u : ℝ) : ℝ :=
  (1 - x) / P.tauD - u * E * x

/-- Synaptic facilitation ODE right-hand side du/dt
    (Cortes et al. 2013, Materials and Methods, p. 5). -/
def tmRHS_u (P : TMParams) (E u : ℝ) : ℝ :=
  P.U * E * (1 - u) - (u - P.U) / P.tauF

/-- Equilibrium (fixed point) predicate for the 3D Tsodyks-Markram ODE at external input I0. -/
def isEquilibrium (P : TMParams) (I0 E x u : ℝ) : Prop :=
  tmRHS_E P I0 E x u = 0 ∧ tmRHS_x P E x u = 0 ∧ tmRHS_u P E u = 0

/-- Steady-state facilitation variable u*(E) solving du/dt = 0. -/
def uEq (P : TMParams) (E : ℝ) : ℝ :=
  P.U * (1 + P.tauF * E) / (1 + P.U * P.tauF * E)

/-- Steady-state depression (available resource) variable x*(E) solving dx/dt = 0. -/
def xEq (P : TMParams) (E : ℝ) : ℝ :=
  1 / (1 + P.tauD * uEq P E * E)

/-- Steady-state recurrent excitatory synaptic input Phi(E) = J * u*(E) * x*(E) * E. -/
def recDrive (P : TMParams) (E : ℝ) : ℝ :=
  P.J * uEq P E * xEq P E * E

/-- Exact 1D bifurcation curve I0(E) = alpha * log (exp (E / alpha) - 1) - J * u*(E) * x*(E) * E
    parametrizing all equilibria of the 3D TM model by firing rate E > 0 (Fig. 2). -/
def I0Eq (P : TMParams) (E : ℝ) : ℝ :=
  P.alpha * Real.log (Real.exp (E / P.alpha) - 1) - recDrive P E

/-- Exact equilibrium gain slope g'(J u* x* E + I0) = 1 - exp (-E / alpha). -/
def eqGainDeriv (P : TMParams) (E : ℝ) : ℝ :=
  1 - Real.exp (-E / P.alpha)

/-- Closed-form derivative d(recDrive)/dE of the steady-state recurrent drive. -/
def dRecDrive (P : TMParams) (E : ℝ) : ℝ :=
  let q := uEq P E * E
  let dq := 1 - (1 - P.U) / (1 + P.U * P.tauF * E) ^ 2
  P.J * dq / (1 + P.tauD * q) ^ 2

/-- Closed-form derivative dI0Eq/dE = 1 / (1 - exp (-E / alpha)) - d(recDrive)/dE. -/
def dI0Eq (P : TMParams) (E : ℝ) : ℝ :=
  1 / eqGainDeriv P E - dRecDrive P E

/-- Excitation-inhibition balance ratio J * u * x * E / |I0|
    (Cortes et al. 2013, Discussion: Complex Inputs and Balanced States, p. 5). -/
def eiBalanceRatio (P : TMParams) (I0 E x u : ℝ) : ℝ :=
  (P.J * u * x * E) / |I0|

/-- Exact 3x3 Jacobian matrix of the TM ODE evaluated along the equilibrium curve
    (E, x*(E), u*(E)), using g'(J u* x* E + I0) = 1 - exp (-E / alpha). -/
def tmJacEq (P : TMParams) (E : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := uEq P E
  let x := xEq P E
  let gp := eqGainDeriv P E
  !![(-1 + gp * P.J * u * x) / P.tau, (gp * P.J * u * E) / P.tau, (gp * P.J * x * E) / P.tau;
     -(u * x), -(1 / P.tauD + u * E), -(x * E);
     P.U * (1 - u), 0, -(1 / P.tauF + P.U * E)]

/-- Coefficient c2 = -tr(M) of the monic characteristic polynomial lambda^3 + c2*lambda^2 + c1*lambda + c0. -/
def charC2 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(M 0 0 + M 1 1 + M 2 2)

/-- Coefficient c1 (sum of 2x2 principal minors) of the monic characteristic polynomial of M. -/
def charC1 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (M 0 0 * M 1 1 - M 0 1 * M 1 0) +
  (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
  (M 1 1 * M 2 2 - M 1 2 * M 2 1)

/-- Coefficient c0 = -det(M) of the monic characteristic polynomial of M. -/
def charC0 (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -M.det

/-- 3D Routh-Hurwitz / Hopf invariant H = c2 * c1 - c0 = -2 * rho * (sigma^2 + omega^2). -/
def hopfQty (c2 c1 c0 : ℝ) : ℝ :=
  c2 * c1 - c0

/-- Exact root-free Shilnikov saddle-quantity indicator
    S(c2, c1, c0) = -(2 * c2^3 + c1 * c2 + c0) = 2 * sigma * ((lam1 + 3 * rho)^2 + omega^2). -/
def shilnikovPoly (c2 c1 c0 : ℝ) : ℝ :=
  -(2 * c2 ^ 3 + c1 * c2 + c0)

/-- Cubic discriminant Delta = 18 c2 c1 c0 - 4 c2^3 c0 + c2^2 c1^2 - 4 c1^3 - 27 c0^2;
    Delta < 0 iff the real cubic has one real root and a non-real complex-conjugate pair. -/
def cubicDisc (c2 c1 c0 : ℝ) : ℝ :=
  18 * c2 * c1 * c0 - 4 * c2 ^ 3 * c0 + c2 ^ 2 * c1 ^ 2 - 4 * c1 ^ 3 - 27 * c0 ^ 2

/-- 3D Routh-Hurwitz strict asymptotic stability criterion (all eigenvalues have Re(lambda) < 0). -/
def isRouthHurwitz3 (c2 c1 c0 : ℝ) : Prop :=
  0 < c2 ∧ 0 < c0 ∧ 0 < hopfQty c2 c1 c0

/-- Root-free algebraic certificate for a classic chaotic Shilnikov saddle-focus:
    complex-conjugate pair (Delta < 0), 1D unstable real eigenvalue lam1 > 0 (c0 < 0),
    2D stable spiral Re(lam2,3) = rho < 0 (H > 0), and positive saddle quantity
    sigma = lam1 + rho > 0 (shilnikovPoly > 0, equivalently |rho| < lam1). -/
def isClassicShilnikovFocus (c2 c1 c0 : ℝ) : Prop :=
  cubicDisc c2 c1 c0 < 0 ∧ c0 < 0 ∧ 0 < hopfQty c2 c1 c0 ∧ 0 < shilnikovPoly c2 c1 c0

/-- Root-free algebraic certificate for a tame (non-Shilnikov) opposite-direction saddle-focus:
    complex-conjugate pair (Delta < 0), 1D stable real eigenvalue lam1 < 0 (c0 > 0),
    2D unstable spiral Re(lam2,3) = rho > 0 (H < 0), and positive saddle quantity
    sigma = lam1 + rho > 0 (shilnikovPoly > 0, equivalently |lam1| < |rho|), so Shilnikov chaos fails. -/
def isTameOppositeFocus (c2 c1 c0 : ℝ) : Prop :=
  cubicDisc c2 c1 c0 < 0 ∧ 0 < c0 ∧ hopfQty c2 c1 c0 < 0 ∧ 0 < shilnikovPoly c2 c1 c0

/-- Non-vacuity witness: the Cortes et al. (2013) Table S1 parameter set `cortes2013Params`
    satisfies all strict biophysical positivity constraints and yields an interior steady-state
    plasticity point `(uEq 3, xEq 3)` with strictly bounded recurrent excitatory drive. -/
theorem nonvacuous :
    cortes2013Params.U < uEq cortes2013Params 3 ∧
    uEq cortes2013Params 3 < 1 ∧
    0 < xEq cortes2013Params 3 ∧
    xEq cortes2013Params 3 < 1 ∧
    0 < recDrive cortes2013Params 3 ∧
    recDrive cortes2013Params 3 < cortes2013Params.J / cortes2013Params.tauD := by
  simp only [cortes2013Params, uEq, xEq, recDrive]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end BioProblems.TsodyksMarkramSTPBifurcation
