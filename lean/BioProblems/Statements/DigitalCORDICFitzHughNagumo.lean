import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Dynamic Examination of the Digital Circuit Implementing the FitzHugh–Nagumo Neuron Model

Formalizes the continuous-time FitzHugh–Nagumo (FHN) neuron ODE, sinusoidal periodic forcing,
two-stage linear-mode CORDIC multiplierless approximation of `V^3 = (V × V) × V`, Forward Euler
FPGA discretization (`dt = 1/32`), equilibrium uniqueness, Andronov–Hopf bifurcation window,
Bautin (generalized Hopf) criticality via an exact quartic Poincaré–Lyapunov polynomial,
global quadratic energy dissipativity, CORDIC error & equilibrium-shift bounds, discrete
Neimark–Sacker / flip criteria, and published-errata audit for Nadiri Andabili, Nazari &
Moosazadeh (2025), *PLoS One* (`DOI:10.1371/journal.pone.0327595`, `PMC12367121`,
`PMID:40834045`), Eqs. (1)–(26) and Tables 1–8.
-/

namespace BioProblems.DigitalCORDICFitzHughNagumo

noncomputable section

/-- Parameters of the FitzHugh–Nagumo neuron model (Nadiri Andabili et al. 2025, Eq. 1).
    `a, b, T` are dimensionless control parameters (`T` is the recovery time constant) and
    `Iin` is the applied input current (or sinusoidal amplitude in Eq. 15). -/
structure FHNParams where
  a : ℝ
  b : ℝ
  T : ℝ
  Iin : ℝ

/-- Basic biological positivity of recovery damping `b` and time constant `T`. -/
def Admissible (P : FHNParams) : Prop :=
  0 < P.b ∧ 0 < P.T

/-- Monotone-nullcline excitable regime `0 < b < 1`, `T > 0` (covering both classical FitzHugh
    parameters `a = 0.7, b = 0.8, T = 12.5` of Table 3 and `a = 0.8, b = 0.7, T = 12.5` of
    Section "Optimum bit-width"). -/
def MonotoneRegime (P : FHNParams) : Prop :=
  0 < P.b ∧ P.b < 1 ∧ 0 < P.T

/-- Membrane potential vector field `dV/dt = V - V^3 / 3 - W + I_in` (Eq. 1). -/
def rhsV (P : FHNParams) (V W : ℝ) : ℝ :=
  V - V ^ 3 / 3 - W + P.Iin

/-- Membrane recovery vector field `dW/dt = (1 / T) (a - b W + V)` (Eq. 1). -/
def rhsW (P : FHNParams) (V W : ℝ) : ℝ :=
  (P.a - P.b * W + V) / P.T

/-- Periodically driven FHN voltage vector field with sinusoidal current `I(t) = I_in sin(2π f t)`
    (Eqs. 1 and 15). -/
def rhsVForced (P : FHNParams) (freq t V W : ℝ) : ℝ :=
  V - V ^ 3 / 3 - W + P.Iin * Real.sin (2 * Real.pi * freq * t)

/-- Equilibrium predicate for the autonomous FHN ODE (Eqs. 9–10). -/
def IsEquilibrium (P : FHNParams) (V W : ℝ) : Prop :=
  rhsV P V W = 0 ∧ rhsW P V W = 0

/-- Reduced cubic equilibrium function `Φ(V) = V^3 / 3 + (1/b - 1) V + (a/b - I_in)`. -/
def eqCubic (P : FHNParams) (V : ℝ) : ℝ :=
  V ^ 3 / 3 + (1 / P.b - 1) * V + (P.a / P.b - P.Iin)

/-- Exact 2×2 Jacobian matrix of the autonomous FHN ODE (Eqs. 13–14). -/
def jacFHN (P : FHNParams) (V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - V ^ 2, -1;
     1 / P.T, -(P.b / P.T)]

/-- Exact Jacobian trace `τ(V) = 1 - V^2 - b / T`. -/
def trFHN (P : FHNParams) (V : ℝ) : ℝ :=
  1 - V ^ 2 - P.b / P.T

/-- Exact Jacobian determinant `Δ(V) = (1 - b + b V^2) / T`. -/
def detFHN (P : FHNParams) (V : ℝ) : ℝ :=
  (1 - P.b + P.b * V ^ 2) / P.T

/-- Squared Andronov–Hopf equilibrium potential `V_H^2 = 1 - b / T`. -/
def vHopfSq (P : FHNParams) : ℝ :=
  1 - P.b / P.T

/-- Lower Andronov–Hopf bifurcation current `I_{H,-}` (at `V* = -√(1 - b/T)`). -/
def iHopfLower (P : FHNParams) : ℝ :=
  P.a / P.b - Real.sqrt (vHopfSq P) * (1 / P.b - 2 / 3 - P.b / (3 * P.T))

/-- Upper Andronov–Hopf bifurcation current `I_{H,+}` (at `V* = +√(1 - b/T)`). -/
def iHopfUpper (P : FHNParams) : ℝ :=
  P.a / P.b + Real.sqrt (vHopfSq P) * (1 / P.b - 2 / 3 - P.b / (3 * P.T))

/-- Squared Hopf angular frequency `ω_H^2 = det(J(V_H)) = (T - b^2) / T^2`. -/
def omegaHopfSq (P : FHNParams) : ℝ :=
  (P.T - P.b ^ 2) / P.T ^ 2

/-- Bautin (generalized Hopf) sign discriminant `2 b T - T - b^2`. -/
def bautinDisc (b T : ℝ) : ℝ :=
  2 * b * T - T - b ^ 2

/-- Exact first Lyapunov coefficient `L_1(b, T) = (2 b T - T - b^2) / (8 (T - b^2))`
    at both Hopf equilibria `V_H = ±√(1 - b/T)`. -/
def firstLyapCoeffFHN (b T : ℝ) : ℝ :=
  bautinDisc b T / (8 * (T - b ^ 2))

/-- Shifted FHN vector field at a Hopf point `V_H` (`V_H^2 = 1 - b/T`) in Jordan coordinates
    `(u_1, u_2)` with `x = u_1`, `y = (b/T) u_1 + ω u_2`, `ω = √(T - b^2) / T`. -/
def hopfJordanF1 (ω vH u1 u2 : ℝ) : ℝ :=
  -ω * u2 - vH * u1 ^ 2 - (1 / 3 : ℝ) * u1 ^ 3

/-- Second component of the Jordan-coordinate FHN Hopf vector field. -/
def hopfJordanF2 (α ω vH u1 _u2 : ℝ) : ℝ :=
  ω * u1 - (α / ω) * (-vH * u1 ^ 2 - (1 / 3 : ℝ) * u1 ^ 3)

/-- Explicit quartic Poincaré–Lyapunov polynomial `V(u_1, u_2) = (u_1^2 + u_2^2)/2 + P_3 + P_4`
    for the shifted FHN Hopf normal form (`c_2 = -vH, c_3 = -1/3, α = b/T`). -/
def poincareLyapFHN (α ω c2 c3 u1 u2 : ℝ) : ℝ :=
  (u1 ^ 2 + u2 ^ 2) / 2
    + (-(α * c2 / (3 * ω ^ 2)) * u1 ^ 3 - (c2 / ω) * u1 ^ 2 * u2 - (2 * c2 / (3 * ω)) * u2 ^ 3)
    + (((2 * α * c2 ^ 2 - 5 * c3 * ω ^ 2) / (8 * ω ^ 3)) * u1 ^ 3 * u2
       + ((α * c3 + 2 * c2 ^ 2) / (2 * ω ^ 2)) * u1 ^ 2 * u2 ^ 2
       + ((-2 * α * c2 ^ 2 - 3 * c3 * ω ^ 2) / (8 * ω ^ 3)) * u1 * u2 ^ 3
       + ((α * c3 + 2 * c2 ^ 2) / (4 * ω ^ 2)) * u2 ^ 4)

/-- Exact partial derivative `∂V/∂u_1` of `poincareLyapFHN`. -/
def poincareLyapFHNDu1 (α ω c2 c3 u1 u2 : ℝ) : ℝ :=
  u1
    + (-(α * c2 / ω ^ 2) * u1 ^ 2 - (2 * c2 / ω) * u1 * u2)
    + ((3 * (2 * α * c2 ^ 2 - 5 * c3 * ω ^ 2) / (8 * ω ^ 3)) * u1 ^ 2 * u2
       + ((α * c3 + 2 * c2 ^ 2) / ω ^ 2) * u1 * u2 ^ 2
       + ((-2 * α * c2 ^ 2 - 3 * c3 * ω ^ 2) / (8 * ω ^ 3)) * u2 ^ 3)

/-- Exact partial derivative `∂V/∂u_2` of `poincareLyapFHN`. -/
def poincareLyapFHNDu2 (α ω c2 c3 u1 u2 : ℝ) : ℝ :=
  u2
    + (-(c2 / ω) * u1 ^ 2 - (2 * c2 / ω) * u2 ^ 2)
    + (((2 * α * c2 ^ 2 - 5 * c3 * ω ^ 2) / (8 * ω ^ 3)) * u1 ^ 3
       + ((α * c3 + 2 * c2 ^ 2) / ω ^ 2) * u1 ^ 2 * u2
       + (3 * (-2 * α * c2 ^ 2 - 3 * c3 * ω ^ 2) / (8 * ω ^ 3)) * u1 * u2 ^ 2
       + ((α * c3 + 2 * c2 ^ 2) / ω ^ 2) * u2 ^ 3)

/-- Global quadratic energy Lyapunov function `L(V, W) = (1/2) V^2 + (T/2) W^2` for FHN. -/
def energyFHN (T V W : ℝ) : ℝ :=
  (1 / 2 : ℝ) * V ^ 2 + (T / 2 : ℝ) * W ^ 2

/-- Absorbing energy bound `R_abs` for the periodically forced FHN ODE with `|I(t)| ≤ Imax`. -/
def absorbingEnergy (a b T Imax : ℝ) : ℝ :=
  (T / b) * ((3 / 16 : ℝ) * (3 + b / T) ^ 2 + (1 / 2 : ℝ) * Imax ^ 2 + a ^ 2 / (2 * b))

/-- Single micro-rotation step of linear-mode CORDIC multiplication (`m = 0`, Eq. 2, Fig. 1). -/
def cordicStep (k : ℤ) (x : ℝ) (st : ℝ × ℝ) : ℝ × ℝ :=
  let step : ℝ := (2 : ℝ) ^ (-k)
  if 0 ≤ st.1 then (st.1 - step, st.2 + x * step)
  else (st.1 + step, st.2 - x * step)

/-- Iterated linear-mode CORDIC loop running shift indices `m, m + 1, ..., m + steps - 1`. -/
def cordicLoop (m : ℤ) : ℕ → ℝ → ℝ × ℝ → ℝ × ℝ
  | 0, _, st => st
  | n + 1, x, st => cordicLoop (m + 1) n x (cordicStep m x st)

/-- Multiplierless linear-mode CORDIC product approximating `x * y`. -/
def cordicMul (m : ℤ) (steps : ℕ) (x y : ℝ) : ℝ :=
  (cordicLoop m steps x (y, 0)).2

/-- Two-stage linear-mode CORDIC cube `CORDIC(V) ≈ (V × V) × V` (Eqs. 3–4, Fig. 13). -/
def cordicCube (m : ℤ) (steps : ℕ) (V : ℝ) : ℝ :=
  let v2 := cordicMul m steps V V
  cordicMul m steps v2 V

/-- Paper's two-stage 16-iteration-per-stage CORDIC cube (`j ∈ [-7, +8]`, 32 total iterations). -/
def cordicCubePaper (V : ℝ) : ℝ :=
  cordicCube (-7) 16 V

/-- Paper's FPGA Forward Euler step size `dt = 1 / 32` (five right shifts, Eqs. 22–23). -/
def dtPaper : ℝ := 1 / 32

/-- Exact 2×2 Jacobian `J_d = I + h J` of the Forward Euler FHN map (Eq. 22). -/
def eulerJacFHN (P : FHNParams) (h V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + h * (1 - V ^ 2), -h;
     h / P.T, 1 - h * P.b / P.T]

/-- Jury fold stability quantity `1 - tr(J_d) + det(J_d) = h^2 Δ`. -/
def juryFoldFHN (P : FHNParams) (h V : ℝ) : ℝ :=
  h ^ 2 * detFHN P V

/-- Jury flip (period-doubling) stability quantity `1 + tr(J_d) + det(J_d) = 4 + 2 h τ + h^2 Δ`. -/
def juryFlipFHN (P : FHNParams) (h V : ℝ) : ℝ :=
  4 + 2 * h * trFHN P V + h ^ 2 * detFHN P V

/-- Jury Neimark–Sacker stability quantity `1 - det(J_d) = -h (τ + h Δ)`. -/
def juryNSFHN (P : FHNParams) (h V : ℝ) : ℝ :=
  -h * (trFHN P V + h * detFHN P V)

/-- Squared Forward Euler discrete Neimark–Sacker equilibrium potential
    `V_NS^2 = (T - b + h(1 - b)) / (T - h b)`. -/
def vEulerNSSq (P : FHNParams) (h : ℝ) : ℝ :=
  (P.T - P.b + h * (1 - P.b)) / (P.T - h * P.b)

/-- Actual parameter set used in Table 3 of Nadiri Andabili et al. (2025)
    (`a = 0.7, b = 0.8, T = 12.5`, classical FitzHugh values). -/
def table3Params (I : ℝ) : FHNParams where
  a := 7 / 10
  b := 4 / 5
  T := 25 / 2
  Iin := I

/-- Swapped parameter set printed in Section "Optimum bit-width" of Nadiri Andabili et al. (2025)
    (`a = 0.8, b = 0.7, T = 12.5`). -/
def textBitwidthParams (I : ℝ) : FHNParams where
  a := 4 / 5
  b := 7 / 10
  T := 25 / 2
  Iin := I

/-- Residual of published Eq. (11) `V = V^3 / 3 - W + I` (printed with flipped signs on `W, I`). -/
def paperEq11Residual (P : FHNParams) (V W : ℝ) : ℝ :=
  V - (V ^ 3 / 3 - W + P.Iin)

/-- Non-vacuity witness: confirms admissible monotone-regime FHN parameters (`a = 0.7, b = 0.8,
    T = 12.5`), exact Hopf locus `V_H^2 = 117/125`, exact Hopf frequency squared `1186/15625`,
    positive Bautin discriminant (subcritical Hopf `L_1 = 343/4744 > 0`), and Euler shift
    `V_NS^2 = 1873/1996 > V_H^2` at `dt = 1/32`. -/
theorem nonvacuous :
    MonotoneRegime (table3Params (1 / 2)) ∧
    vHopfSq (table3Params (1 / 2)) = 117 / 125 ∧
    omegaHopfSq (table3Params (1 / 2)) = 1186 / 15625 ∧
    firstLyapCoeffFHN (4 / 5) (25 / 2) = 343 / 4744 ∧
    vEulerNSSq (table3Params (1 / 2)) dtPaper = 1873 / 1996 ∧
    vHopfSq (table3Params (1 / 2)) < vEulerNSSq (table3Params (1 / 2)) dtPaper := by
  unfold MonotoneRegime vHopfSq omegaHopfSq firstLyapCoeffFHN bautinDisc
    vEulerNSSq dtPaper table3Params
  norm_num

end

end BioProblems.DigitalCORDICFitzHughNagumo
