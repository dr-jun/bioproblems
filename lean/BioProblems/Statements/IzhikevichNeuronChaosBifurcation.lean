import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Chaotic Dynamics Analysis and Digital Hardware Design of the Izhikevich Neuron Model

Formalizes the continuous-time Izhikevich spiking neuron ODE, spike-reset hybrid rule,
linear-mode CORDIC multiplierless approximation, Forward Euler FPGA discretization,
equilibrium / saddle-node / Andronov–Hopf / subcriticality (first Lyapunov coefficient)
analysis, and published-errata audit for Andabili, Nazari & Moosazadeh (2025),
*Scientific Reports* (`DOI:10.1038/s41598-025-01876-5`, `PMC12078685`, `PMID:40369025`),
Eqs. (1)–(32) and Tables 1–3.
-/

namespace BioProblems.IzhikevichNeuronChaosBifurcation

noncomputable section

/-- Parameters of the 2D Izhikevich neuron model (Andabili et al. 2025, Eqs. 1–2).
    `a` is the recovery time-scale, `b` the subthreshold sensitivity, `c` the post-spike
    voltage reset, `d` the post-spike recovery increment, and `Iapp` the applied current. -/
structure IzhParams where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  Iapp : ℝ

/-- Standard biological positivity constraints on the continuous recovery parameters. -/
def Admissible (P : IzhParams) : Prop :=
  0 < P.a ∧ 0 < P.b

/-- Membrane potential vector field `dv/dt = 0.04 v^2 + 5 v + 140 - u + I_app` (Eq. 1). -/
def rhsV (P : IzhParams) (v u : ℝ) : ℝ :=
  (1 / 25 : ℝ) * v ^ 2 + 5 * v + 140 - u + P.Iapp

/-- Membrane recovery vector field `du/dt = a (b v - u)` (Eq. 1). -/
def rhsU (P : IzhParams) (v u : ℝ) : ℝ :=
  P.a * (P.b * v - u)

/-- Spike peak threshold `+30 mV` (Eq. 2). -/
def spikeThreshold : ℝ := 30

/-- Hybrid post-spike reset map (Eq. 2): if `v ≥ 30` then `(c, u + d)` else `(v, u)`. -/
def resetMap (P : IzhParams) (v u : ℝ) : ℝ × ℝ :=
  if spikeThreshold ≤ v then (P.c, u + P.d) else (v, u)

/-- Equilibrium predicate for the continuous Izhikevich ODE (Eqs. 10–13). -/
def IsEquilibrium (P : IzhParams) (v u : ℝ) : Prop :=
  rhsV P v u = 0 ∧ rhsU P v u = 0

/-- Reduced quadratic equilibrium polynomial `0.04 v^2 + (5 - b) v + (140 + I_app)` (Eq. 14). -/
def eqPoly (P : IzhParams) (v : ℝ) : ℝ :=
  (1 / 25 : ℝ) * v ^ 2 + (5 - P.b) * v + (140 + P.Iapp)

/-- Discriminant `Δ_eq = (5 - b)^2 - 0.16 (140 + I_app)` of the equilibrium quadratic (Eq. 15). -/
def eqDisc (P : IzhParams) : ℝ :=
  (5 - P.b) ^ 2 - (4 / 25 : ℝ) * (140 + P.Iapp)

/-- Exact saddle-node (fold) bifurcation current `I_SN(b) = (25/4)(5 - b)^2 - 140`. -/
def iSN (b : ℝ) : ℝ :=
  (25 / 4 : ℝ) * (5 - b) ^ 2 - 140

/-- Exact degenerate saddle-node equilibrium potential `v_SN(b) = -(25/2)(5 - b)`. -/
def vSN (b : ℝ) : ℝ :=
  -(25 / 2 : ℝ) * (5 - b)

/-- Upper (saddle) equilibrium branch `v_+*(P)` for `I_app ≤ I_SN(b)` (Eq. 20). -/
def vPlus (P : IzhParams) : ℝ :=
  (-(5 - P.b) + Real.sqrt (eqDisc P)) / (2 / 25 : ℝ)

/-- Lower (resting / Hopf-active) equilibrium branch `v_-*(P)` for `I_app ≤ I_SN(b)`
    (corrected Eq. 21). -/
def vMinus (P : IzhParams) : ℝ :=
  (-(5 - P.b) - Real.sqrt (eqDisc P)) / (2 / 25 : ℝ)

/-- Exact 2×2 Jacobian matrix of the original Izhikevich ODE (Eq. 17). -/
def jacIzh (P : IzhParams) (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 / 25 : ℝ) * v + 5, -1;
     P.a * P.b, -P.a]

/-- Exact Jacobian trace `τ(v) = 0.08 v + 5 - a`. -/
def trIzh (P : IzhParams) (v : ℝ) : ℝ :=
  (2 / 25 : ℝ) * v + 5 - P.a

/-- Exact Jacobian determinant `Δ(v) = -a (0.08 v + 5 - b)`. -/
def detIzh (P : IzhParams) (v : ℝ) : ℝ :=
  -P.a * ((2 / 25 : ℝ) * v + 5 - P.b)

/-- Characteristic polynomial `λ^2 - τ λ + Δ` of `jacIzh P v`. -/
def charPolyIzh (P : IzhParams) (v lam : ℝ) : ℝ :=
  lam ^ 2 - trIzh P v * lam + detIzh P v

/-- Exact Andronov–Hopf equilibrium voltage `v_H(a) = -(25/2)(5 - a)` where `τ(v_H) = 0`. -/
def vHopf (a : ℝ) : ℝ :=
  -(25 / 2 : ℝ) * (5 - a)

/-- Exact Andronov–Hopf bifurcation current `I_H(a, b) = I_SN(b) - (25/4)(b - a)^2`
    (valid for `0 < a < b`). -/
def iHopf (a b : ℝ) : ℝ :=
  iSN b - (25 / 4 : ℝ) * (b - a) ^ 2

/-- Exact squared Hopf angular frequency `ω_H^2 = det(J(v_H)) = a (b - a)`. -/
def omegaHopfSq (a b : ℝ) : ℝ :=
  a * (b - a)

/-- Exact first Lyapunov coefficient `L_1(a, b) = 1 / (2500 (b - a))` in the quartic
    Poincaré–Lyapunov form `dV/dt = L_1 (u_1^2 + u_2^2)^2 + O(r^5)` at the Hopf point. -/
def firstLyapCoeff (a b : ℝ) : ℝ :=
  1 / (2500 * (b - a))

/-- Shifted Izhikevich vector field at the Hopf point `(v_H, b v_H)` in Jordan coordinates
    `(u_1, u_2)` with `x = u_1`, `y = a u_1 + ω u_2`, `ω = √(a (b - a))`. -/
def hopfJordanF1 (ω u1 u2 : ℝ) : ℝ :=
  -ω * u2 + (1 / 25 : ℝ) * u1 ^ 2

/-- Second component of the Jordan-coordinate Hopf vector field. -/
def hopfJordanF2 (a ω u1 _u2 : ℝ) : ℝ :=
  ω * u1 - (a / ω) * ((1 / 25 : ℝ) * u1 ^ 2)

/-- Explicit quartic Poincaré–Lyapunov polynomial `V(u_1, u_2) = (u_1^2 + u_2^2)/2 + P_3 + P_4`
    for the shifted Izhikevich Hopf normal form (`c_2 = 1/25, c_3 = 0`). -/
def poincareLyapIzh (a ω u1 u2 : ℝ) : ℝ :=
  let c2 : ℝ := 1 / 25
  (u1 ^ 2 + u2 ^ 2) / 2
    + (-(a * c2 / (3 * ω ^ 2)) * u1 ^ 3 - (c2 / ω) * u1 ^ 2 * u2 - (2 * c2 / (3 * ω)) * u2 ^ 3)
    + ((a * c2 ^ 2 / (4 * ω ^ 3)) * u1 ^ 3 * u2
       + (c2 ^ 2 / ω ^ 2) * u1 ^ 2 * u2 ^ 2
       - (a * c2 ^ 2 / (4 * ω ^ 3)) * u1 * u2 ^ 3
       + (c2 ^ 2 / (2 * ω ^ 2)) * u2 ^ 4)

/-- Partial derivative `∂V/∂u_1` of `poincareLyapIzh`. -/
def poincareLyapIzhDu1 (a ω u1 u2 : ℝ) : ℝ :=
  let c2 : ℝ := 1 / 25
  u1
    + (-(a * c2 / ω ^ 2) * u1 ^ 2 - (2 * c2 / ω) * u1 * u2)
    + ((3 * a * c2 ^ 2 / (4 * ω ^ 3)) * u1 ^ 2 * u2
       + (2 * c2 ^ 2 / ω ^ 2) * u1 * u2 ^ 2
       - (a * c2 ^ 2 / (4 * ω ^ 3)) * u2 ^ 3)

/-- Partial derivative `∂V/∂u_2` of `poincareLyapIzh`. -/
def poincareLyapIzhDu2 (a ω u1 u2 : ℝ) : ℝ :=
  let c2 : ℝ := 1 / 25
  u2
    + (-(c2 / ω) * u1 ^ 2 - (2 * c2 / ω) * u2 ^ 2)
    + ((a * c2 ^ 2 / (4 * ω ^ 3)) * u1 ^ 3
       + (2 * c2 ^ 2 / ω ^ 2) * u1 ^ 2 * u2
       - (3 * a * c2 ^ 2 / (4 * ω ^ 3)) * u1 * u2 ^ 2
       + (2 * c2 ^ 2 / ω ^ 2) * u2 ^ 3)

/-- Single micro-rotation step of linear-mode CORDIC multiplication (`m = 0`, Eqs. 3–4, Fig. 1):
    given `(w, z)` and shift index `k : ℤ`, adds/subtracts `2^(-k)` to drive `w → 0`
    while accumulating `x * 2^(-k)` into `z`. -/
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

/-- Paper's CORDIC approximation of `0.04 v^2` using 13 iterations `j ∈ [-6, +6]` (Eqs. 4–5). -/
def cordicIzhQuad (v : ℝ) : ℝ :=
  (1 / 25 : ℝ) * cordicMul (-6) 13 v v

/-- Perturbed CORDIC Izhikevich voltage ODE `dv/dt = rhsV P v u + delta v` (Eq. 5). -/
def rhsVCordic (P : IzhParams) (delta : ℝ → ℝ) (v u : ℝ) : ℝ :=
  rhsV P v u + delta v

/-- Forward Euler discretization step of the original Izhikevich ODE (Eq. 28). -/
def eulerStep (P : IzhParams) (h v u : ℝ) : ℝ × ℝ :=
  (v + h * rhsV P v u, u + h * rhsU P v u)

/-- Paper's FPGA Euler time step `dt = 2^(-5) = 1/32` (five right shifts, Section "Discretization"). -/
def dtPaper : ℝ := 1 / 32

/-- Exact 2×2 Jacobian `J_d = I + h J` of the Forward Euler map at `(v, u)`. -/
def eulerJac (P : IzhParams) (h v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + h * ((2 / 25 : ℝ) * v + 5), -h;
     h * P.a * P.b, 1 - h * P.a]

/-- Jury fold stability quantity `1 - tr(J_d) + det(J_d) = h^2 Δ`. -/
def juryFold (P : IzhParams) (h v : ℝ) : ℝ :=
  h ^ 2 * detIzh P v

/-- Jury flip (period-doubling) stability quantity `1 + tr(J_d) + det(J_d) = 4 + 2 h τ + h^2 Δ`. -/
def juryFlip (P : IzhParams) (h v : ℝ) : ℝ :=
  4 + 2 * h * trIzh P v + h ^ 2 * detIzh P v

/-- Jury Neimark–Sacker stability quantity `1 - det(J_d) = -h (τ + h Δ)`. -/
def juryNS (P : IzhParams) (h v : ℝ) : ℝ :=
  -h * (trIzh P v + h * detIzh P v)

/-- Exact Forward Euler discrete Neimark–Sacker bifurcation current on the lower branch
    for `0 < a < b` and `h a < 1`. -/
def iEulerNS (a b h : ℝ) : ℝ :=
  iSN b - (25 / 4 : ℝ) * ((b - a) / (1 - h * a)) ^ 2

/-- Published Eq. (21) as printed in Andabili et al. (2025) (with two sign errors). -/
def paperEq21Printed (I : ℝ) : ℝ :=
  (-(24 / 5 : ℝ) + Real.sqrt ((16 / 25 : ℝ) + (4 / 25 : ℝ) * I)) / (2 / 25 : ℝ)

/-- Published Eq. (22) trace formula `τ = 0.08 v + 4.8` as printed (missing digit `9` in `4.98`). -/
def paperEq22Printed (v : ℝ) : ℝ :=
  (2 / 25 : ℝ) * v + 24 / 5

/-- Tonic Spiking parameter set (Table 1 & Table 2: `a = 0.02, b = 0.2, c = -65, d = 6`). -/
def tonicSpikingParams (I : ℝ) : IzhParams where
  a := 1 / 50
  b := 1 / 5
  c := -65
  d := 6
  Iapp := I

/-- Tonic Bursting parameter set (Table 1: `a = 0.02, b = 0.25, c = -50, d = 2`). -/
def tonicBurstingParams (I : ℝ) : IzhParams where
  a := 1 / 50
  b := 1 / 4
  c := -50
  d := 2
  Iapp := I

/-- Non-vacuity witness: confirms admissible biological Tonic Spiking parameters (`a = 0.02,
    b = 0.2, I_app = 3`), exact Table 2 equilibria `(-65, -13)` and `(-55, -11)`, exact
    saddle-node current `I_SN = 4`, exact Hopf current `I_H = 3.7975` with `ω_H^2 = 0.0036`,
    and positive subcritical Lyapunov coefficient `L_1 = 1/450`. -/
theorem nonvacuous :
    Admissible (tonicSpikingParams 3) ∧
    IsEquilibrium (tonicSpikingParams 3) (-65) (-13) ∧
    IsEquilibrium (tonicSpikingParams 3) (-55) (-11) ∧
    iSN (1 / 5) = 4 ∧
    iHopf (1 / 50) (1 / 5) = 1519 / 400 ∧
    omegaHopfSq (1 / 50) (1 / 5) = 9 / 2500 ∧
    firstLyapCoeff (1 / 50) (1 / 5) = 1 / 450 := by
  unfold Admissible IsEquilibrium rhsV rhsU iHopf iSN omegaHopfSq firstLyapCoeff tonicSpikingParams
  norm_num

end

end BioProblems.IzhikevichNeuronChaosBifurcation
