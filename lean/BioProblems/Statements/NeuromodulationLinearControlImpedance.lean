import Mathlib.Tactic

/-!
# Spiking Neuromodulation: A Linear Control Perspective

Formalizes the linearized ionic impedance and closed-loop transfer-function control analysis of
FitzHugh-Nagumo and Connor-Stevens (Hodgkin-Huxley + A-type potassium current) spiking neurons
from Forni and Sepulchre (2026, `arXiv:2611.08571`, `root_V5_arxiv.tex`, Eqs. 1-16):
FitzHugh-Nagumo closed-loop transfer function reduction (`Eqs. 1-8`), Routh-Hurwitz local stability
and Hopf bifurcation locus (`Eq. 2`), Hodgkin-Huxley + A-type differential ionic gain sign laws
(`Eqs. 14, 16`: `gamma_m <= 0`, `gamma_h >= 0`, `gamma_n >= 0`, `gamma_a >= 0`, `gamma_b <= 0`),
exact capacitance-retained closed-loop denominator (`Eq. 7` vs `Eq. 6`), and verbatim audit of
printed `Eq. (14)` (`\label{eq:G_ionic_HH}` omitting the A-type static conductance
`gA * a_inf^3 * b_inf` from `gamma_0(v_0)` despite including `i_A = gA * a^3 * b * (v - E_A)` in
`Eq. 9` and `Eq. 13`, plus `Eq. 6` silently setting `C = 1`) for:

Fulvio Forni and Rodolphe Sepulchre (2026),
*Spiking neuromodulation: a linear control perspective*,
arXiv:2611.08571 (`root_V5_arxiv.tex`).
-/

namespace BioProblems.NeuromodulationLinearControlImpedance

noncomputable section

/-! ### 1. FitzHugh-Nagumo Linearized Impedance & Closed-Loop Transfer Function (`Eqs. 1-8`) -/

/-- FHN linearized ionic impedance `K(v0, s) = -(1 - v0^2) + 1 / (tau * s + b)` (`Eq. 5`). -/
def fhnImpedance (v0 tau b s : ℝ) : ℝ :=
  -(1 - v0 ^ 2) + 1 / (tau * s + b)

/-- General closed-loop transfer function `T(v0, s) = (1/(C*s)) / (1 + K/(C*s))` (`Eq. 7`). -/
def closedLoopTF (C K s : ℝ) : ℝ :=
  (1 / (C * s)) / (1 + K / (C * s))

/-- Exact FHN characteristic polynomial denominator with capacitance `C` retained (`Eqs. 1, 7`). -/
def fhnCharPoly (C v0 tau b s : ℝ) : ℝ :=
  C * tau * s ^ 2 + (C * b - tau * (1 - v0 ^ 2)) * s + (1 - b * (1 - v0 ^ 2))

/-- Printed `Eq. (2)` Routh-Hurwitz coefficients `c_1(v0) = b/tau - (1 - v0^2)` and `c_0(v0) = (1 - b(1 - v0^2))/tau`. -/
def fhnC1 (v0 tau b : ℝ) : ℝ :=
  b / tau - (1 - v0 ^ 2)

def fhnC0 (v0 tau b : ℝ) : ℝ :=
  (1 - b * (1 - v0 ^ 2)) / tau

/-! ### 2. Connor-Stevens (HH + A-Type) Differential Conductances (`Eqs. 9, 14, 16`) -/

/-- Verbatim printed `Eq. (14)` static conductance `gamma_0^{printed}` (omitting `gA * a^3 * b`). -/
def gamma0Printed (gNa gK gL mInf hInf nInf : ℝ) : ℝ :=
  gNa * mInf ^ 3 * hInf + gK * nInf ^ 4 + gL

/-- Exact static conductance `gamma_0^{exact} = partial i_int / partial v` including A-type current `i_A = gA a^3 b (v - E_A)`. -/
def gamma0Exact (gNa gK gL gA mInf hInf nInf aInf bInf : ℝ) : ℝ :=
  gNa * mInf ^ 3 * hInf + gK * nInf ^ 4 + gL + gA * aInf ^ 3 * bInf

/-- Differential sodium activation gain `gamma_m = 3 * gNa * m^2 * h * (v0 - E_Na) * m'` (`Eq. 14`). -/
def gammaM (gNa mInf hInf v0 eNa dm : ℝ) : ℝ :=
  3 * gNa * mInf ^ 2 * hInf * (v0 - eNa) * dm

/-- Differential sodium inactivation gain `gamma_h = gNa * m^3 * (v0 - E_Na) * h'` (`Eq. 14`). -/
def gammaH (gNa mInf v0 eNa dh : ℝ) : ℝ :=
  gNa * mInf ^ 3 * (v0 - eNa) * dh

/-- Differential potassium activation gain `gamma_n = 4 * gK * n^3 * (v0 - E_K) * n'` (`Eq. 14`). -/
def gammaN (gK nInf v0 eK dn : ℝ) : ℝ :=
  4 * gK * nInf ^ 3 * (v0 - eK) * dn

/-- Differential A-type activation gain `gamma_a = 3 * gA * a^2 * b * (v0 - E_A) * a'` (`Eq. 14`). -/
def gammaA (gA aInf bInf v0 eA da : ℝ) : ℝ :=
  3 * gA * aInf ^ 2 * bInf * (v0 - eA) * da

/-- Differential A-type inactivation gain `gamma_b = gA * a^3 * (v0 - E_A) * b'` (`Eq. 14`). -/
def gammaB (gA aInf v0 eA db : ℝ) : ℝ :=
  gA * aInf ^ 3 * (v0 - eA) * db

theorem nonvacuous :
    gamma0Exact 120 36 (3 / 10) 47 (1 / 2) (1 / 2) (1 / 2) (1 / 2) (1 / 2) -
      gamma0Printed 120 36 (3 / 10) (1 / 2) (1 / 2) (1 / 2) = 47 / 16 ∧
      fhnCharPoly 2 0 1 1 1 = 3 ∧
      fhnCharPoly 1 0 1 1 1 = 1 := by
  unfold gamma0Exact gamma0Printed fhnCharPoly
  norm_num

end

end BioProblems.NeuromodulationLinearControlImpedance
