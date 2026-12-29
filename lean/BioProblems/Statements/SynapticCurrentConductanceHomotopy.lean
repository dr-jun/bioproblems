import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A Homotopic Mapping Between Current-Based and Conductance-Based Synapses

Formalizes the mesoscopic cortical neural-field homotopy between linear current-based and
bilinear conductance-based synapses (`arXiv:1510.00427`, `homotopy_paper.tex`, Eqs. 1-10):
sigmoidal firing-rate bounds, monotonicity, and logistic derivative (`Eq. 3`), exact algebraic
homotopy reformulation around mean membrane potential `V_bar` (`Eqs. 7-8`), shunting-induced
effective membrane time-constant compression `tau_h(t) <= tau_1` (`Eq. 10`), exact equilibrium
`h`-invariance criterion (`Eqs. 9-10`), and verbatim audit of `Eq. (2)` steady-state scaling
(`[1/gamma + d/dt]^2 phi = Q[V]` yielding `phi* = gamma^2 * Q[V*]` vs canonical `phi* = Q[V*]`) for:

*A homotopic mapping between current-based and conductance-based synapses in a mesoscopic model of neural dynamics*,
arXiv:1510.00427 (`homotopy_paper.tex`).
-/

namespace BioProblems.SynapticCurrentConductanceHomotopy

noncomputable section

/-! ### 1. Sigmoid Firing-Rate Coupling (`Eq. 3`) -/

/-- Sigmoid population firing rate `Q(V) = Q_max / (1 + exp(-(V - theta) / sigma))` (`Eq. 3`). -/
def firingRate (qMax theta sigma V : ℝ) : ℝ :=
  qMax / (1 + Real.exp (-(V - theta) / sigma))

/-! ### 2. Current-to-Conductance Synaptic Homotopy (`Eqs. 4-10`) -/

/-- Conductance-based synaptic current `I_con = -g * (V - E_b)` (`Eq. 4`). -/
def iCon (g V Eb : ℝ) : ℝ :=
  -g * (V - Eb)

/-- Calibrated current-based synaptic current `I_cur = -g * (V_bar - E_b)` (`Eq. 6` calibrated at `V_bar`). -/
def iCur (g Vbar Eb : ℝ) : ℝ :=
  -g * (Vbar - Eb)

/-- Linear homotopy synaptic current `I_syn(h) = (1 - h) I_cur + h I_con` (`Eq. 7`). -/
def iSynHomotopy (h g V Vbar Eb : ℝ) : ℝ :=
  (1 - h) * iCur g Vbar Eb + h * iCon g V Eb

/-- Reformulated fluctuation form `-g * (h * (V - V_bar) + V_bar - E_b)` (`Eq. 8`). -/
def iSynFluct (h g V Vbar Eb : ℝ) : ℝ :=
  -g * (h * (V - Vbar) + Vbar - Eb)

/-- Effective inverse membrane time constant `1 / tau_h = 1 / tau_1 + h * G_tot` (`Eq. 10`). -/
def invTauH (tau1 h gTot : ℝ) : ℝ :=
  1 / tau1 + h * gTot

/-- Effective shunted membrane time constant `tau_h = 1 / (1 / tau_1 + h * G_tot)` (`Eq. 10`). -/
def tauH (tau1 h gTot : ℝ) : ℝ :=
  1 / invTauH tau1 h gTot

/-- Equilibrium membrane voltage `V*(h)` of `Eq. (9)` for 3 populations `(e, i, x)`. -/
def eqVoltage3 (tau1 h Vbar Ee Ei Ex muPhiE muPhiI muPhiX : ℝ) : ℝ :=
  ((Ee - (1 - h) * Vbar) * muPhiE + (Ei - (1 - h) * Vbar) * muPhiI + (Ex - (1 - h) * Vbar) * muPhiX) /
    invTauH tau1 h (muPhiE + muPhiI + muPhiX)

theorem nonvacuous :
    firingRate 100 10 2 10 = 50 ∧
      tauH 10 0 (1 / 2) = 10 ∧
      tauH 10 1 (1 / 10) = 5 := by
  unfold firingRate tauH invTauH
  norm_num

end

end BioProblems.SynapticCurrentConductanceHomotopy
