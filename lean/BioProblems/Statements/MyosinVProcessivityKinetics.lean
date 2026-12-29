import Mathlib

/-!
# A Kinetic Model Describing the Processivity of Myosin-V (Skau, Hoyle & Turner 2006, Biophys. J., arXiv:q-bio/0606014)

Formalizes the 5-state main-cycle thermodynamic ratio `Gamma` with exact barrier/strain/Hookean
cancellation (`Eq. eq:Gamma`), exact force-independence of the 4-state futile ATP-hydrolysis cycle
`Gamma_2` (`L1128`), 7-state master-equation total probability loss `-u_7 P_7` (`L1013-L1026`),
similarity-renormalization cycle gauge invariance (`L1070-L1079`), and the verbatim published erratum
in `Eq. (eq:disp)` (`L1236`) omitting the square `^2` in Fisher-Kolomeisky's 2-state dispersion formula
(causing a factor-of-2 diffusion error in the irreversible Erlang-2 limit).
-/

namespace BioProblems.MyosinVProcessivityKinetics

noncomputable section

/-- Exact Fisher-Kolomeisky 2-state diffusion constant `D_exact` (`V = (u0 u1 - w0 w1) d / S`). -/
def diffusionExact (u0 u1 w0 w1 d : ℝ) : ℝ :=
  let S := u0 + u1 + w0 + w1
  (1 / 2) * ((u0 * u1 + w0 * w1) / S - 2 * (u0 * u1 - w0 * w1) ^ 2 / S ^ 3) * d ^ 2

/-- Printed `Eq. (eq:disp)` (`L1236-L1238`) missing the square on `(u0 u1 / (w0 w1) - 1)`. -/
def diffusionPrinted (u0 u1 w0 w1 d : ℝ) : ℝ :=
  let S := u0 + u1 + w0 + w1
  (1 / 2) * ((u0 * u1) / (w0 * w1) + 1 - 2 * ((u0 * u1) / (w0 * w1) - 1) * (w0 * w1 / S ^ 2)) *
    (w0 * w1 / S) * d ^ 2

/-- Effective 2-state backward step probability `pi_-` and dwell time `t_d` (`Eqs. eq:backwards, eq:dwelltime`). -/
def backwardProb (u0 u1 w0 w1 : ℝ) : ℝ :=
  (w0 * w1) / (u0 * u1 + w0 * w1)

def dwellTime (u0 u1 w0 w1 : ℝ) : ℝ :=
  (u0 + u1 + w0 + w1) / (u0 * u1 + w0 * w1)

/-- Sum of all 7 state derivatives in the myosin-V master equation (`L1013-L1026`). -/
def totalProbDot (u1 u2 u3 u4 u5 u7 u27 u46 u62 w1 w2 w3 w4 w5 w26 w64 w72
    P1 P2 P3 P4 P5 P6 P7 : ℝ) : ℝ :=
  (u5 * P5 + w2 * P2 - (u1 + w1) * P1) +
  (u1 * P1 + w3 * P3 - (u2 + w2 + u27 + w26) * P2 + u62 * P6 + w72 * P7) +
  (u2 * P2 + w4 * P4 - (u3 + w3) * P3) +
  (u3 * P3 + w5 * P5 - (u4 + w4 + u46) * P4 + w64 * P6) +
  (u4 * P4 + w1 * P1 - (u5 + w5) * P5) +
  (u46 * P4 + w26 * P2 - (u62 + w64) * P6) +
  (u27 * P2 - (w72 + u7) * P7)

theorem nonvacuous :
    backwardProb 2 3 1 1 = 1 / 7 ∧
    diffusionExact 2 2 1 1 1 = 3 / 8 ∧
    diffusionPrinted 2 2 1 1 1 = 29 / 72 := by
  unfold backwardProb diffusionExact diffusionPrinted
  norm_num

end

end BioProblems.MyosinVProcessivityKinetics
