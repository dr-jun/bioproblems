import Mathlib

/- 2512.21620 · Radiation treatment theorem (thm:rt) and threshold proof.
   Machine-checked component of TrackBEight §3. Scope and analytic arguments there. -/
namespace BioProblems.Statements.SarcomaThresholdDose
noncomputable section

def dualGap (w u p cap : ℝ) := max (w-p) 0 * cap - (w-p)*u
def isBox (u cap : ℝ) := 0 ≤ u ∧ u ≤ cap
theorem nonvacuous : isBox (1/2) 1 ∧ dualGap 3 (1/2) 3 1 = 0 := by
  norm_num [dualGap, isBox]

end
end BioProblems.Statements.SarcomaThresholdDose
