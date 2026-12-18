import Mathlib

/- 2407.08345 · Problem (P), Theorems 1, 3 and 4.
   Machine-checked component of TrackBEight §4. Scope and analytic arguments there. -/
namespace BioProblems.Statements.TumourControlBox
noncomputable section

def boxed (lo hi s : ℝ) := lo ≤ s ∧ s ≤ hi
def cost (energy load rate : ℝ) := (load + rate * energy)/2

theorem nonvacuous : boxed 1 1 1 ∧ (1:ℝ) < (1-(1/2)^2)/(1-1/2) := by
  norm_num [boxed]

end
end BioProblems.Statements.TumourControlBox
