import Mathlib

namespace BioProblems.Statements.CombinationInteractionEnvelope

noncomputable section

/- PMC5553595, Quick Guide, FD4. q is the product of the exposures. -/
def alpha (s q : ℝ) := 1 + s*q/(1+q)

def Envelope : Prop :=
  ∀ s q : ℝ, -1 < s → 0 < q →
    0 < alpha s q ∧
    (s < 0 → 1+s < alpha s q ∧ alpha s q < 1) ∧
    (s = 0 → alpha s q = 1) ∧
    (0 < s → 1 < alpha s q ∧ alpha s q < 1+s)

theorem nonvacuous : alpha (1/2) (2*2) = 7/5 ∧ alpha 0 4 = 1 := by
  norm_num [alpha]

end

end BioProblems.Statements.CombinationInteractionEnvelope
