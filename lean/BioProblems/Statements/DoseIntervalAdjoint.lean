import Mathlib

/- Assumption Optimal Control Problem, Remark 3.1, Eqs. (1)–(12) including graphics 8 and 11.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8550736.1/PMC8550736.1.xml -/
namespace BioProblems.Statements.DoseIntervalAdjoint
noncomputable section

def Gate (lo hi x d : ℝ) : Prop := ∀ v, lo ≤ v → v ≤ hi → 0 ≤ d*(v-x)
theorem nonvacuous : Gate 0 1 0 3 ∧ Gate 0 0 0 (-2) := by
  unfold Gate
  constructor <;> intros <;> linarith

end
end BioProblems.Statements.DoseIntervalAdjoint
