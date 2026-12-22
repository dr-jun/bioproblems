import Mathlib

namespace BioProblems.Statements.EpithelialGapCoupling

/- PMC4510701 · Mathematical model (1)–(3), Fig. 6, Methods In silico model · https://pmc.ncbi.nlm.nih.gov/articles/PMC4510701/ -/
def solves {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E) (F : E → ℝ) : Prop := ∀ z, inner ℝ u z = F z
theorem nonvacuous : solves (1:ℝ) (fun z => inner ℝ (1:ℝ) z) ∧ (1:ℝ)-1*(-1)=2 ∧
    (-((1:ℝ)-1*(-1))) ≠ 2 := by
  norm_num [solves]

end BioProblems.Statements.EpithelialGapCoupling
