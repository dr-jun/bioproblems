import Mathlib

/- cost, Uad, ss1–ss5, H1–H6, Theorems 4.1–4.3, Remark 5.
   https://arxiv.org/src/1601.04567 -/
namespace BioProblems.Statements.NutrientBox
noncomputable section

def clip (l h x : ℝ) := max l (min x h)
def VI (l h u b r : ℝ) := ∀ v ∈ Set.Icc l h, 0 ≤ (r+b*u)*(v-u)
theorem nonvacuous : clip (-1) 2 3 = 2 ∧ VI 0 1 0 0 1 := by
  refine ⟨by norm_num [clip],?_⟩
  intro v hv
  simpa using hv.1

end
end BioProblems.Statements.NutrientBox
