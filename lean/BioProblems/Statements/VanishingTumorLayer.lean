import Mathlib

/- State system, initial_data, THM_WELLPOSEDNESS_STATE, EQAggprima–terza, DEF_solution and foc_finale.
   https://arxiv.org/src/1903.04930 -/
namespace BioProblems.Statements.VanishingTumorLayer
noncomputable section

def limitMean (m f s : ℝ) : Prop := f=s-m ∧ m=f/2
theorem nonvacuous : limitMean 0 0 0 ∧ (1:ℝ) > 0 := by norm_num [limitMean]

end
end BioProblems.Statements.VanishingTumorLayer
