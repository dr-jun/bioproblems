import Mathlib

namespace BioProblems.Statements.MarrowCrowdingBalance

/- PMC11919261 · Model development, hematopoiesis feedback and MDS crowding equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC11919261/ -/
noncomputable def ratio (m o t : ℝ) := (m+o)/t
theorem nonvacuous : ratio 1 4 5 = 1 := by norm_num [ratio]

end BioProblems.Statements.MarrowCrowdingBalance
