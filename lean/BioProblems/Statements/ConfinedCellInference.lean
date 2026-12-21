import Mathlib

namespace BioProblems.Statements.ConfinedCellInference

/- PMC7896326 · Eq. 1, Figs. 3–5, Contact acceleration maps and Underdamped Langevin Inference · https://pmc.ncbi.nlm.nih.gov/articles/PMC7896326/ -/
noncomputable def drift (x v f g : ℝ) := x*f+v*g
theorem nonvacuous : drift 1 0 2 3=2 ∧ drift 1 1 2 3=5 := by norm_num [drift]

end BioProblems.Statements.ConfinedCellInference
