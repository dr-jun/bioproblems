import Mathlib

namespace BioProblems.Statements.StemMatrixContact

/- PMC5834609 · Atomic force microscopy characterization, Eqs. (1)–(2) and tissue integration results · https://pmc.ncbi.nlm.nih.gov/articles/PMC5834609/ -/
noncomputable def depth (x l : ℝ) := x*l
noncomputable def bracket (x l : ℝ) := (1+x^2)*l-x
noncomputable def force (r e v x l : ℝ) := e/(1-v^2)*r^2*bracket x l
noncomputable def logterm (x : ℝ) := Real.log ((1+x)/(1-x))/2

theorem nonvacuous : 0 < (1:ℝ)/2 ∧ (1:ℝ)/2 < 1 ∧ 0 < logterm (1/2) := by
  exact ⟨by norm_num,by norm_num,div_pos (Real.log_pos (by norm_num)) (by norm_num)⟩

end BioProblems.Statements.StemMatrixContact
