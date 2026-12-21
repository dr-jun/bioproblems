import Mathlib

namespace BioProblems.Statements.WhealReservoirFront

/- PMC6961880 · Eq. 1, Methods mast-cell release, quantitative analysis Eqs. 2–5 and S2 Fig · https://pmc.ncbi.nlm.nih.gov/articles/PMC6961880/ -/
noncomputable def radiusSq (D A t : ℝ) := 4*D*t*Real.log (A/t)
theorem nonvacuous : ∃ D A t : ℝ, 0 < D ∧ 0 < t ∧ t < A ∧ 0 < radiusSq D A t := by
  refine ⟨1,2,1,by norm_num,by norm_num,by norm_num,?_⟩
  unfold radiusSq
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

end BioProblems.Statements.WhealReservoirFront
