import Mathlib

namespace BioProblems.Statements.ReceptorBiasOrder

/- PMC10796979 · Results Figs. 1–3, 5 and relative activity metric · https://pmc.ncbi.nlm.nih.gov/articles/PMC10796979/ -/
noncomputable def bias (g b u v : ℝ) := Real.log g - Real.log b - (Real.log u - Real.log v)
theorem nonvacuous : ∃ g b u v : ℝ, 0 < g ∧ 0 < b ∧ 0 < u ∧ 0 < v ∧ bias g b u v = 0 :=
  ⟨1,2,1,2,by norm_num [bias]⟩

end BioProblems.Statements.ReceptorBiasOrder
