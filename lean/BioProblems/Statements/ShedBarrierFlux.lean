import Mathlib

namespace BioProblems.Statements.ShedBarrierFlux

/- PMC4208831 · Modifications and improvements (1)–(3), (5), Figs. 3–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4208831/ -/
noncomputable def perm (L H z : ℝ) := H*(1-z/(1+z))+L*(z/(1+z))
noncomputable def flux (P Q B E : ℝ) := P*B-Q*E
noncomputable def intox (M K t : ℝ) := M*t/(t+K)

theorem nonvacuous : ∃ L H z : ℝ, 0 < L ∧ L < H ∧ 0 < z ∧ perm L H z = 2 := by
  exact ⟨1,3,1, by norm_num [perm]⟩

end BioProblems.Statements.ShedBarrierFlux
