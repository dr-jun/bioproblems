import Mathlib

namespace BioProblems.Statements.LiverInhibitorGates

/- PMC5080650 · Methods and results, Figs. 4–5, Supplementary PSP4-5-544-s006 panels a,b gates 1–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5080650/ -/
noncomputable def gain (g k x : ℝ) := g*(1+k)*x/(x+k)
noncomputable def gate (x y z : ℝ) := max (min x y) z

theorem nonvacuous : ∃ g k x : ℝ, 0 < g ∧ 0 < k ∧ 0 < x ∧ x < 1 ∧
    gain g k x = 1/2 := by
  exact ⟨1,1,1/3,by norm_num [gain]⟩

end BioProblems.Statements.LiverInhibitorGates
