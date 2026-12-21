import Mathlib

namespace BioProblems.Statements.SkinMediatorModes

/- PMC10796066 · Eqs. 1A–2B, Figs. 1J, 2–4 and S1–S4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10796066/ -/
noncomputable def H (x : ℝ) := x^2/(1+x^2)
noncomputable def detMode (j b c d p q m : ℝ) := (j-p*m)*(d-q*m)-b*c
theorem nonvacuous : ∃ j b c d p q : ℝ, j+d < 0 ∧ 0 < j*d-b*c ∧ 0 < p ∧ 0 < q ∧
    detMode j b c d p q 1 < 0 := by
  exact ⟨1,-3,1,-2,1/10,10,by norm_num [detMode]⟩

end BioProblems.Statements.SkinMediatorModes
