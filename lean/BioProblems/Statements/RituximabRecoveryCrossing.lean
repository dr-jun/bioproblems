import Mathlib

namespace BioProblems.Statements.RituximabRecoveryCrossing

/- PMC11746908 · K-PD structural model, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11746908/ -/
noncomputable def drift (i k e a d b : ℝ) := i - k*(1+e*a/(a+d))*b
theorem nonvacuous : ∃ i k e d b : ℝ, 0 < d ∧ 0 < b ∧ k*b < i ∧
    i < k*b*(1+e) ∧ drift i k e d d b = 0 :=
  ⟨2,1,2,1,1,by norm_num [drift]⟩

end BioProblems.Statements.RituximabRecoveryCrossing
