import Mathlib

namespace BioProblems.Statements.BiomarkerLatentPrecision

/- PMC3788617 · Bayesian logistic regression FD3–FD9, allocation (2)–(3), profile (4)–(5), stopping rules · https://pmc.ncbi.nlm.nih.gov/articles/PMC3788617/ -/
noncomputable def energy (A h x : ℝ) := A*x^2-2*h*x
theorem nonvacuous : ∃ a w x z : ℝ, 0 < a ∧ 0 < w ∧ z > 0 ∧
    a+w*x^2=2 ∧ w*x*z=1 :=
  ⟨1,1,1,1,by norm_num⟩

end BioProblems.Statements.BiomarkerLatentPrecision
