import Mathlib

namespace BioProblems.Statements.LineageNineStates

/- PMC2580821 · Materials and Methods Eq. 1 (e002), Figs. 1–2 and S1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2580821/ -/
noncomputable def rhs (x y : ℝ) := 9/70*(1+139/9*x^2+y^2+139/9*x^2*y^2)/(1+x^2+y^2+x^2*y^2)-x
theorem nonvacuous : rhs (1/5) (9/7)=0 ∧ rhs (9/7) (1/5)=0 := by norm_num [rhs]

end BioProblems.Statements.LineageNineStates
