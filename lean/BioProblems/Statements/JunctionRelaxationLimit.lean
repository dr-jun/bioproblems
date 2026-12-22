import Mathlib

namespace BioProblems.Statements.JunctionRelaxationLimit

/- PMC11500814 · Eqs. (1)–(5), Figs. 1–4, Implementation of T1 transitions · https://pmc.ncbi.nlm.nih.gov/articles/PMC11500814/ -/
noncomputable def boundary (a b l : ℝ) := (a+b)*(a+l)*(b+l)/(2*(a+b+l))
noncomputable def cubic (a b l k x : ℝ) := (x+a)*(x+b)*(x+l)-2*k*x
theorem nonvacuous : boundary 2 1 1 = 9/4 := by norm_num [boundary]

end BioProblems.Statements.JunctionRelaxationLimit
