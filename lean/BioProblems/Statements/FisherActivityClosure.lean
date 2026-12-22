import Mathlib

namespace BioProblems.Statements.FisherActivityClosure

/- PMC6326591 · Eqs. (1)–(7), Theorem 1, Eqs. (18) and (20)–(25) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6326591/ -/
noncomputable def flux (D L K w X : ℝ) := D*X+L*w*(1-w/K)
noncomputable def two (D E L M K u v X Y : ℝ) :=
  D*X+E*Y+(L*u+M*v)*(1-(u+v)/K)
theorem nonvacuous :
    two 1 2 1 1 2 1 0 1 0 ≠ two 1 2 1 1 2 0 1 0 1 := by norm_num [two]

end BioProblems.Statements.FisherActivityClosure
