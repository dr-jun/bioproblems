import Mathlib

namespace BioProblems.Statements.CombinedTransition

/- PMC10652811, Eqs 1–8 and dose scheduling section · https://doi.org/10.1158/2767-9764.crc-23-0257 -/
def fixed (x y f p A B : ℝ) := x*(1+y)=f*(1+A*y) ∧ y*(1+x)=p*(1+B*x)
theorem nonvacuous : fixed 1 1 1 1 1 1 := by norm_num [fixed]

end BioProblems.Statements.CombinedTransition
