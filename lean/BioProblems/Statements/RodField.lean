import Mathlib

namespace BioProblems.Statements.RodField

/- PMC3039627 · Electric field model and Appendix, Eq 1–2 and component derivations · https://pmc-oa-opendata.s3.amazonaws.com/PMC3039627.1/PMC3039627.1.xml -/
def radiusSq (x y : ℝ) := x^2+y^2
theorem nonvacuous : radiusSq (0-2) 0 * radiusSq (0+2) 0 = 16 := by norm_num [radiusSq]

end BioProblems.Statements.RodField
