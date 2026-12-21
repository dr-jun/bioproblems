import Mathlib

namespace BioProblems.Statements.AifScalingResponse

/- PMC4958517, Equations 1–7, Appendix 1a and 2a · https://doi.org/10.1016/j.jmr.2016.05.018 -/
def poly (x k v z : ℝ) := v*z^2-(v*x+k)*z+v*x*k
theorem nonvacuous : poly 3 2 (1/2) 1 = 0 := by norm_num [poly]

end BioProblems.Statements.AifScalingResponse
