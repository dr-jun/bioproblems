import Mathlib

/- Equa–Equk and scenarios for G-CSF timing
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4302124.1/PMC4302124.1.xml -/
namespace BioProblems.Statements.GranulocyteToxicityKernel
noncomputable section

def density (k t : ℝ) := k^4*t^3*Real.exp (-k*t)/6
def kernelSlope (k t : ℝ) := k^4*t^2*(3-k*t)*Real.exp (-k*t)/6

theorem nonvacuous : 0 < density 1 3 ∧ kernelSlope 1 3 = 0 := by
  unfold density kernelSlope
  constructor
  · positivity
  · ring

end
end BioProblems.Statements.GranulocyteToxicityKernel
