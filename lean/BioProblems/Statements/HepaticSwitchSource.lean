import Mathlib

/- STAR Methods, bifurcation diagrams, three coupled equations, hysteresis and Wiener process.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9437857.1/PMC9437857.1.xml -/
namespace BioProblems.Statements.HepaticSwitchSource
noncomputable section

def hill (l k z : ℝ) := (k+l*z)/(k+z)
theorem nonvacuous : hill (1/2) 1 1=3/4 ∧ hill (1/2) 1 2=2/3 := by norm_num [hill]

end
end BioProblems.Statements.HepaticSwitchSource
