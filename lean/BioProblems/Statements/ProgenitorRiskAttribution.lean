import Mathlib

/- Mathematical model, FD1–FD3 and parity simulations
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5477484.1/PMC5477484.1.xml -/
namespace BioProblems.Statements.ProgenitorRiskAttribution
noncomputable section

def renewal (g z i : ℝ) : ℝ := g-i*g/(2*z)
def combine (a b : ℝ) := a+(1-a)*b
theorem nonvacuous : renewal (1/2) 10 20=0 ∧ renewal (1/2) 10 21<0 := by norm_num [renewal]

end
end BioProblems.Statements.ProgenitorRiskAttribution
