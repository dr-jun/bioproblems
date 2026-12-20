import Mathlib

/- Eqs. (1)–(8), Fig. 4 definitions of τ, D−P+ to D+P−.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6510448.1/PMC6510448.1.xml -/
namespace BioProblems.Statements.EpigeneticPassage
noncomputable section

def direct (a b c d z : ℝ) := (a*b/(z+b+c)+a*b/(z+a+d))/(z+a+b)
def ret (a b c d z : ℝ) := (a*c/(z+b+c)+b*d/(z+a+d))/(z+a+b)
theorem nonvacuous : direct 1 1 1 1 0 = 1/2 ∧ ret 1 1 1 1 0 = 1/2 := by
  norm_num [direct,ret]

end
end BioProblems.Statements.EpigeneticPassage
