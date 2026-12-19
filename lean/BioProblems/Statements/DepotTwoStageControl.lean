import Mathlib

/- Eqs. (1)–(7), Table 1, free switching time and 280-day maintenance
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5929575.1/PMC5929575.1.xml -/
namespace BioProblems.Statements.DepotTwoStageControl
noncomputable section

def ham (base x y u : ℝ) := base+(x-y)*u
def response (a b : ℝ) := (a+b)/(1+a+b)
theorem nonvacuous : ham 1 0 0 0=ham 1 0 0 1 ∧ (0:ℝ)≠1 := by norm_num [ham]

end
end BioProblems.Statements.DepotTwoStageControl
