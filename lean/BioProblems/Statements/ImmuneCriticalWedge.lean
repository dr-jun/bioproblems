import Mathlib

/- Eqs. (5)–(7), (25)–(27), Theorems 2, 8 and 9
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5676488.1/PMC5676488.1.xml -/
namespace BioProblems.Statements.ImmuneCriticalWedge
noncomputable section

def immune (x y : ℝ) := 1 + x*y/(1+y) - 3*x*y - x
def tumor (x y : ℝ) := y*(1-y-x)
theorem nonvacuous : immune 1 0 = 0 ∧ tumor 1 0 = 0 ∧
    (0 : ℝ) < 1-3*(1/10)/2 := by norm_num [immune,tumor]

end
end BioProblems.Statements.ImmuneCriticalWedge
