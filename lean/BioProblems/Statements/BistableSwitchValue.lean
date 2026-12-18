import Mathlib

/- Eqs. (1)–(6), Formulation of the optimal control problem, Results, Figs. 4–8
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9534689.1/PMC9534689.1.xml -/
namespace BioProblems.Statements.BistableSwitchValue
noncomputable section

def mass (p q s r x y : ℝ) := (p-s)*x+r*y+(q-r)*y+s*x
theorem nonvacuous : mass 1 2 3 4 1 1 = 3 := by norm_num [mass]

end
end BioProblems.Statements.BistableSwitchValue
