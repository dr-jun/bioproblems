import Mathlib

/- System (1), Eqs. (4)–(12), Theorems 6–7 and numerical simulations
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11647952.1/PMC11647952.1.xml -/
namespace BioProblems.Statements.ImmuneCubicCrossing
noncomputable section

def cubic (l : ℝ) := l^3+l^2-l/8-1/8
theorem nonvacuous : (1:ℝ)-1/2-1/2*(1/2)-1/4 = 0 ∧
    (1:ℝ)-1/2-1/2 = 0 ∧ (6:ℝ)*(1/2)/(1/2+1/2)-5/2-1/2 = 0 := by norm_num

end
end BioProblems.Statements.ImmuneCubicCrossing
