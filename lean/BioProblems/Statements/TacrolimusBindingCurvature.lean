import Mathlib

/- Equations e1–e13, equ1–equ12, model comparisons
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9681907.1/PMC9681907.1.xml -/
namespace BioProblems.Statements.TacrolimusBindingCurvature
noncomputable section

def blood (K B x : ℝ) := x + B*x/(K+x)
def dose (V K x : ℝ) := V*x/(K+x)
theorem nonvacuous : blood 1 2 1 = 2 ∧ dose 6.62 6.46 6.46 = 3.31 := by
  norm_num [blood,dose]

end
end BioProblems.Statements.TacrolimusBindingCurvature
