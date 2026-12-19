import Mathlib

/- Symmetric Eqs. (3.3)–(3.11), (3.14)–(3.15), Figures 2 and 4. PMC graphics e056–e065, e087, e089.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3098230.1/PMC3098230.1.xml -/
namespace BioProblems.Statements.FateContinuum
noncomputable section

def den (b c d x y : ℝ) := x*y+b*x+c*y+d
def rate (a b c d f x y : ℝ) := a*x/den b c d x y - f*x
def rest (a b c d f x y : ℝ) : Prop :=
  rate a b c d f x y = 0 ∧ rate a b c d f y x = 0
theorem nonvacuous : rest 4 1 1 1 1 1 1 ∧ rest 4 1 1 1 1 3 0 ∧
    ¬ rest 4 1 2 1 1 1 1 := by norm_num [rest,rate,den]

end
end BioProblems.Statements.FateContinuum
