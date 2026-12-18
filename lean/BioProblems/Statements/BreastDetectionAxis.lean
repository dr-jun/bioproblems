import Mathlib

/- Eqs. (4)–(7), Theorems 2.1–2.4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12450656.1/PMC12450656.1.xml -/
namespace BioProblems.Statements.BreastDetectionAxis
noncomputable section

def dx (x y a b c d k : ℝ) := x*(1-x-b*y/(c+y)-k/(a+d*x))
def dy (x y p m s e : ℝ) := y*(p*(1-y)*x/(m+x)-s*x-e)
def peak (a d x : ℝ) := (1-x)*(a+d*x)

theorem nonvacuous : (0:ℝ) < 1/2 ∧ 1 < (2:ℝ) ∧
    (3/50:ℝ)/(1/2) < (1/5)/(1/2)+1/100 := by norm_num

end
end BioProblems.Statements.BreastDetectionAxis
