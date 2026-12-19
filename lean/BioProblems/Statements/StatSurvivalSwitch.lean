import Mathlib

/- Eqs. (2.9)–(2.16), Table 1 and Figs. 3–5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8479343.1/PMC8479343.1.xml -/
namespace BioProblems.Statements.StatSurvivalSwitch
noncomputable section

def gate (B X : ℝ) : Prop := B < 36/25 ∧ 3/10 < X
def switchPoly (a b x : ℝ) :=
  (x-a)*(2*(1+x^2)^2+3*(b*(1+x^2)+4)^2)-8*(1+x^2)^2
def bax (B : ℝ) := (1/5+4/(1+B^2))/5

theorem nonvacuous : gate 1 (bax 1) ∧ ¬gate 2 (bax 2) ∧
    switchPoly (2/5) (5/27) (69/100) < 0 ∧ 0 < switchPoly (2/5) (5/27) (7/10) ∧
    switchPoly (2/5) (5/27) 2 < 0 ∧ 0 < switchPoly (2/5) (5/27) 4 := by
  norm_num [gate, bax, switchPoly]

end
end BioProblems.Statements.StatSurvivalSwitch
