import Mathlib

/-! PMC6918870 · Methods, enlargement points PE-M and PE-V, TDR formula, pre/post comparisons
직경 3 mm와 부피 50% 증가 사건을 타원체와 닮은꼴 성장에서 대조하고, 기울기 추정식과 전후 추세가 중재 판단을 유일하게 정하는지 점검한다. -/
noncomputable section
namespace BioProblems.Statements.ThyroidGrowthCutoffs

def diamEvent (x y : ℝ) : Prop := 3 ≤ y-x
def volumeEvent (x y : ℝ) : Prop := 3*x ≤ 2*y
def numerator (t u x y : ℝ) := 2*(t*x+u*y)-(t+u)*(x+y)
def denom (t u : ℝ) := 2*(t^2+u^2)-(t+u)^2
theorem nonvacuous : diamEvent 10 13 ∧ volumeEvent 1000 (13^3) := by norm_num [diamEvent,volumeEvent]

end BioProblems.Statements.ThyroidGrowthCutoffs
