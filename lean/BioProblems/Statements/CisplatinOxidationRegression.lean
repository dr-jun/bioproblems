import Mathlib

/-! PMC8464812 · Methods, protection indices, Results AIC and Fig. 2
분모가 0이 아닌 효과비, 원점을 지나도록 제한한 최소제곱 기울기 및 절편 유무 선택이 산화 스트레스의 인과적 비율을 정하는지 검토한다. -/
noncomputable section
namespace BioProblems.Statements.CisplatinOxidationRegression

def squaredCost (a b c w : ℝ) := a*w^2-2*b*w+c
def joint (t x z : ℝ) := t*x+(0.938-t)*z
theorem nonvacuous : squaredCost 1 1 1 1=0 ∧ joint 0 1 1=0.938 := by norm_num [squaredCost,joint]

end BioProblems.Statements.CisplatinOxidationRegression
