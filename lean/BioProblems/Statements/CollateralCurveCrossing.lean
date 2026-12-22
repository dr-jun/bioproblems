import Mathlib

/-! PMC5430816 · Methods, Hill survival equation and EC50 classification
농도와 반효과 농도가 양수이고 H>L인 생존곡선의 기울기 부호, 반효과값 순위와 교차 농도, 측정할 수 없는 곡선과 치료 순서 선택을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.CollateralCurveCrossing

def hill (L H q : ℝ) := L+(H-L)/(1+q)
theorem nonvacuous : hill 0 1 1 = 1/2 := by norm_num [hill]

end BioProblems.Statements.CollateralCurveCrossing
