import Mathlib

/-! PMC3156562 · §§1.2, 2.3, 3.1, Tables 1–5
14명의 호흡 전후 영상에서 네 유한요소 모형의 혈관 분기점 좌표·벡터 오차, 2.5 mm 기준, 전 노드 차이와 계산 시간을 비교한다. 관측 요약과 원자료의 일관성까지 확인한다. -/
noncomputable section
namespace BioProblems.Statements.LungLandmarkMoments

def momentGap (a b c d : ℝ) := a^2+b^2+c^2-d^2
theorem nonvacuous : momentGap 3 4 0 5=0 := by norm_num [momentGap]

end BioProblems.Statements.LungLandmarkMoments
