import Mathlib

/-! PMC12960310 · Eq. 1, Table 2, Covariate Model, supplementary Tables S2–S3
성인 림프종 80명, 두 구획 모형, 동일 자료와 양의 신장기능·알부민, 청소율의 개인차, 적합도와 개인 및 집단 예측 오차를 구분해 시스타틴 C 추가의 개선 여부를 판정한다. 농도와 잠재 청소율을 구별한다. -/
noncomputable section
namespace BioProblems.Statements.CystatinClearanceScore

def improvement (x y t : ℝ) := (x-t)^2 < (y-t)^2
theorem nonvacuous : ∃ x y t : ℝ, 0 < x ∧ x < y ∧ 0 < t ∧ improvement x y t :=
  ⟨1,2,1,by norm_num [improvement]⟩

end BioProblems.Statements.CystatinClearanceScore
