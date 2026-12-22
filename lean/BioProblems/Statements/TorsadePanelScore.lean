import Mathlib

/-! PMC5601077 · Methods Eq. (1), Figs. 3–4, S33
62개 약물, 심실 모형 1,213개, 기준 농도 1·10·30·100배에서 세포별 이상 반응을 통합하는 점수와 실험 분류의 일치성을 검토한다. 영·포화, 용량 추가 및 세포 간 중복을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.TorsadePanelScore

def score (n a b c d : ℝ) := (300*a+30*b+10*c+3*d)/(343*n)
theorem nonvacuous : score 1213 1 0 0 0 = 300/416059 ∧ 0 < score 1213 1 0 0 0 := by
  norm_num [score]

end BioProblems.Statements.TorsadePanelScore
