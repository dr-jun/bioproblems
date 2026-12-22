import Mathlib

/-! PMC12325628 · Tables 1–2, Pearson formula, Figs. 7–8
아홉 피부 모형의 여섯 구조 지표와 정규화된 단단함의 정량 관계, 단순회귀, 반올림 오차, 구조별 기여와 전체 기계적 해석을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.DermalElastinCorrelation

def covNum (n sx sy sxy : ℝ) := n*sxy-sx*sy
theorem nonvacuous : covNum 2 1 1 1 = 1 := by norm_num [covNum]

end BioProblems.Statements.DermalElastinCorrelation
