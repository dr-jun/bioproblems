import Mathlib

/-! PMC8818109 · Eqs. (1)–(4), upFBA and gene deletion analysis
0시간과 24시간의 일곱 대사물질 비율과 초기 농도 범위, 고정 수송, 절댓값 합 최소화에서 유일한 대사 흐름과 유전자 결손 효과를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.StromalFluxCertificate

def delta (c s t : ℝ) := c*(t/s-1)
theorem nonvacuous : delta 4 2 3 = 2 := by norm_num [delta]

end BioProblems.Statements.StromalFluxCertificate
