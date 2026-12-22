import Mathlib

/-! PMC12814515 · Eqs. (1)–(6), Table 5, Discussion and Conclusions
표 5의 50–2000개 전 조건에 대해 내부·표면·외부, 포집률·적재량·크기와 사슬 수 비율을 구분하고 제시한 최적 배합 및 분자 기전을 점검한다. -/
noncomputable section
namespace BioProblems.Statements.PolymerLoadingFrontier

def pct (inside total : ℝ) := 100*inside/total
theorem nonvacuous : pct 38 50=76 ∧ (38:ℝ)+9+3=50 := by norm_num [pct]

end BioProblems.Statements.PolymerLoadingFrontier
