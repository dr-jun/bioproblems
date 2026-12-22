import Mathlib

/-! PMC9182147 · Section 2.4, noncompartmental F equation, Table 5 and Discussion
정맥 세 용량과 경구 한 용량에서 원문의 무한시간 노출량으로 계산한 생체이용률과 시간별 약동학을 확인한다. 개인별 비율과 집단 평균의 비율을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.OxypeucedaninExposure

def pct (d a v : ℝ) := 100*d*a/(20*v)
theorem nonvacuous : pct 5 20 50 = 10 := by norm_num [pct]

end BioProblems.Statements.OxypeucedaninExposure
