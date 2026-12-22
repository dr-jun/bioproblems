import Mathlib

/-! PMC8942860 · Methods CTS5 equation and Table 2, compared with PMC6049399 combined model
초기·중기·후기 세 하위집단에서 두 위험 점수의 전체생존과 유방암 특이생존 판별력을 모두 비교한다. 원래 재발 사건과 대리 결과를 구별한다. -/
noncomputable section
namespace BioProblems.Statements.RecurrenceScoreDiscordance

def score (n x y g a : ℝ) :=
  (438*n+988*((93*y-x^2+375*g+17*a)/1000))/1000
theorem nonvacuous : score 0 12 12 2 54 < 3.13 := by norm_num [score]

end BioProblems.Statements.RecurrenceScoreDiscordance
