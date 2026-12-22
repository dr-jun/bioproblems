import Mathlib

/-! PMC8786978 · Eqs. (29)–(33), Figs. 4 and 7
기질에서 돌출·수축·절단 주기의 빈도와 돌기 끝 속도의 관계를 분석한다. 그림 4의 세 지속시간, 순변위와 이동거리, 주기마다 기질이 달라지는 경우도 고려한다. -/
noncomputable section
namespace BioProblems.Statements.ProtrusionCycleSpeed

def rate (p : ℝ) := 1/(p+80)
def meanV (p u v w : ℝ) := (p*u+60*v+20*w)/(p+80)
theorem nonvacuous : rate 60 = 1/140 ∧ rate 120 = 1/200 ∧ rate 240 = 1/320 := by
  norm_num [rate]

end BioProblems.Statements.ProtrusionCycleSpeed
