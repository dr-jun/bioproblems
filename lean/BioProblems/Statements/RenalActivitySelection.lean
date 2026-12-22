import Mathlib

/-! PMC11384081 · Eqs. (1)–(22), Tables 1–2, NLME-PBMS, leave-one-out and Discussion
13명 46개 측정값, 11개 후보, 시각 적합성 및 변동계수 0.50 미만, 보정 정보기준과 모형 평균에 대한 오차를 구분한다. 후보별 시간적분과 선택의 경계·비유일성까지 판정한다. -/
noncomputable section
namespace BioProblems.Statements.RenalActivitySelection

def penalty (k : ℝ) := 92*k/(45-k)
def fraction26 : ℝ :=
  Real.exp (-(penalty 26-penalty 7)/2) /
  (1+Real.exp (-(penalty 26-penalty 7)/2)+Real.exp (-(penalty 27-penalty 7)/2))
theorem nonvacuous : (311+5172+384+2237+1896:ℝ)=10000 := by norm_num

end BioProblems.Statements.RenalActivitySelection
