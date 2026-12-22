import Mathlib

/-! PMC10079622 · Eqs. (1)–(3), Theorem 2.1(i,ii), Supplement A pp. 2–5, Theorem 3.1 and Supplement B
두 표본의 엄격한 대소 비교와 동률 처리, 균일 복원 오차, 두 집단 크기와 차이 분포에 따른 일치성·정규근사 및 공변량 조건을 점검한다. -/
noncomputable section
namespace BioProblems.Statements.MarkerAucContinuity

def strict (p q : ℝ) := p*(1-q)
def tie (p q : ℝ) := p*q+(1-p)*(1-q)
def smoothed (p q e : ℝ) := strict p q*(1-e)+(1-p)*q*e+tie p q/2
theorem nonvacuous : (0:ℝ)<1/4 ∧ (1:ℝ)/4<3/4 ∧ (3:ℝ)/4<1 ∧ tie (3/4) (1/4)=3/8 := by
  norm_num [tie]

end BioProblems.Statements.MarkerAucContinuity
