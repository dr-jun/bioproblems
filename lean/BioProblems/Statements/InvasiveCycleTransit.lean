import Mathlib

/-! PMC11348062 · Eqs. (1)–(16), Methods, refractory period and passive transport
다섯 주기의 정규화된 밀도, 공간 이동, 끝점 무유속과 먼 쪽 기울기 조건, G2 불응기 및 M기 유입의 보존, 3차원 침윤에서의 집단 흐름을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.InvasiveCycleTransit

def matched (b m p h : ℝ) := h*((b+m)*p-m)=b*m
theorem nonvacuous : ∃ b m p h : ℝ, 0 < b ∧ 0 < m ∧ 0 < p ∧ p < 1 ∧ 0 < h ∧ matched b m p h :=
  ⟨1,1,3/4,2,by norm_num [matched]⟩

end BioProblems.Statements.InvasiveCycleTransit
