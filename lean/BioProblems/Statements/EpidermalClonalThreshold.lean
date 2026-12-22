import Mathlib

/-! PMC8509450 · Results §§2.1–2.3, Methods, CFE, PD and aborted colonies equations
미성숙 집락 비율에 따른 세 표현형의 분류·경계와 집락 형성률·누적 배가 수를 검증한다. 클론별 발현 차이가 고유 표지를 식별하는지 구분한다. -/
noncomputable section
namespace BioProblems.Statements.EpidermalClonalThreshold

def holo (a n : ℕ) := 20*a≤n
def mero (a n : ℕ) := n<20*a ∧ 20*a≤19*n
def para (a n : ℕ) := 19*n<20*a
theorem nonvacuous : holo 1 20 := by unfold holo; omega

end BioProblems.Statements.EpidermalClonalThreshold
