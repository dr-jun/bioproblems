import Mathlib

/-! 2605.01083 · Inner boundary: mathematical formulation, Tests for inner boundary approximations, 1j-exact and 2j-exact
이식편·숙주의 양쪽 경계 유속과 전위 차, 1·2차원 해, 유한 두께 근사와 연결 세기에 따른 실제 숙주 흥분을 구별한다. -/
noncomputable section
namespace BioProblems.Statements.GraftInterfaceFlux

def flux (D g jump : ℝ) := D*g-jump
theorem nonvacuous : flux (3/4) (-2) (-2) = 1/2 := by norm_num [flux]

end BioProblems.Statements.GraftInterfaceFlux
