import Mathlib

/-! PMC11469229 · Eqs. (1)–(8), Fig. 4a and vascular mechanics
양의 길이·반지름과 원호 각도에서 뼈의 변형률과 중심 변위 관계, 직선 경계와 물성에 따른 골수 혈관 전달을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.MarrowBendingMap

def bending (x : ℝ) := x/Real.sin x-1
def displacement (L x : ℝ) := L/2*Real.tan (x/2)
theorem nonvacuous : displacement 2 (Real.pi/2) = 1 := by
  rw [displacement,show Real.pi/2/2 = Real.pi/4 by ring,Real.tan_pi_div_four]
  norm_num

end BioProblems.Statements.MarrowBendingMap
