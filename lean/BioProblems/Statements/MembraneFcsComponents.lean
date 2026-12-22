import Mathlib

/-! PMC10295952 · §2.8, Eqs. (1)–(4), Figs. 3, S1–S2
네 수용체의 초기 종양 접촉과 세포막 확산의 관계를 다룬다. 보정된 3차원 시간과 구조 계수, 미지의 두 성분 분율과 막 확산 시간·삼중항 분율 및 수명, 관측 곡선과 생물학적 효과를 구별한다. -/
noncomputable section
namespace BioProblems.Statements.MembraneFcsComponents

def tailData (g b : ℝ) := (g*b,g*b^2)
def gain (T : ℝ) := T/(1-T)
theorem nonvacuous : tailData (1/2) 4 = (2,8) := by norm_num [tailData]

end BioProblems.Statements.MembraneFcsComponents
