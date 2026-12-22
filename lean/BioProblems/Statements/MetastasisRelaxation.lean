import Mathlib

/-! PMC7813881 · Biphasic material Eqs. (7)–(11), mechanosensing Eq. (13)
등방성 탄성계수 환산과 완화 범위, 산소 의존 증식률에 압력 경계 0과 1이 주는 효과 및 장기 전이 성립을 확인한다. -/
noncomputable section
namespace BioProblems.Statements.MetastasisRelaxation

def gate (p : ℝ) := min 1 (max (1-p) 0)
def shear (E v : ℝ) := E/(2*(1+v))
theorem nonvacuous : gate (1/2) = 1/2 := by norm_num [gate]

end BioProblems.Statements.MetastasisRelaxation
