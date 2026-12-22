import Mathlib

/-! PMC3079421 · AFM model (1)–(2), Figs. 2c, 4 and 5
정상·암세포의 한 층 또는 두 층 근사식에서 유효 길이와 밀도를 복원하고 실제 기계적 차이의 원인을 구별한다. 겹치는 유효 거리, 퇴화, 잡음을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.SurfaceBrushRecovery

def sample (a b x y : ℝ) (j : ℕ) := a*x^j+b*y^j
def hankel (a b x y : ℝ) :=
  sample a b x y 0 * sample a b x y 2 - sample a b x y 1 ^ 2
theorem nonvacuous : hankel 1 1 (1/2) (1/3) = 1/36 := by norm_num [hankel,sample]

end BioProblems.Statements.SurfaceBrushRecovery
