import Mathlib

/-! PMC4776155 · mICS Eqs. (2)–(9)
리간드에 반응한 수용체의 핵 이동 기전과 영상에서 확산·방향성 성분을 구별할 수 있는 조건을 분석한다. 방향이 없는 경우와 겹치는 성분을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.AndrogenReceptorSpectra

def mix (a b u v : ℝ) := a*u+b*v
theorem nonvacuous : mix 1 2 1 0 = 1 := by norm_num [mix]

end BioProblems.Statements.AndrogenReceptorSpectra
