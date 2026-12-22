import Mathlib

/-! PMC8538555 · MRI Eqs. (1)–(2), Table 2, 100 frames
양의 평균 신호와 시간 간격에서 영상 변동계수와 유속의 관계, 두 파동 속도·두 부피·두 점도의 차이 및 실제 장내 운동을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.ColonDissolutionContrast

def covR (σ m : ℝ) := 100*σ/m
theorem nonvacuous : covR 1 2=50 := by norm_num [covR]

end BioProblems.Statements.ColonDissolutionContrast
