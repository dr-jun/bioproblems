import Mathlib

/-! PMC7160004 · Eqs. (1)–(4), PET study, Fig. 7a–c
두 주입량, 간 우엽 질량 1028 g, 총 2.85 GBq와 예측 125.3 Gy를 대조하고 전체 평균에서 영역별 분포를 복원할 조건을 판정한다. -/
noncomputable section
namespace BioProblems.Statements.HepaticYttriumAccounting

def dose (a m : ℝ) := 49.7*a/m
theorem nonvacuous : dose 2850 1028 ∈ Set.Ioo 137.78 137.79 := by norm_num [dose,Set.mem_Ioo]

end BioProblems.Statements.HepaticYttriumAccounting
