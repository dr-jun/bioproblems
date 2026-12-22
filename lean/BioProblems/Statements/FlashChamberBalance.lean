import Mathlib

/-! PMC12860524 · FLASH ionization chamber Eqs. (1)–(8), Table 1
고정 전압, 양의 펄스 길이와 생성량, 두 측정기의 유효 부피와 온도·압력 보정에서 전하 균형 및 실제 효율 차이를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.FlashChamberBalance

def field (x d v c : ℝ) := v/d+c*(x-d/2)
theorem nonvacuous : field 0 1 1 2=0 := by norm_num [field]

end BioProblems.Statements.FlashChamberBalance
