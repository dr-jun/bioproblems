import Mathlib

/-! PMC4489566 · Introduction, Methods, Discussion, Figs. 3–7 and Table 1
완전 회복을 가정한 선형 이차 모형에서 3 Gy 민감도와 다섯 분할의 75·100·150% 환산을 확인하고 뼈의 파단·항복 강도에 대한 추론을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.MandibleFractionDose

def bed (n d r : ℝ) := n*d*(1+d/r)
theorem nonvacuous : bed 5 7 3=bed 35 2 3 := by norm_num [bed]

end BioProblems.Statements.MandibleFractionDose
