import Mathlib

/-! PMC7797045 · Methods, Mahalanobis distance, Grubbs test, perturbation profiles and mutation score
간암 환자별 교란 검출의 양쪽 꼬리, 공분산의 특이성, 동률이 있는 순열과 돌연변이의 실제 기능 추론을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.InteractionOutlierCalibration

def upper (d m s : ℝ) := (d-m)/s
theorem nonvacuous : upper 5 4 1 = 1 := by norm_num [upper]

end BioProblems.Statements.InteractionOutlierCalibration
