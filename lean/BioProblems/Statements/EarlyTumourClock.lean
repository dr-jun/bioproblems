import Mathlib

/-! PMC7383345 · Tumor volume-doubling rates, Eq. (1), hypothetical rate at birth, limitations
양의 타원체 부피와 최소 두 번의 측정에서 최소제곱 정상식, 출생 시 단일 세포를 가정한 성장률과 실제 발병 시점, 감속과 예후의 연결을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.EarlyTumourClock

def growthFit (n t u y z : ℝ) := (n*z-t*y)/(n*u-t^2)
def clockRate (k t : ℝ) := k/t
theorem nonvacuous : growthFit 2 1 1 1 1 = 1 := by norm_num [growthFit]

end BioProblems.Statements.EarlyTumourClock
