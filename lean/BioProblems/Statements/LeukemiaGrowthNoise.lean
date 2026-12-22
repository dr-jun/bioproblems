import Mathlib

/-! PMC12974516 · L1210, Eqs. [9]–[13] and [15]–[18], Fig. 5
평균 회귀율이 양수인 세포 주기에서 성장률 평균의 변동, 분열 잡음·크기 의존성·시간 구간별 식별과 관측된 원인의 관계를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.LeukemiaGrowthNoise

def kernel (x : ℝ) := Real.exp x-Real.exp (-x)-2*x
def continuousPart (x : ℝ) := x-1+Real.exp (-x)
def divisionPart (x : ℝ) := (1-Real.exp (-x))^2
theorem nonvacuous : kernel 0=0 := by norm_num [kernel]

end BioProblems.Statements.LeukemiaGrowthNoise
