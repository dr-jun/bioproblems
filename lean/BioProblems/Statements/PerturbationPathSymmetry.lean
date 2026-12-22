import Mathlib

/-! PMC5026418 · §§3.4–3.6, Eqs. (4)–(10), Appendix A
암세포 약물 반응의 잠재 경로를 추정하는 계층 모형에서 공분산 양의 정부호성, 척도·부호·연결성에 따른 경로 식별과 실제 직접 표적 검출을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.PerturbationPathSymmetry

def obs (a b r x y : ℝ) := a*(x+r*y)+b*(y+r*x)
def cov (a b c d r : ℝ) := a*c+b*d+r*(a*d+b*c)
theorem nonvacuous : obs 1 2 (1/2) 1 0=2 := by norm_num [obs]

end BioProblems.Statements.PerturbationPathSymmetry
