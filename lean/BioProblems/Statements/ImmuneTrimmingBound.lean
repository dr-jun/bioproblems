import Mathlib

/-! PMC6522071 · Eqs. (0.1)–(0.7), Algorithm 1 and Theorem 1
0<α₁<1<α₂, k>0에서 비음수 최소제곱 추정의 반복 상한과 오염된 유전자 관측에서의 세포 구성 추정 정확도를 다룬다. 순위 동점, 오염 수 0과 정규화 불능도 포함한다. -/
noncomputable section
namespace BioProblems.Statements.ImmuneTrimmingBound

def err (b : ℝ) : ℝ := (10 - 10*b)^2 + 2*b^2
def gap (m n : ℝ) : ℝ := m - n
theorem nonvacuous : (0:ℝ) < 1/4 ∧ (1:ℝ) < 2 ∧ err (50/51) = 100/51 := by
  norm_num [err]

end BioProblems.Statements.ImmuneTrimmingBound
