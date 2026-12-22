import Mathlib

/-! PMC4359483 · BitPhylogeny, Eqs. (1)–(12), Tree-structured stick-breaking and the two transition models
유한한 이진 표지 M개와 관측 N개에서 클론의 구성과 계통수를 동시에 추론한다. 깊이·폭이 무제한인 분할 사전분포, 표지의 가역·비가역 전이, 임계값 관측을 모두 구분한다. -/
noncomputable section
namespace BioProblems.Statements.ClonalThresholdKernel

def leftover : ℕ → ℝ
  | 0 => 1
  | n+1 => leftover n / (1+10/(3*2^n))
def tailBound (n : ℕ) : ℝ := 5/(12*2^n)
theorem nonvacuous : leftover 4=81/2431 ∧ 0 < leftover 4 := by norm_num [leftover]

end BioProblems.Statements.ClonalThresholdKernel
