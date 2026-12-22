import Mathlib

/-! PMC5918460 · Equations (1)–(6), patient-wise prevalence differences and likelihood ratio
종양 세포 분율의 주변분포로 차이 분포와 발생 순서를 추론할 때 환자 내부 의존, 동률, 음의 차이, 표본 간 결합을 검토한다. -/
noncomputable section
namespace BioProblems.Statements.SomaticOrderBounds

def coupling (p q r : ℝ) : Prop := 0 ≤ r ∧ r ≤ p ∧ r ≤ q ∧ p+q-1 ≤ r
def weakOrder (q r : ℝ) := 1-q+r
theorem nonvacuous : coupling (1/2) (1/2) (1/4) := by norm_num [coupling]

end BioProblems.Statements.SomaticOrderBounds
