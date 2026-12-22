import Mathlib

/-! PMC4602157 · TO-DAG algorithm, steps 2–5 and Fig. S10
횡단면 공동확률, 방향 가중치, 선행조건별 확률과 대기시간에서 순서를 식별할 수 있는지 검토한다. 확률 0과 동률을 포함한다. -/
noncomputable section
namespace BioProblems.Statements.OncogenicOrderAmbiguity

def edge (p q j : ℝ) := j/(p*(p+q))
theorem nonvacuous : edge (1/2) (3/8) (1/4)=4/7 ∧ (1:ℝ)/4<3/8 := by norm_num [edge]

end BioProblems.Statements.OncogenicOrderAmbiguity
