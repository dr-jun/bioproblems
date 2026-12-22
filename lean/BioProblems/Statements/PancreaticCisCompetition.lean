import Mathlib

/-! PMC9867774 · Methods, cell interaction model and Eqs. (1)–(6), delayed Dll1 and Ptf1a variants
비음수 농도, 양의 반감 특성시간과 결합 상수에서 세포 내부와 이웃 결합, 두 리간드의 상이한 생성, 결손 조건과 시간 지연을 포함한 세포 운명 분리를 묻는다. -/
noncomputable section
namespace BioProblems.Statements.PancreaticCisCompetition

def mass (x n d k : ℝ) := k*x-(n-x)*(d-x)
def binding (n d : ℝ) := n*d/(n+d)
theorem nonvacuous :
    ∃ x n d k : ℝ, 0 < x ∧ x < n ∧ x < d ∧ 0 < k ∧ mass x n d k=0 :=
  ⟨1,2,3,2,by norm_num [mass]⟩

end BioProblems.Statements.PancreaticCisCompetition
