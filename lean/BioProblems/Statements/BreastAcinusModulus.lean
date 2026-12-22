import Mathlib

/-! PMC12849879 · Fig. 2 and particle tracking microrheology Eqs. (2)–(3)
양의 비드 반경과 온도에서 입자 변위로부터 기질의 변형과 탄성률을 복원하고 상피 반응과의 관계를 검토한다. -/
noncomputable section
namespace BioProblems.Statements.BreastAcinusModulus

def storage (j r w : ℝ) := j*w^2/(j^2*w^2+r^2)
def loss (j r w : ℝ) := r*w/(j^2*w^2+r^2)
theorem nonvacuous : storage 1 1 1=1/2 ∧ loss 1 1 1=1/2 := by
  norm_num [storage,loss]

end BioProblems.Statements.BreastAcinusModulus
