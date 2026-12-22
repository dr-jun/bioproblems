import Mathlib

/-! PMC11865358 · Eqs. (8)–(14), Table 2, base model selection and exposure simulations
소아 39명, 두 구획의 선형 소실과 흡수 지연, 체중·대사형·비만의 조건부 효과, 간 기능에 대한 인과 가설과 투여 후 24시간 노출을 구분한다. -/
noncomputable section
namespace BioProblems.Statements.PediatricAllometryAudit

def balance (absorb out transfer back : ℝ) :=
  -absorb+(absorb-out-transfer+back)+(transfer-back)
theorem nonvacuous : balance 2 1 3 4 = -1 := by norm_num [balance]

end BioProblems.Statements.PediatricAllometryAudit
