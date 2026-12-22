import Mathlib

namespace BioProblems.Statements.OxygenControl

/- 2604.21674 · State system, Theorems on existence and first order conditions, §§3–4, parameter table -/
noncomputable def fee (A k u z : ℝ) := A*u*z/(k+z)
noncomputable def minimumSwitch (g x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1 ∧
    ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ g*(y-x)
theorem nonvacuous : minimumSwitch 2 0 ∧ minimumSwitch 0 (1/2) := by
  constructor <;> unfold minimumSwitch <;> refine ⟨by norm_num,by norm_num,?_⟩ <;>
    intro y hl hu <;> linarith

end BioProblems.Statements.OxygenControl
