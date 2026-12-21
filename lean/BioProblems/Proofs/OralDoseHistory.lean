import BioProblems.Statements.OralDoseHistory
open BioProblems.Statements.OralDoseHistory

namespace BioProblems.Proofs.OralDoseHistory

/- PMC6363138, Methods, MDM and CIM, displayed equations 2–6 · https://doi.org/10.1002/psp4.12374 -/
theorem solution_one_point : (samples 0 1 1 1).1=(samples 1 1 1 1).1 ∧
    (samples 0 1 1 1).2 ≠ (samples 1 1 1 1).2 := by norm_num [samples]
theorem solution_observable (g x h y a b : ℝ) (hb : 0 < b) :
    samples g x a b = samples h y a b ↔ x=y ∧ g=h := by
  simp only [samples, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl,k⟩
    exact ⟨rfl,mul_left_cancel₀ hb.ne' (add_left_cancel k)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
theorem solution_error (C V e a b g : ℝ) :
    a*((C+e)*V) - (samples g (C*V) a b).2 = a*V*e-b*g := by
  unfold samples
  ring
theorem solution_srmse : (2:ℝ) ≠ 2/4 ∧ (2:ℝ)/4 = 1/2 := by norm_num

end BioProblems.Proofs.OralDoseHistory
