import BioProblems.Statements.PediatricAllometryAudit

noncomputable section
namespace BioProblems.Proofs.PediatricAllometryAudit
open BioProblems.Statements.PediatricAllometryAudit

theorem solution_index_conflict (x : ℝ) (h : 0 ≤ x) :
    Real.exp x ≠ 0.79 ∧ Real.exp x ≠ 0.07 := by
  have ha := Real.one_le_exp_iff.mpr h
  constructor <;> linarith
theorem solution_distinct_indices :
    Real.exp (Real.log 0.79)=0.79 ∧ Real.exp (Real.log 0.07)=0.07 ∧
    Real.exp (Real.log 0.82)=0.82 := by
  exact ⟨Real.exp_log (by norm_num),Real.exp_log (by norm_num),Real.exp_log (by norm_num)⟩
theorem solution_mass (a c f r : ℝ) : balance a c f r= -c := by unfold balance;ring
theorem solution_area (d c : ℝ) (hc : 0 < c) :
    d/(0.82*c)=(50/41)*(d/c) := by
  field_simp
  ring
theorem solution_residual (d a b c : ℝ) (hc : 0 < c) :
    (d-a)/(0.82*c)>(d-b)/c ↔ a < 0.18*d+0.82*b := by
  rw [gt_iff_lt,div_lt_div_iff₀ hc (by positivity)]
  constructor <;> intro h <;> nlinarith

end BioProblems.Proofs.PediatricAllometryAudit
