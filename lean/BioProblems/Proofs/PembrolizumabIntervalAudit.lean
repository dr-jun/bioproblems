import BioProblems.Statements.PembrolizumabIntervalAudit

noncomputable section
namespace BioProblems.Proofs.PembrolizumabIntervalAudit
open BioProblems.Statements.PembrolizumabIntervalAudit

theorem solution_peak (q z : ℝ) (hl : 0 < q) (hu : q < 1) :
    peak (2*z) (q^2)=2/(1+q)*peak z q := by
  unfold peak
  rw [show 1-q^2=(1-q)*(1+q) by ring]
  have h := sub_pos.mpr hu
  field_simp
theorem solution_trough (q z : ℝ) (hl : 0 < q) (hu : q < 1) :
    q^2*peak (2*z) (q^2)=2*q/(1+q)*(q*peak z q) := by
  rw [solution_peak q z hl hu]
  ring
theorem solution_inverse_change (q : ℝ) (hl : 0 < q) (hu : q < 1) :
    2*q/(1+q)<1 ∧ 1<2/(1+q) := by
  rw [div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor <;> linarith
theorem solution_first_peak (q z : ℝ) (hl : 0 < q) (hu : q < 1) :
    q*peak z q+2*z-peak (2*z) (q^2)=z*q/(1+q) := by
  rw [solution_peak q z hl hu]
  unfold peak
  have h := sub_pos.mpr hu
  field_simp
  ring

end BioProblems.Proofs.PembrolizumabIntervalAudit
