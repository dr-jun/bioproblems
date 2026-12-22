import BioProblems.Statements.MigrationFeedbackNullclines
open BioProblems.Statements.MigrationFeedbackNullclines

namespace BioProblems.Proofs.MigrationFeedbackNullclines

/- PMC4667179 · Eq. 1 and input equation in Methods, Figs. 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4667179/ -/
theorem solution_interior (x T A d : ℝ) (ht : 0 < T) (ha : 0 < A) (hd : 0 < d)
    (h : drift x T A d = 0) : 0 < x ∧ x < T := by
  unfold drift at h
  have H : 0 < A+d := by positivity
  constructor
  · apply (mul_lt_mul_iff_right₀ H).mp
    nlinarith [mul_pos ht ha]
  · apply (mul_lt_mul_iff_right₀ H).mp
    nlinarith [mul_pos ht hd]

theorem solution_nullcline (x T A d : ℝ) (h : 0 < A+d) :
    drift x T A d = 0 ↔ x = T*A/(A+d) := by
  rw [eq_div_iff h.ne']
  unfold drift
  constructor <;> intro hu <;> nlinarith

theorem solution_input (x T B I d : ℝ) (h : x < T) :
    drift x T (B+I) d = 0 ↔ I = x*d/(T-x)-B := by
  rw [eq_sub_iff_add_eq,eq_div_iff (sub_pos.mpr h).ne']
  unfold drift
  constructor <;> intro hu <;> nlinarith

theorem solution_silence (x A d : ℝ) (h : 0 < A+d) :
    drift x 0 A d = 0 ↔ x = 0 := by
  rw [solution_nullcline _ _ _ _ h]
  simp

theorem solution_gain (T A d z : ℝ) (h : 0 < A+d) (hz : 0 < z) :
    T*(A+z)/(A+d+z) - T*A/(A+d) = T*d*z/((A+d+z)*(A+d)) := by
  have h' : 0 < A+d+z := by linarith
  field_simp
  ring

theorem solution_tangent (a b c d : ℝ) (ha : a ≠ 0) (hd : d ≠ 0) :
    a*d-b*c = 0 ↔ (-b/a)*(-c/d) = 1 := by
  field_simp
  constructor <;> intro h <;> nlinarith

theorem solution_kernel (a b c d : ℝ) (h : a*d-b*c = 0) :
    a*(-b)+b*a=0 ∧ c*(-b)+d*a=0 := by
  constructor <;> nlinarith

end BioProblems.Proofs.MigrationFeedbackNullclines
