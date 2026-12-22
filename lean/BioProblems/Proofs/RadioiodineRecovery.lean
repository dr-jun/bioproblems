import BioProblems.Statements.RadioiodineRecovery

noncomputable section
namespace BioProblems.Proofs.RadioiodineRecovery
open BioProblems.Statements.RadioiodineRecovery

theorem solution_inverse (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) :
    corrected t (x/(1+t*x))=x := by
  have h : 0 < 1+t*x := by positivity
  unfold corrected
  rw [show 1-t*(x/(1+t*x))=1/(1+t*x) by field_simp; ring]
  field_simp
theorem solution_difference (t x y : ℝ) (hx : t*x<1) (hy : t*y<1) :
    corrected t y-corrected t x=(y-x)/((1-t*x)*(1-t*y)) := by
  have h1 : 0 < 1-t*x := by linarith
  have h2 : 0 < 1-t*y := by linarith
  unfold corrected
  rw [div_sub_div _ _ h2.ne' h1.ne',mul_comm (1-t*y)]
  ring
theorem solution_peak (a b y : ℝ) (ha : 0 < a) (hb : a<b) (hy : 0 < y) :
    recovery 1 (a^2) y - recovery 1 (b^2) y ≤ (b-a)/(b+a) := by
  have h0 : 0 < b := ha.trans hb
  unfold recovery
  have h : 0 ≤ (b-a)*(y-a*b)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  field_simp
  linarith
theorem solution_peak_at (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    recovery 1 (a^2) (a*b) - recovery 1 (b^2) (a*b) = (b-a)/(b+a) := by
  unfold recovery
  field_simp
  ring
theorem solution_overload (t x : ℝ) (hx : 0 < x) (h : 1 < t*x) : corrected t x < 0 :=
  div_neg_of_pos_of_neg hx (by linarith)

end BioProblems.Proofs.RadioiodineRecovery
