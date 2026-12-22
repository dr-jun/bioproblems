import BioProblems.Statements.EgfrReactionCoordinate

noncomputable section
namespace BioProblems.Proofs.EgfrReactionCoordinate
open BioProblems.Statements.EgfrReactionCoordinate

theorem solution_exclusion {a s ell : ℝ} (ha : 0 < a) (hs : 0 < s) (hl : 0 < ell) :
    away ell (s+a)<away ell s := by
  exact div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log hs (by linarith))) hl
theorem solution_correct_sum {a s ell : ℝ} (ha : 0 < a) (hs : 0 < s) :
    away ell s-away ell (s+a)=Real.log (1+a/s)/ell := by
  unfold away
  rw [← sub_div, show 1+a/s = (s+a)/s by field_simp,Real.log_div (by positivity) hs.ne']
  ring
theorem solution_reflection {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    prog a b c + prog c b a = 1 ∧ away 1 (a+b+c) = away 1 (c+b+a) := by
  rw [show c+b+a=a+b+c by ring]
  refine ⟨?_,rfl⟩
  unfold prog
  rw [show c+b+a=a+b+c by ring,← add_div,div_eq_iff (by positivity)]
  ring
theorem solution_normalization : (780:ℝ)/40=39/2 ∧ (780:ℝ)/(39*40)=1/2 := by norm_num
theorem solution_endpoint (ell : ℝ) (h : 0 < ell) :
    away ell (1+1)<away ell 1 := solution_exclusion (by norm_num) (by norm_num) h

end BioProblems.Proofs.EgfrReactionCoordinate
