import BioProblems.Statements.WhiteCellRatioBarrier

open BioProblems.Statements.WhiteCellRatioBarrier

namespace BioProblems.Proofs.WhiteCellRatioBarrier

noncomputable section

theorem solution_quotients (a b p d q x y z : ℝ) (hy : 0 < y) (hz : 0 < z) :
    (dx a q x*y-x*dy a b p q x y)/y^2 = dr a b p q (x/y) ∧
    (dy a b p q x y*z-y*dz b p d q y z)/z^2 = ds a b p d q (x/y) (y/z) := by
  unfold dx dy dz dr ds
  constructor <;> field_simp <;> ring

/-- x=14, y=7, z=1, k=1. Even with r below B₁ the second
ratio increases above the printed B₂. -/
theorem solution_counterexample :
    2 < B₁ (3/4) (1/5) ∧ original (3/4) (1/2) (1/5) 1 < 7 ∧
    ds (3/4) (1/2) (1/5) 1 (1/2) 2 7 = 91/10 ∧
    ds (3/4) (1/2) (1/5) 1 (1/2) 2 30 < 0 := by
  norm_num [B₁, original, ds]

theorem solution_first (a b p q r : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hq' : q ≤ 1)
    (hr : 0 < r) (h : B₁ a p ≤ r) : dr a b p q r < 0 := by
  have k := (div_le_iff₀ (show 0 < 2*(1-a) by linarith)).mp h
  have w := mul_le_of_le_one_right ha.le hq'
  unfold dr
  apply mul_neg_of_neg_of_pos _ hr
  linarith [mul_le_mul_of_nonneg_right w hr.le, show 0 < b*q*p by positivity]

theorem solution_second : TargetBarrier := by
  intro a b p d q r s M ha hb hb' hp hq hq' hr hM hs h
  have k := (div_le_iff₀ (show 0 < 2*(1-b)*p by
    have : 0 < 1-b := by linarith
    positivity)).mp h
  have w := mul_le_of_le_one_right hb.le hq'
  have j := mul_le_mul_of_nonneg_right w (mul_pos hp hs).le
  have u := mul_lt_mul_of_pos_right (w.trans_lt hb') hp
  unfold ds
  apply mul_neg_of_neg_of_pos _ hs
  linarith [show 0 < a*q*r by positivity]

theorem solution_scaling (a b p d : ℝ) (hp : 0 < p) :
    barrier b p d (B₁ a p) * p = original a b p d := by
  unfold original barrier
  rw [← div_div, div_mul_cancel₀ _ hp.ne']

/-- At the published first threshold the comparison polynomial vanishes,
even though the actual drift is strictly negative there. -/
theorem solution_endpoint (a p : ℝ) (ha : a < 1) :
    (1+p-2*(1-a)*B₁ a p)*B₁ a p = 0 := by
  have h : 0 < 1-a := by linarith
  unfold B₁
  rw [mul_div_cancel₀ _ (show 2*(1-a) ≠ 0 by positivity), sub_self, zero_mul]

end

end BioProblems.Proofs.WhiteCellRatioBarrier
