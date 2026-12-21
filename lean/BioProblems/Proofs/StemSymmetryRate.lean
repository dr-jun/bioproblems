import BioProblems.Statements.StemSymmetryRate
open BioProblems.Statements.StemSymmetryRate

namespace BioProblems.Proofs.StemSymmetryRate

/- Tunneling rates, rate, Y1–Y2, stem_no, eq:opt1, eq:opt, P2new and eqy1
   https://arxiv.org/src/1305.0100 -/

/-- Compare the two roots on the physical interval. -/
theorem solution_order (a s t y z w : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hs : 0 ≤ s) (ht : s < t) (ht1 : t ≤ 1) (hy : y ≤ 1) (hz : z < y)
    (hw : w ≤ 1) (h1 : stem a s y z = 0) (h2 : stem a t y w = 0) : z < w := by
  have hpos : 0 < a*(t-s)*(z-y)^2/2 :=
    div_pos (mul_pos (mul_pos ha (sub_pos.mpr ht)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz.ne))) (by norm_num)
  have hm : (1-t)*y+t*((w+z)/2) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ht1),
      mul_le_mul_of_nonneg_left (show (w+z)/2 ≤ 1 by linarith) (le_trans hs ht.le)]
  have hd : 0 < 1-a*((1-t)*y+t*((w+z)/2)) := by nlinarith
  have he : (w-z)*(1-a*((1-t)*y+t*((w+z)/2))) = a*(t-s)*(z-y)^2/2 := by
    unfold stem at h1 h2
    linear_combination h1 - h2
  exact sub_pos.mp (pos_of_mul_pos_left (he.symm ▸ hpos) hd.le)

theorem solution_rate (L y z w : ℝ) (hl : 1 < L) (h : z < w) :
    flux L y w < flux L y z := by
  have hi : 1/L < 1 := (div_lt_one (by linarith : 0 < L)).mpr hl
  unfold flux
  exact add_lt_add_left (mul_lt_mul_of_pos_left (by linarith) (by linarith)) _

theorem solution_wrong_root :
    ta 3 (3/4) 3 (1-2/3) ≠ 0 ∧ ta 3 (3/4) 3 (2/3) = 0 := by
  norm_num [ta]

theorem solution_root (r a L y : ℝ) (hr : 0 < r) (ha : 0 < a)
    (h : (L+r-2*r*a*y)^2 = (L+r)^2-4*r*a*L) : ta r a L y = 0 := by
  unfold ta
  apply mul_left_cancel₀ (show 4*r*a ≠ 0 by positivity)
  linear_combination h

theorem solution_initial (r a t : ℝ) (hr : 0 < r) (ha : a < 1) :
    r * stem a t 1 1 < 0 := by
  apply mul_neg_of_pos_of_neg hr
  simpa [stem] using sub_neg.mpr ha

theorem solution_no_saturation (a s y : ℝ) (ha : 0 < a) (hs : 0 < s) (hy : 0 < y) :
    0 < stem a s y 0 := by
  unfold stem
  simp only [zero_mul, zero_add, zero_sub, neg_sq, sub_zero]
  positivity

theorem solution_equilibrium (a s y z : ℝ) (h : stem a s y z = 0) :
    (1-a*y)*z = a*s*(z-y)^2/2 := by
  unfold stem at h
  linear_combination -h

theorem solution_pool (a w : ℝ) (ha : 0 < a) :
    stem a 1 (2*w/(a*(1+w^2))) (2*w^2/(a*(1+w^2))) = 0 := by
  unfold stem
  field_simp
  ring

theorem solution_conflicting_rules :
    (2:ℝ)^10/(1+2^10) ≠ 1-2^10/(1+2^10) := by norm_num

theorem solution_feedback (n m : ℝ) (hm : 0 < m) (h : m < n) :
    1-n/(m+n) < 1/2 ∧ n/(m+n) + (1-n/(m+n)) = 1 := by
  have hn : 0 < n := by linarith
  have he : (1:ℝ)/2 < n/(m+n) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  constructor <;> linarith

theorem solution_slope_reversal :
    ∃ a r w : ℝ, 0 < a ∧ a < 1 ∧ r = a ∧ 0 < w ∧ w < 1 ∧
      2*w < a*(1+w^2) ∧
      (a*(1-w)^2+2*(1-a))*(1+w^2)^2 < 2*r*(1+2*w-w^2)*(1-w)^2 := by
  refine ⟨999999/1000000,999999/1000000,49/50,?_⟩
  norm_num

end BioProblems.Proofs.StemSymmetryRate
