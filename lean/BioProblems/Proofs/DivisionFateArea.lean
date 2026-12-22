import BioProblems.Statements.DivisionFateArea
open BioProblems.Statements.DivisionFateArea

namespace BioProblems.Proofs.DivisionFateArea

/- arXiv 2606.16803, Main Text, Table 1, Fig. 2, Appendices B–G especially E and F · https://arxiv.org/abs/2606.16803 -/
theorem solution_envelope (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ Real.log 2) :
    Real.log 2 * Real.exp t < 1+t := by
  have hl : Real.log 2 < 7/10 := by linarith [Real.log_two_lt_d9]
  have he : Real.exp t ≤ 2 := (Real.exp_le_exp.mpr hu).trans_eq (Real.exp_log (by norm_num))
  rcases le_or_gt t (2/5) with h|h
  · have hm : 1-t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have hn : Real.log 2 < (1+t)*Real.exp (-t) := by
      nlinarith [mul_le_mul_of_nonneg_left hm (by linarith : 0≤1+t),mul_nonneg ht (sub_nonneg.mpr h)]
    rw [Real.exp_neg,← div_eq_mul_inv] at hn
    exact (lt_div_iff₀ (Real.exp_pos t)).mp hn
  · nlinarith [mul_lt_mul_of_pos_right hl (Real.exp_pos t)]

theorem solution_strict (a s t : ℝ) (ha : 2<a) (hst : s<t) (ht : t≤ Real.log 2) :
    moving a t < moving a s := by
  have he : Real.exp t ≤ 2 := (Real.exp_le_exp.mpr ht).trans_eq (Real.exp_log (by norm_num))
  have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (s-t)) (Real.exp_pos t).le
  rw [← Real.exp_add,sub_add_cancel] at hm
  have hx : Real.exp t - Real.exp s ≤ 2*(t-s) := by
    nlinarith [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hst.le)]
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hl' : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  unfold moving
  nlinarith [mul_le_mul_of_nonneg_left hx hl.le,mul_pos (show 0<a-2*Real.log 2 by linarith) (sub_pos.mpr hst)]

theorem solution_unique_cross (a x : ℝ) (ha : 2<a) (hx : 0≤x) (hl : x≤Real.log 2) :
    ∃! t, t ∈ Set.Icc (0:ℝ) (Real.log 2) ∧ moving a t=x := by
  have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
  have he : moving a (Real.log 2) ≤ x := by
    rw [moving,Real.exp_log (by norm_num)]
    nlinarith [mul_pos hp (sub_pos.mpr ha)]
  have hz : x≤ moving a 0 := by simpa [moving] using hl
  have hc : Continuous (moving a) := by unfold moving; fun_prop
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' hp.le hc.continuousOn (show x ∈ Set.Icc _ _ from ⟨he,hz⟩)
  refine ⟨t,⟨ht,eq⟩,?_⟩
  rintro w ⟨hw,ew⟩
  rcases lt_trichotomy w t with h|h|h
  · linarith [solution_strict a w t ha h ht.2]
  · exact h
  · linarith [solution_strict a t w ha h hw.2]

theorem solution_order (a b t : ℝ) (h : b<a) (hb : 2<b) (ht : 0≤t) (hu : t≤Real.log 2) :
    moving b t < std a b (moving a t) := by
  have ha : 0<a-1 := by linarith
  unfold std moving
  rw [← sub_lt_iff_lt_add',lt_div_iff₀ ha]
  nlinarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr (solution_envelope t ht hu))]

theorem solution_tail (a b x : ℝ) (ha : 2<a) (hb : b<a) (hx : x<1) :
    x < std a b x := by
  have h : 0<a-1 := by linarith
  exact lt_add_of_pos_right _ (div_pos (mul_pos (sub_pos.mpr hb) (sub_pos.mpr hx)) h)

theorem solution_equal (a x t : ℝ) : std a a x=x ∧ moving a t-moving a t=0 := by simp [std]

theorem solution_recurrence (a x : ℝ) :
    cycle a x-a*Real.log 2=(x-a*Real.log 2)/2 := by unfold cycle; ring

theorem solution_area (a b L u : ℝ) (hu : L*Real.exp u=a*u) :
    (a-b)*(a*u^2/2-L*((u-1)*Real.exp u+1))=(a-b)*(a*u-a*u^2/2-L) := by
  have h : L*((u-1)*Real.exp u+1) = (u-1)*(a*u)+L := by rw [← hu]; ring
  rw [h]
  ring

theorem solution_example : Real.log 2 < (4:ℝ)/5 ∧ (4:ℝ)/5 < 5/6 ∧
    (5:ℝ)/6 < std 4 3 (4/5) := by
  unfold std
  constructor
  · linarith [Real.log_two_lt_d9]
  · norm_num

end BioProblems.Proofs.DivisionFateArea
