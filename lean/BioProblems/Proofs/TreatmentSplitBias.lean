import BioProblems.Statements.TreatmentSplitBias

open BioProblems.Statements.TreatmentSplitBias

/- eq:growth through eq:log, eq:chemo-lambda, eq:rad-lambda and schedules
   https://arxiv.org/src/2511.15932 -/
namespace BioProblems.Proofs.TreatmentSplitBias
noncomputable section

theorem solution_early (a b c x y : ℝ) (h : c<a) (hxy : x<y) :
    exposure a b c y < exposure a b c x := by
  unfold exposure
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hxy)]

theorem solution_no_minimum (a b c x : ℝ) (h : c<a) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    ∃ y ∈ Set.Ioo (0:ℝ) 1, exposure a b c x < exposure a b c y := by
  exact ⟨x/2,⟨by linarith [hx.1],by linarith [hx.1,hx.2]⟩,
    solution_early a b c _ _ h (by linarith [hx.1])⟩

theorem solution_kernel (k a c : ℝ) (hk : 0<k) (ht : a<c) :
    (1-Real.exp (-k*(30-c)))/k < (1-Real.exp (-k*(30-a)))/k := by
  apply div_lt_div_of_pos_right _ hk
  have h : -k*(30-a)< -k*(30-c) := by nlinarith
  linarith [Real.exp_lt_exp.mpr h]

theorem solution_lq (a b x : ℝ) (hb : 0 ≤ b) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    effect a b (6*(1-x))+effect a b (6*x) ≤ effect a b 6 := by
  unfold effect
  nlinarith [mul_nonneg hb (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))]

theorem solution_reciprocal (s t R Y : ℝ) (_hs : 0<s) (ht : t<s)
    (hR : R<1) (hr : 0<R) (hY : 0<Y) :
    t*((1-R)+R*Y) < s*(1-R)+s*R*Y := by
  rw [mul_assoc,← mul_add]
  exact mul_lt_mul_of_pos_right ht (by have := sub_pos.mpr hR; positivity)

end
end BioProblems.Proofs.TreatmentSplitBias
