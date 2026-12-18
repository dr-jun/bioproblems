import BioProblems.Statements.CombinationInteractionEnvelope

open BioProblems.Statements.CombinationInteractionEnvelope

namespace BioProblems.Proofs.CombinationInteractionEnvelope

noncomputable section

theorem solution_counterexample :
    alpha (-1/2) 1 = 3/4 ∧ ¬ alpha (-1/2) 1 < 1 + (-1/2) ∧
    ¬ alpha 0 1 < 1 + 0 := by norm_num [alpha]

theorem solution_envelope : Envelope := by
  intro s q hs hq
  have h : alpha s q = 1+s-s/(1+q) := by
    unfold alpha
    field_simp
    ring
  have lo (hn : s < 0) : 1+s < alpha s q := by
    rw [h]
    linarith [div_neg_of_neg_of_pos hn (show 0 < 1+q by positivity)]
  refine ⟨?_, fun hn => ⟨lo hn, ?_⟩, ?_, fun hp => ⟨?_, ?_⟩⟩
  · by_cases hn : s < 0
    · linarith [lo hn]
    · have : 0 ≤ s := le_of_not_gt hn
      unfold alpha
      positivity
  · unfold alpha
    linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn hq) (show 0 < 1+q by positivity)]
  · rintro rfl
    simp [alpha]
  · unfold alpha
    exact lt_add_of_pos_right _ (by positivity)
  · rw [h]
    exact sub_lt_self _ (by positivity)

/-- Exact deficit from equal partition, for either sign of s. -/
theorem solution_partition (s a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    alpha s ((a+b)^2/4) - alpha s (a*b) =
      s*(a-b)^2 / ((4+(a+b)^2)*(1+a*b)) := by
  unfold alpha
  field_simp
  ring

theorem solution_unique_extremum (s a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ≠ 0) :
    (alpha s ((a+b)^2/4) = alpha s (a*b) ↔ a = b) := by
  rw [← sub_eq_zero, solution_partition s a b ha hb]
  have hd : (4+(a+b)^2)*(1+a*b) ≠ 0 := by positivity
  simp [div_eq_zero_iff, hd, hs, sub_eq_zero]

theorem solution_inverse (s q : ℝ) (hs : s ≠ 0) (hq : 0 ≤ q) :
    (alpha s q - 1)/(1+s-alpha s q) = q := by
  have he : 1+s-alpha s q = s/(1+q) := by
    unfold alpha
    field_simp
    ring
  rw [he]
  unfold alpha
  field_simp
  ring

theorem solution_sign_partition (s a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hne : a ≠ b) :
    (alpha s (a*b) < alpha s ((a+b)^2/4) ↔ 0 < s) ∧
    (alpha s ((a+b)^2/4) < alpha s (a*b) ↔ s < 0) := by
  have hq := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hd : 0 < (4+(a+b)^2)*(1+a*b) := by positivity
  rw [← sub_pos, ← sub_neg (a := alpha s ((a+b)^2/4)), solution_partition s a b ha hb]
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd, zero_mul]
  have h1 : 0*(a-b)^2 < s*(a-b)^2 ↔ 0 < s := mul_lt_mul_iff_left₀ hq
  have h2 : s*(a-b)^2 < 0*(a-b)^2 ↔ s < 0 := mul_lt_mul_iff_left₀ hq
  simpa only [zero_mul] using And.intro h1 h2

end

end BioProblems.Proofs.CombinationInteractionEnvelope
