import BioProblems.Statements.ProstateEffectBox

open BioProblems.Statements.ProstateEffectBox

/- LaTeX labels 1–5, J, Uad, Problem (P), 40–46
   https://arxiv.org/src/2007.05098 -/
namespace BioProblems.Proofs.ProstateEffectBox
noncomputable section

theorem solution_variation (k g x y : ℝ) (h : 0 ≤ k) (hu : 0 ≤ (k*x-g)*(y-x)) :
    0 ≤ gap k g x y := by
  unfold gap
  nlinarith [mul_nonneg h (sq_nonneg (y-x))]
theorem solution_zero_penalty (g x M : ℝ) (hl : 0 ≤ x) (hu : x ≤ M)
    (hv : ∀ y, 0 ≤ y → y ≤ M → 0 ≤ (-g)*(y-x)) :
    (0 < g → x=M) ∧ (g < 0 → x=0) := by
  constructor
  · intro h
    by_contra hx
    have q := hv M (le_trans hl hu) le_rfl
    exact (not_lt_of_ge q) (mul_neg_of_neg_of_pos (neg_neg_of_pos h) (sub_pos.mpr (lt_of_le_of_ne hu hx)))
  · intro h
    by_contra hx
    have q := hv 0 le_rfl (le_trans hl hu)
    exact (not_lt_of_ge q) (mul_neg_of_pos_of_neg (neg_pos.mpr h) (sub_neg.mpr (lt_of_le_of_ne hl (Ne.symm hx))))
theorem solution_psa (a b : ℝ) : 0 ≤ (max b 0)^2-(max a 0)^2-2*max a 0*(b-a) := by
  simp only [max_def];split_ifs <;> nlinarith [sq_nonneg (b-a),sq_nonneg b,sq_nonneg a]
theorem solution_switch (k g x y : ℝ) (h : k*x=g) : gap k g x y=k*(y-x)^2/2 := by
  unfold gap
  rw [← h]
  ring

end
end BioProblems.Proofs.ProstateEffectBox
