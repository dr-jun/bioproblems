import BioProblems.Statements.CloneSnapshotLaw
open BioProblems.Statements.CloneSnapshotLaw

namespace BioProblems.Proofs.CloneSnapshotLaw

/- Minimal models, hazard_X, hazard_Y, mABY, Appendix A appx1 and mABX_appendixA2
   https://arxiv.org/src/2004.12902 -/

theorem solution_switch_support (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 < prefixRate a b c d ↔ (0<a ∧ 0<b) ∨ (0<c ∧ 0<d) := by
  unfold prefixRate
  constructor
  · intro h
    by_cases e : 0 < a*b
    · exact Or.inl ⟨pos_of_mul_pos_left e hb, pos_of_mul_pos_right e ha⟩
    · have g : 0 < c*d := by linarith
      exact Or.inr ⟨pos_of_mul_pos_left g hd, pos_of_mul_pos_right g hc⟩
  · rintro (⟨i,j⟩|⟨i,j⟩)
    · exact add_pos_of_pos_of_nonneg (mul_pos i j) (mul_nonneg hc hd)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hb) (mul_pos i j)

theorem solution_matching_amplitude (a b g h : ℝ) :
    ((a+b)/2 = a ∧ 2*h = g) ↔ (a=b ∧ h=g/2) := by
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem solution_appendix_counterexample (t : ℝ) (ht : 0 < t) :
    (Real.exp t + Real.exp (-t))/2 < Real.exp t := by
  linarith [Real.exp_lt_exp.mpr (show -t < t by linarith)]


theorem solution_division_inversion (a b c r t x y w : ℝ) (hr : 0 < r) (ht : 0 < t)
    (hx : x = a*(Real.exp (-r*t)-Real.exp (-2*r*t))/r)
    (hy : y = b*t*Real.exp (-r*t))
    (hw : w = c*(1-Real.exp (-r*t))/r) :
    x*r/(Real.exp (-r*t)-Real.exp (-2*r*t)) = a ∧
    y/(t*Real.exp (-r*t)) = b ∧ w*r/(1-Real.exp (-r*t)) = c := by
  have h : 0 < r*t := by positivity
  have h1 : 0 < Real.exp (-r*t)-Real.exp (-2*r*t) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have h2 : 0 < 1-Real.exp (-r*t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [hx,hy,hw]
  rw [div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne', mul_div_cancel_right₀ _ h1.ne', mul_div_cancel_right₀ _ h2.ne', mul_assoc b, mul_div_cancel_right₀ _ (by positivity : t * Real.exp (-r*t) ≠ 0)]
  simp

end BioProblems.Proofs.CloneSnapshotLaw
