import BioProblems.Statements.StemSineRoutes
open BioProblems.Statements.StemSineRoutes

namespace BioProblems.Proofs.StemSineRoutes

/- PMC8590129 · Eq. 1 and Figs. 1–10, discussion and conclusion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8590129/ -/
theorem solution_routes (r x : ℝ) (n : ℕ) :
    (step r)^[n] (x + 2*Real.pi) = (step r)^[n] x + 2*Real.pi ∧
    (step r)^[n] (-x) = -(step r)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih.1, ih.2]
    unfold step
    rw [Real.sin_add_two_pi,Real.sin_neg]
    constructor <;> ring

theorem solution_jacobian (r x : ℝ) (n : ℕ) :
    1+r*Real.cos ((step r)^[n] (x+2*Real.pi)) = 1+r*Real.cos ((step r)^[n] x) ∧
    1+r*Real.cos ((step r)^[n] (-x)) = 1+r*Real.cos ((step r)^[n] x) := by
  rw [(solution_routes r x n).1,(solution_routes r x n).2,Real.cos_add_two_pi,Real.cos_neg]
  exact ⟨rfl,rfl⟩

theorem solution_fixed (r : ℝ) : step r Real.pi = Real.pi ∧
    (|1+r*Real.cos Real.pi| < 1 ↔ 0 < r ∧ r < 2) := by
  simp only [step,Real.sin_pi,Real.cos_pi,mul_zero,add_zero,true_and,abs_lt]
  constructor <;> intro h <;> constructor <;> linarith

theorem solution_two (r a : ℝ) :
    step r (Real.pi-a) = Real.pi+a ∧ step r (Real.pi+a) = Real.pi-a ↔
      r*Real.sin a = 2*a := by
  unfold step
  rw [Real.sin_pi_sub,add_comm Real.pi a,Real.sin_add_pi]
  constructor
  · intro h; linarith [h.1]
  · intro h; constructor <;> linarith

theorem solution_multiplier {r a : ℝ} (h : 0 < r) :
    |(1-r*Real.cos a)^2| < 1 ↔ 0 < Real.cos a ∧ r*Real.cos a < 2 := by
  rw [abs_of_nonneg (sq_nonneg _),sq_lt_one_iff_abs_lt_one,abs_lt]
  constructor
  · intro H
    exact ⟨pos_of_mul_pos_right (by linarith : 0 < r*Real.cos a) h.le,by linarith⟩
  · intro H; have h' := mul_pos h H.1; constructor <;> linarith [H.2]

theorem solution_not_kurtosis :
    let m₂ : ℝ := ((-1)^2+1^2)/2
    let m₃ : ℝ := ((-1)^3+1^3)/2
    let m₄ : ℝ := ((-1)^4+1^4)/2
    m₃/Real.sqrt m₂ = 0 ∧ m₄/m₂^2 = 1 := by norm_num

theorem solution_kurtosis_scale (a m₂ m₄ : ℝ) (ha : a ≠ 0) (hm : 0 < m₂) :
    a^4*m₄/(a^2*m₂)^2 = m₄/m₂^2 := by
  field_simp

end BioProblems.Proofs.StemSineRoutes
