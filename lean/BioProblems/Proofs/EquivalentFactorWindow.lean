import BioProblems.Statements.EquivalentFactorWindow
open BioProblems.Statements.EquivalentFactorWindow

namespace BioProblems.Proofs.EquivalentFactorWindow

/- PMC12907708 · Statistical analysis (1)–(2), Figs. 3–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12907708/ -/
theorem solution_range {b t k x : ℝ} (h : b < t) (hk : 0 < k) (hx : 0 ≤ x) :
    b ≤ response b t k x ∧ response b t k x < t := by
  have he : 0 < t-b := sub_pos.mpr h
  unfold response
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
    nlinarith

theorem solution_inverse {b t k x y : ℝ} (hk : 0 < k) (hx : 0 ≤ x) (hy : y < t) :
    response b t k x=y ↔ x=inverseEq b t k y := by
  rw [response,inverseEq,add_comm,← eq_sub_iff_add_eq,
    div_eq_iff (by positivity : k+x ≠ 0),eq_div_iff (sub_pos.mpr hy).ne']
  constructor <;> intro h <;> linarith

theorem solution_exists {b t k y : ℝ} (h : b < t) (hk : 0 < k) :
    (∃! x : ℝ, 0 ≤ x ∧ response b t k x=y) ↔ b ≤ y ∧ y < t := by
  constructor
  · rintro ⟨x,⟨hx,rfl⟩,_⟩
    exact solution_range h hk hx
  · rintro ⟨h₀,h₁⟩
    have hx : 0 ≤ inverseEq b t k y :=
      div_nonneg (mul_nonneg hk.le (sub_nonneg.mpr h₀)) (sub_nonneg.mpr h₁.le)
    exact ⟨_,⟨hx,(solution_inverse hk hx h₁).mpr rfl⟩,
      fun x v => (solution_inverse hk v.1 h₁).mp v.2⟩

theorem solution_gap {b t k y z : ℝ} (h₁ : y < t) (h₂ : z < t) :
    inverseEq b t k z-inverseEq b t k y=k*(t-b)*(z-y)/((t-y)*(t-z)) := by
  unfold inverseEq
  field_simp [(sub_pos.mpr h₁).ne',(sub_pos.mpr h₂).ne']
  ring

theorem solution_window {b t k x y : ℝ} (h : b < t) (hk : 0 < k) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : response b t k x ≤ response b t k y ↔ x ≤ y := by
  unfold response
  rw [add_le_add_iff_left,div_le_div_iff₀ (by positivity) (by positivity)]
  have v : 0 < k*(t-b) := mul_pos hk (sub_pos.mpr h)
  conv_rhs => rw [← mul_le_mul_iff_right₀ v]
  constructor <;> intro hh <;> nlinarith

theorem solution_flat (b k x : ℝ) : response b b k x=b := by simp [response]

end BioProblems.Proofs.EquivalentFactorWindow
