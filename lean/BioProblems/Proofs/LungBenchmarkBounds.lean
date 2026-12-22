import BioProblems.Statements.LungBenchmarkBounds

noncomputable section
namespace BioProblems.Proofs.LungBenchmarkBounds
open BioProblems.Statements.LungBenchmarkBounds

theorem solution_envelope (v a b : ℝ) (ha : 0<a) (hb : 0<b) (hv : 0≤v)
    (h₁ : v≤a) (h₂ : v≤b) : 0≤ci v a b ∧ ci v a b ≤ 1 := by
  unfold ci
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  rw [sq]
  exact mul_le_mul h₁ h₂ hv ha.le

theorem solution_exact (v a b : ℝ) (ha : 0<a) (hb : 0<b) (hv : 0≤v)
    (h₁ : v≤a) (h₂ : v≤b) : ci v a b=1 ↔ v=a ∧ v=b := by
  unfold ci
  rw [div_eq_iff (by positivity : a*b≠0),one_mul]
  constructor
  · intro he
    constructor
    · by_contra! h
      nlinarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne h₁ h) hb,
        mul_le_mul_of_nonneg_left h₂ hv]
    · by_contra! h
      nlinarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne h₂ h) ha,
        mul_le_mul_of_nonneg_right h₁ hv]
  · rintro ⟨rfl,rfl⟩; ring

theorem solution_inverse (w a b : ℝ) (ha : 0<a) (hb : 0<b) (hw : 0≤w) :
    (∃ v : ℝ, 0≤v ∧ v≤a ∧ v≤b ∧ ci v a b=w) ↔ w*b≤a ∧ w*a≤b := by
  constructor
  · rintro ⟨v,h,h₁,h₂,hc⟩
    rw [ci,div_eq_iff (by positivity : a*b≠0)] at hc
    constructor
    · apply le_of_mul_le_mul_left _ ha
      nlinarith [pow_le_pow_left₀ h h₁ 2]
    · apply le_of_mul_le_mul_left _ hb
      nlinarith [pow_le_pow_left₀ h h₂ 2]
  · rintro ⟨h₁,h₂⟩
    refine ⟨Real.sqrt (w*(a*b)),by positivity,?_,?_,?_⟩
    · exact (Real.sqrt_le_iff.mpr ⟨ha.le,by nlinarith [mul_le_mul_of_nonneg_left h₁ ha.le]⟩)
    · exact (Real.sqrt_le_iff.mpr ⟨hb.le,by nlinarith [mul_le_mul_of_nonneg_left h₂ hb.le]⟩)
    · rw [ci,Real.sq_sqrt (by positivity),mul_div_cancel_right₀ _ (by positivity)]

theorem solution_table :
    (42:ℕ)<151 ∧ 989>955 ∧ 926>836 ∧ 119>73 ∧ 102>94 ∧
    2+191+197=390 ∧ 78+583+1869=2530 ∧ 191>78 := by decide

end BioProblems.Proofs.LungBenchmarkBounds
