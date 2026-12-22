import BioProblems.Statements.TacrolimusResponseCurve

noncomputable section
namespace BioProblems.Proofs.TacrolimusResponseCurve
open BioProblems.Statements.TacrolimusResponseCurve

theorem solution_relative (b e k a : ℝ) (hb : 0 < b) :
    (b-b*(1-fraction e k a))/b=fraction e k a := by
  field_simp
  ring
theorem solution_range {e k a : ℝ} (he : 0 < e) (hk : 0 < k) (ha : 0 ≤ a) :
    0 ≤ fraction e k a ∧ fraction e k a < e := by
  unfold fraction
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).2 (by nlinarith)⟩
theorem solution_inverse {e k a y : ℝ} (hy : y < e) (hk : 0 < k) (ha : 0 ≤ a) :
    fraction e k a = y ↔ a = y*k/(e-y) := by
  rw [fraction,div_eq_iff (by positivity : k+a ≠ 0),eq_div_iff (by linarith : e-y ≠ 0)]
  constructor <;> intro h <;> linarith
theorem solution_two {e f k l a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : a ≠ b)
    (hk : 0 < k) (hl : 0 < l) (he : 0 < e)
    (x : fraction e k a = fraction f l a) (y : fraction e k b = fraction f l b) :
    e=f ∧ k=l := by
  unfold fraction at x y
  field_simp at x y
  have h : e=f := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (e-f)*(a-b)=0 by linarith)).resolve_right (sub_ne_zero.mpr hd))
  subst f
  exact ⟨rfl,mul_left_cancel₀ he.ne' (by linarith)⟩
theorem solution_one : fraction 1 3 1 = fraction (1/2) 1 1 := by norm_num [fraction]

end BioProblems.Proofs.TacrolimusResponseCurve
