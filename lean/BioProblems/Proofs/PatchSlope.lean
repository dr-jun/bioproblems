import BioProblems.Statements.PatchSlope

namespace BioProblems.Proofs.PatchSlope
open BioProblems.Statements.PatchSlope

theorem solution_patchSecant (a b x y : ℝ) (h : x < y) :
    patchSecant (fun u => a+b*u) x y = b := by
  unfold patchSecant
  rw [div_eq_iff (sub_pos.mpr h).ne']
  ring

theorem solution_monotone (a b : ℝ) (hb : b < 0) :
    StrictAnti fun u : ℝ => a+b*u := by
  intro x y h
  exact add_lt_add_right (mul_lt_mul_of_neg_left h hb) a

theorem solution_reversal : (54:ℝ)>47 ∧ (-3.612:ℝ) > -4.286 := by norm_num

theorem solution_regression (ss xy yy b : ℝ) (h : 0 < ss) :
    yy-xy^2/ss ≤ yy-2*b*xy+b^2*ss ∧
    (yy-xy^2/ss = yy-2*b*xy+b^2*ss ↔ b=xy/ss) := by
  have he : yy-2*b*xy+b^2*ss = yy-xy^2/ss+(b*ss-xy)^2/ss := by field_simp; ring
  rw [he]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [left_eq_add, div_eq_zero_iff, or_iff_left h.ne', sq_eq_zero_iff, sub_eq_zero, eq_div_iff h.ne']

theorem solution_slab (t D c p : ℝ) (hd : 0 < D) (hc : 0 < c) (hp : 0 ≤ p)
    (he : p^2 = 16*D*t/c) : p ≤ 1 ↔ t ≤ c/(16*D) := by
  rw [le_div_iff₀ (by positivity)]
  have hh : p ≤ 1 ↔ p^2 ≤ 1 := by constructor <;> intro g <;> nlinarith
  rw [hh, he, div_le_iff₀ hc]
  constructor <;> intro g <;> linarith

end BioProblems.Proofs.PatchSlope
