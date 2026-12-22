import BioProblems.Statements.PediatricRatios

namespace BioProblems.Proofs.PediatricRatios
open BioProblems.Statements.PediatricRatios

theorem solution_matching (x y : ℝ) (hx : 0 < x) :
    (∃ r : ℝ, r*x=1 ∧ r*y=1) ↔ x=y := by
  constructor
  · rintro ⟨r,u,v⟩
    have h : r ≠ 0 := by intro h; simp [h] at u
    exact mul_left_cancel₀ h (u.trans v.symm)
  · rintro rfl
    exact ⟨_,one_div_mul_cancel hx.ne',one_div_mul_cancel hx.ne'⟩

theorem solution_minimax (x y r : ℝ) (hx : 0 < x) (hy : x ≤ y) :
    (y-x)/(x+y) ≤ loss x y r ∧
    ((y-x)/(x+y) = loss x y r ↔ r=2/(x+y)) := by
  have hy0 := hx.trans_le hy
  have h : 0 < x+y := by positivity
  have hu : 1-r*x ≤ loss x y r := by
    unfold loss
    rw [← neg_sub]
    exact (neg_le_abs _).trans (le_max_left _ _)
  have hv : r*y-1 ≤ loss x y r :=
    (le_abs_self _).trans (le_max_right _ _)
  have hl := mul_le_mul_of_nonneg_left hu hy0.le
  have hr := mul_le_mul_of_nonneg_left hv hx.le
  refine ⟨(div_le_iff₀ h).mpr (by linarith), ?_⟩
  constructor
  · intro he
    have he' := (div_eq_iff h.ne').mp he
    have h1 : 1-r*x = loss x y r := by
      by_contra! heq
      have hlt := lt_of_le_of_ne hu heq
      linarith [mul_lt_mul_of_pos_left hlt hy0]
    have h2 : r*y-1 = loss x y r := by
      by_contra! heq
      have hlt := lt_of_le_of_ne hv heq
      linarith [mul_lt_mul_of_pos_left hlt hx]
    rw [eq_div_iff h.ne']; linarith
  · rintro rfl
    have a : 2/(x+y)*x-1 = -((y-x)/(x+y)) := by field_simp; ring
    have b : 2/(x+y)*y-1 = (y-x)/(x+y) := by field_simp; ring
    unfold loss
    rw [a,b,abs_neg,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hy) h.le),max_self]

theorem solution_ratio_inverse (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (p/q)*(q/p) = 1 ∧ (1 < p/q ↔ q/p < 1) := by
  constructor
  · field_simp
  · rw [one_lt_div hq,div_lt_one hp]

theorem solution_obese_table :
    (1.47 : ℝ) < 2553.6 / 1730 ∧ (2553.6:ℝ)/1730 < 1.48 ∧
    2553.6/1730 ≠ (1.38:ℝ) ∧ (3830:ℝ)/2553.6 > 1.49 := by norm_num

end BioProblems.Proofs.PediatricRatios
