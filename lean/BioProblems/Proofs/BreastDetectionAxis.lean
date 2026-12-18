import BioProblems.Statements.BreastDetectionAxis

open BioProblems.Statements.BreastDetectionAxis

/- Eqs. (4)–(7), Theorems 2.1–2.4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12450656.1/PMC12450656.1.xml -/
namespace BioProblems.Proofs.BreastDetectionAxis
noncomputable section

theorem solution_positive_counterexample :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      dx x y 1 (1/5) (1/2) 8 2 = 0 ∧ dy x y (3/50) (1/2) (1/100) (1/100) = 0 ∧
      x*(1-2/1)+y*(x*((3/50)/(1/2)-(1/5)/(1/2)-1/100)-1/100) < 0 := by
  exact ⟨1/2,1/2,by norm_num [dx,dy]⟩

theorem solution_coexistence_sign :
    (1:ℝ)-1/2-(1/5)*(1/2)/(1/2+1/2) ≠ 2*(1/2)/(1+8*(1/2)) := by norm_num

theorem solution_axis {x a d k : ℝ} (hx : 0 < x) (ha : 0 < a) (hd : 0 < d) :
    dx x 0 a 1 1 d k = 0 ↔ peak a d x = k := by
  simp only [dx, mul_zero, zero_div, sub_zero, mul_eq_zero, hx.ne', false_or, sub_eq_zero]
  exact (eq_div_iff (by positivity : a+d*x ≠ 0))

theorem solution_vertex (a d x : ℝ) :
    4*d*peak a d x = (a+d)^2-(2*d*x-(d-a))^2 := by unfold peak; ring

theorem solution_threshold {x y a b c d k : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hk : (d ≤ a ∧ a ≤ k) ∨ (a < d ∧ (a+d)^2 < 4*d*k)) :
    dx x y a b c d k < 0 := by
  have hl : peak a d x < k := by
    rcases hk with ⟨h,e⟩|⟨_,e⟩
    · unfold peak
      nlinarith [mul_le_mul_of_nonneg_right h hx.le,show 0 < d*x^2 by positivity]
    · exact lt_of_mul_lt_mul_left (by linarith [solution_vertex a d x,sq_nonneg (2*d*x-(d-a))] :
        4*d*peak a d x < 4*d*k) (by positivity)
  have h := (lt_div_iff₀ (by positivity : 0 < a+d*x)).mpr (show (1-x)*(a+d*x)<k from hl)
  exact mul_neg_of_pos_of_neg hx (by linarith [show 0 ≤ b*y/(c+y) by positivity])

end
end BioProblems.Proofs.BreastDetectionAxis
