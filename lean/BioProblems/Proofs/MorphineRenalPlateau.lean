import BioProblems.Statements.MorphineRenalPlateau
open BioProblems.Statements.MorphineRenalPlateau

namespace BioProblems.Proofs.MorphineRenalPlateau

/- PMC5488155, Tables 2 and 3 notes b–e, Fig 3, treatment failure comparison · https://doi.org/10.1007/s40262-016-0471-7 -/
theorem solution_plateau (w g : ℝ) (hw : 0 < w) :
    0 < cl w g ↔ 23/8 < g := by
  unfold cl
  rw [mul_pos_iff_of_pos_left (by positivity : 0 < (471/100 : ℝ)*w)]
  rcases le_total g 90 with h | h
  · rw [min_eq_left h]; constructor <;> intro e <;> linarith
  · rw [min_eq_right h]; constructor <;> intro e <;> linarith

theorem solution_inverse (w g r : ℝ) (hw : 0 < w) :
    cl w g = r ↔ min g 90 = (r / ((471/100)*w) - 1)*10000/128 + 81 := by
  have h : (471/100 : ℝ)*w ≠ 0 := by positivity
  unfold cl
  rw [mul_comm ((471/100 : ℝ)*w), ← eq_div_iff h]
  constructor <;> intro e <;> linarith

theorem solution_cap (w x y : ℝ) (hx : 90 ≤ x) (hy : 90 ≤ y) :
    cl w x = cl w y := by simp only [cl,min_eq_right hx,min_eq_right hy]

theorem solution_tradeoff (a b : ℝ) (ha : 33 ≤ a) (hb : 33 ≤ b) :
    0 < cl 1 a ∧ 0 < cl 1 b ∧ cl (cl 1 a) b = cl (cl 1 b) a := by
  refine ⟨(solution_plateau _ _ (by norm_num)).2 (by linarith),
    (solution_plateau _ _ (by norm_num)).2 (by linarith), ?_⟩
  unfold cl
  ring

theorem solution_route (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1/(1+a+b+c)+b/(1+a+b+c)+a/(1+a+b+c)+c/(1+a+b+c)=1 := by
  field_simp
  ring

end BioProblems.Proofs.MorphineRenalPlateau
