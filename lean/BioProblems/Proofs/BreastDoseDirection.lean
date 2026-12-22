import BioProblems.Statements.BreastDoseDirection
open BioProblems.Statements.BreastDoseDirection

namespace BioProblems.Proofs.BreastDoseDirection

/- PMC5801768 · Methods (BSA and dose reduction), Tables 2–3, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5801768/ -/
theorem solution_direction :
    deviation 110 100 = deviation 90 100 ∧ decrease 110 100=0 ∧ decrease 90 100=10 := by
  norm_num [deviation,decrease]

theorem solution_correction (a e : ℝ) (he : 0 < e) :
    decrease a e = deviation a e ↔ a ≤ e := by
  unfold decrease deviation
  rw [mul_left_inj' (by norm_num : (100:ℝ) ≠ 0),div_left_inj' he.ne']
  rcases le_total a e with h|h
  · rw [max_eq_right (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> intro hx <;> linarith
  · rw [max_eq_left (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> intro hx <;> linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem solution_reconstruction :
    ∀ a : Fin 51, (fits 65 241 a.val ↔ a.val=12) ∧ (fits 77 213 a.val ↔ a.val=16) := by
  decide

theorem solution_observed :
    (12:ℝ)/65 < 38/106 ∧ (16:ℝ)/77 < 34/94 ∧
    (50:ℝ)/112 > 15/59 ∧ (57:ℝ)/112 > 20/59 := by norm_num

theorem solution_score (a b p : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) (hq : p < 1) :
    (a+1/2)/p-(b+1/2)/(1-p)=0 ↔ p=(a+1/2)/(a+b+1) := by
  have hh := sub_pos.mpr hq
  field_simp
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.BreastDoseDirection
