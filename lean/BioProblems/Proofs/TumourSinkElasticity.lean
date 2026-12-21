import BioProblems.Statements.TumourSinkElasticity
open BioProblems.Statements.TumourSinkElasticity

namespace BioProblems.Proofs.TumourSinkElasticity

/- PMC9898489, sensitivity Eq. 1 and tumor sink Fig. 5, 0–1500 mL · https://doi.org/10.1186/s13550-023-00958-7 -/
theorem solution_index : effect 5 10 1 2 ≠ effect 10 10 1 2 := by norm_num [effect]

theorem solution_relative (p y dp dy : ℝ) (hp : p ≠ 0) (hy : y ≠ 0) (hd : dp ≠ 0) :
    effect p y dp dy = (dy/y)/(dp/p) := by
  unfold effect
  field_simp

theorem solution_units (p y dp dy a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    effect (a*p) (b*y) (a*dp) (b*dy) = effect p y dp dy := by
  unfold effect
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem solution_peak_threshold (f g : ℝ) (h : 0 < f) :
    (f-g)/f > 1/5 ↔ 5*g < 4*f := by
  rw [gt_iff_lt,lt_div_iff₀ h]
  constructor <;> intro p <;> linarith

end BioProblems.Proofs.TumourSinkElasticity
