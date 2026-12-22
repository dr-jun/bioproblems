import BioProblems.Statements.SaponinPerfusionAudit

noncomputable section
namespace BioProblems.Proofs.SaponinPerfusionAudit
open BioProblems.Statements.SaponinPerfusionAudit

theorem solution_detection {f a c m : ℝ} (ha : 0<a) (hc : 0<c) :
    apparent f a c < m ↔ f < m*a*c := by
  rw [apparent, div_lt_iff₀ (mul_pos ha hc), mul_assoc]

theorem solution_corrected_ratio {q x y s : ℝ} (hq : 0<q) (hs : 0<s) (hx : 0<x) (hy : 0<y) :
    effective q x s > effective q y s ↔ x < y := by
  unfold effective
  change -q * Real.log y / s < -q * Real.log x / s ↔ x < y
  rw [div_lt_div_iff_of_pos_right hs, neg_mul, neg_mul, neg_lt_neg_iff, mul_lt_mul_iff_right₀ hq]
  exact Real.log_lt_log_iff hx hy

theorem solution_censored {h : ℝ} (hh : h < 83/100) :
    4*h < 396/100 ∧ (2500:ℝ)/267 > 9 := by constructor <;> linarith

theorem solution_table_rounding {p v : ℝ} (hp : p ≤ 9.275) (hv : 16.425 ≤ v) :
    p/v < 0.585 := by rw [div_lt_iff₀ (by linarith : 0<v)]; linarith

theorem solution_equal_dose : (9.27:ℝ)/16.43 = 927/1643 ∧ (9.27:ℝ)/16.43 ≠ 59/100 := by
  norm_num

end BioProblems.Proofs.SaponinPerfusionAudit
