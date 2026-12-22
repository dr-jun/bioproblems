import BioProblems.Statements.AtorvastatinResponseAudit
open BioProblems.Statements.AtorvastatinResponseAudit

namespace BioProblems.Proofs.AtorvastatinResponseAudit

/- PMC4485649 · Equations (1)–(6), Optimization of the formulations and predicted values · https://pmc.ncbi.nlm.nih.gov/articles/PMC4485649/ -/
theorem solution_report : size 24.7 54.4 20.9 ≠ 70.7 := by norm_num [size]

theorem solution_unseen {b : ℝ} (h : b=1 ∨ b= -1) (f k : ℝ) :
    alter f k b 0=f := by rcases h with rfl|rfl <;> norm_num [alter]

theorem solution_free_prediction (f target : ℝ) :
    alter f ((f-target)*25/16) (-3/5) 0=target := by unfold alter; ring

theorem solution_correct_at_anchor {a b c f observed : ℝ} (ha : a ≠ 0)
    (h : f+a*b=observed) (v : f+a*c=observed) : b=c := by
  apply mul_left_cancel₀ ha
  linarith

theorem solution_bounds {x y z : ℝ} (h₁ : 24.65 ≤ x) (h₂ : x ≤ 24.75)
    (h₃ : 54.35 ≤ y) (h₄ : y ≤ 54.45) (h₅ : 20.85 ≤ z) (h₆ : z ≤ 20.95) :
    99 < -25.8415*x+1.2625*y+1.6435*z+0.3635*(x*y)+0.4155*(x*z)-0.0565*(y*z) := by
  have hxy := mul_le_mul h₁ h₃ (by norm_num) (by linarith)
  have hxz := mul_le_mul h₁ h₅ (by norm_num) (by linarith)
  have hyz := mul_le_mul h₄ h₆ (by linarith) (by norm_num)
  linarith

theorem solution_stable {a b c d e f x y z : ℝ}
    (ha : -25.8415 ≤ a) (hb : 1.2625 ≤ b) (hc : 1.6435 ≤ c)
    (hd : 0.3635 ≤ d) (he : 0.4155 ≤ e) (hf : -0.0565 ≤ f)
    (h₁ : 24.65 ≤ x) (h₂ : x ≤ 24.75)
    (h₃ : 54.35 ≤ y) (h₄ : y ≤ 54.45) (h₅ : 20.85 ≤ z) (h₆ : z ≤ 20.95) :
    70.75 < a*x+b*y+c*z+d*(x*y)+e*(x*z)+f*(y*z) := by
  have hx : 0 ≤ x := by linarith
  have hy : 0 ≤ y := by linarith
  have hz : 0 ≤ z := by linarith
  linarith [solution_bounds h₁ h₂ h₃ h₄ h₅ h₆,mul_le_mul_of_nonneg_right ha hx,
    mul_le_mul_of_nonneg_right hb hy,mul_le_mul_of_nonneg_right hc hz,
    mul_le_mul_of_nonneg_right hd (mul_nonneg hx hy),
    mul_le_mul_of_nonneg_right he (mul_nonneg hx hz),
    mul_le_mul_of_nonneg_right hf (mul_nonneg hy hz)]

end BioProblems.Proofs.AtorvastatinResponseAudit
