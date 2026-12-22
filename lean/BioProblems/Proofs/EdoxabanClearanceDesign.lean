import BioProblems.Statements.EdoxabanClearanceDesign

noncomputable section
namespace BioProblems.Proofs.EdoxabanClearanceDesign
open BioProblems.Statements.EdoxabanClearanceDesign

theorem solution_alias (b e x t a r z : ℝ) :
    logCL b e x (t+z) a (r-z*a) = logCL b e x t a r := by unfold logCL; ring
theorem solution_contrast (b e x t r : ℝ) :
    logCL b e x t 1 r - logCL b e x t 0 r = t := by unfold logCL; ring
theorem solution_design (b e t x y : ℝ) (hx : x ≠ 0)
    (h₀ : logCL b e 0 t 0 0 = 0) (h₁ : logCL b e x t 0 0 = 0)
    (h₂ : logCL b e y t 1 0 = 0) : b=0 ∧ e=0 ∧ t=0 := by
  simp [logCL] at h₀ h₁ h₂
  subst b
  have he : e=0 := (mul_eq_zero.mp (show e*x=0 by linarith)).resolve_right hx
  subst e
  simp_all
theorem solution_collinear (b e t x k z : ℝ) :
    logCL b (e-z*k) x (t+z) (k*x) 0 = logCL b e x t (k*x) 0 := by
  unfold logCL
  ring
theorem solution_offset : (1/100:ℝ)/(141/5) = 1/2820 := by norm_num

end BioProblems.Proofs.EdoxabanClearanceDesign
