import BioProblems.Statements.MetastasisRelaxation

noncomputable section
namespace BioProblems.Proofs.MetastasisRelaxation
open BioProblems.Statements.MetastasisRelaxation

theorem solution_elastic (E G v L e : ℝ) (he : e ≠ 0) (hv : -1 < v)
    (ha : E*e = L*e*(1-2*v)+2*G*e) (hl : L*e*(1-2*v)-2*G*v*e=0) :
    G = shear E v := by
  unfold shear
  rw [eq_div_iff (by linarith : (2:ℝ)*(1+v) ≠ 0)]
  exact mul_right_cancel₀ he (by linarith)
theorem solution_printed : (1:ℝ)/(2*(1-1/4)) = 2/3 ∧ shear 1 (1/4) = 2/5 := by
  norm_num [shear]
theorem solution_gate (p : ℝ) :
    (gate p = 0 ↔ 1 ≤ p) ∧ (gate p = 1 ↔ p ≤ 0) ∧
    (0 ≤ p → p ≤ 1 → gate p = 1-p) := by
  unfold gate
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> try constructor <;> grind
theorem solution_relaxation (r z : ℝ) (hr : 0 ≤ r) (hu : r < 1) (hz : 0 ≤ z)
    (hz' : z ≤ 1) : 1 ≤ (1-r*(1-z))/(1-r) ∧ (1-r*(1-z))/(1-r) ≤ 1/(1-r) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-r),div_le_div_iff_of_pos_right (by linarith : 0 < 1-r)]
  constructor <;> nlinarith
theorem solution_wrong_horizon :
    (∫ _ : ℝ in (0:ℝ)..2, (2:ℝ)) ≠ (∫ _ : ℝ in (0:ℝ)..1, (2:ℝ)) := by
  norm_num
theorem solution_constant_shear (g r t : ℝ) :
    (∫ _ : ℝ in (0:ℝ)..t, 2*g*r) = 2*g*(r*t) := by
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring

end BioProblems.Proofs.MetastasisRelaxation
