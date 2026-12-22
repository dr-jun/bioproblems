import BioProblems.Statements.TumourDampingScale

noncomputable section
namespace BioProblems.Proofs.TumourDampingScale
open BioProblems.Statements.TumourDampingScale

theorem solution_scaling {ι : Type} (s : Finset ι) (w a b scale : ι → ℝ)
    (hs : ∀ i ∈ s, 0 < scale i) :
    damping s w (fun i => scale i*a i) (fun i => scale i*b i) =
    damping s w a b := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_div_mul_left _ _ (hs i hi).ne']

theorem solution_loss (M φ : ℝ) (h : 0 < M) :
    M*Real.sin φ / (M*Real.cos φ) = Real.tan φ := by
  rw [mul_div_mul_left _ _ h.ne',Real.tan_eq_sin_div_cos]

theorem solution_inverse_law (b k r s : ℝ) (hk : 0 < k) (hr : 0 < r) (h : r < s) :
    curve b k s < curve b k r := by
  unfold curve
  exact add_lt_add_right (div_lt_div_of_pos_left hk hr h) _

theorem solution_peak :
    (max (3:ℝ) 0 > max 2 2) ∧ (3:ℝ)+0 < 2+2 ∧ (1:ℝ)+2=2+1 := by norm_num

theorem solution_band {ι : Type} (s : Finset ι) (w a b : ι → ℝ) (k : ℝ) :
    damping s (fun i => k*w i) a b = k*damping s w a b := by
  simp only [damping, Finset.mul_sum, mul_assoc]

theorem solution_work (r h b : ℝ) (hr : 1 < r) (hh : 0 < h) (hb : 0 < b) :
    Real.pi*h^2*b < Real.pi*h^2*(r*b) := by
  exact mul_lt_mul_of_pos_left (by nlinarith : b < r*b) (by positivity)

end BioProblems.Proofs.TumourDampingScale
