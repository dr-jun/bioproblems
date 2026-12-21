import BioProblems.Statements.BetheRangePole
open BioProblems.Statements.BetheRangePole

namespace BioProblems.Proofs.BetheRangePole

/- PMC5574894, Eqs 1–12, Figs 4 and 7 · https://doi.org/10.1038/s41598-017-10554-0 -/
theorem solution_pole (v : ℝ) (hv : 1 < v) (hu : v ≤ 2) :
    1/(3*(v-1)) ≤ rangeKernel v := by
  have hp : 1 < v^2 := by nlinarith
  have h1 := Real.log_le_sub_one_of_pos (by linarith : 0<v^2)
  have h2 : 1 ≤ v^3 := by nlinarith [mul_le_mul_of_nonneg_right hp.le (show 0 ≤ v by linarith)]
  unfold rangeKernel
  rw [div_le_div_iff₀ (by linarith) (Real.log_pos hp)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hv.le)]
theorem solution_cut (F : ℝ → ℝ) (a b c : ℝ) :
    (F c-F b)+(F b-F a) = F c-F a := by ring

end BioProblems.Proofs.BetheRangePole
