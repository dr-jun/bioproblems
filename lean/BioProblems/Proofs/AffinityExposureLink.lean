import BioProblems.Statements.AffinityExposureLink

noncomputable section
namespace BioProblems.Proofs.AffinityExposureLink
open BioProblems.Statements.AffinityExposureLink

theorem solution_inverse {t a b : ℝ} (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) :
    affinity (freeEnergy t a b) t = b/a := by
  unfold affinity freeEnergy
  rw [show -t*Real.log (a/b)/t = -Real.log (a/b) by field_simp,
    Real.exp_neg,Real.exp_log (by positivity),inv_div]

theorem solution_error (g h t : ℝ) :
    affinity (g+h) t = affinity g t * Real.exp (h/t) := by
  rw [affinity,affinity,add_div,Real.exp_add]

theorem solution_order {g h t : ℝ} (ht : 0 < t) (hgh : g < h) :
    affinity g t < affinity h t := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right hgh ht)

theorem solution_invariance {r : ℝ} (hr : 0 < r) (t a b : ℝ) :
    freeEnergy t (r*a) (r*b) = freeEnergy t a b := by
  rw [freeEnergy,freeEnergy,mul_div_mul_left _ _ hr.ne']

theorem solution_distinct_times :
    freeEnergy 1 2 3 = freeEnergy 1 4 6 ∧ 2+3 ≠ (4:ℝ)+6 := by
  norm_num [freeEnergy]

end BioProblems.Proofs.AffinityExposureLink
