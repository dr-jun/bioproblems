import BioProblems.Statements.GestationExposureIntervals
open BioProblems.Statements.GestationExposureIntervals

namespace BioProblems.Proofs.GestationExposureIntervals

/- PMC8807508 · Eqs. (1)–(9), Tables 4–6 and Fig. 6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8807508/ -/
theorem solution_rounded_data :
    window 305 351 ∧ window 275 351 ∧ window 258 351 ∧
    window 5629 6535 ∧ window 5112 6535 ∧ window 4765 6535 ∧
    window 325 327 ∧ window 331 327 ∧ window 336 327 := by decide
theorem solution_bounds (a b x y : ℝ) (h : 72*(2*b+1) < 100*(2*a-1))
    (g : 100*(2*a+1) < 128*(2*b-1)) (hx : 2*a-1 ≤ x) (ix : x ≤ 2*a+1)
    (hy : 2*b-1 ≤ y) (iy : y ≤ 2*b+1) (p : 0 < y) :
    72/100 < x/y ∧ x/y < 128/100 := by
  constructor
  · apply (lt_div_iff₀ p).2
    linarith
  · apply (div_lt_iff₀ p).2
    linarith
theorem solution_auc_conflict (x y : ℝ) (hx : x ≤ 11259) (hy : 13069 ≤ y) :
    100*(x/y-1) < -13 := by
  have e : x/y < 87/100 := (div_lt_iff₀ (by linarith : 0 < y)).2 (by linarith)
  linarith
theorem solution_half_conflict (x y : ℝ) (hx : x ≤ 651) (hy : 653 ≤ y) :
    100*(x/y-1) < 0 := by
  have e : x/y < 1 := (div_lt_iff₀ (by linarith : 0 < y)).2 (by linarith)
  linarith
theorem solution_relative : (100:ℚ)*(5629/6535-1) = -18120/1307 ∧
    (100:ℚ)*(325/327-1) = -200/327 ∧ (100:ℚ)*(162/226-1) < -28 := by norm_num

end BioProblems.Proofs.GestationExposureIntervals
