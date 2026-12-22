import BioProblems.Statements.LymphTransferBalance
open BioProblems.Statements.LymphTransferBalance

namespace BioProblems.Proofs.LymphTransferBalance

/- PMC9851243 · MPET2 Eqs. (2)–(9), (12)–(21), flow sign and boundary data · https://pmc.ncbi.nlm.nih.gov/articles/PMC9851243/ -/
theorem solution_donor (z u v : ℝ) :
    flux z u v = if 0 ≤ z then z*u else z*v := by
  unfold flux
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (not_le.mp h)]; ring
theorem solution_extension (u v : ℝ) :
    Continuous (fun z => flux z u v) ∧ flux 0 u v = 0 := by
  unfold flux; exact ⟨by fun_prop,by simp⟩
theorem solution_original (z u v : ℝ) (hz : z ≠ 0) :
    flux z u v = (1-selector z)*z*v + selector z*z*u := by
  rw [solution_donor]
  unfold selector
  split_ifs with h
  · rw [abs_of_nonneg h,div_self hz]; ring
  · rw [abs_of_neg (not_le.mp h),div_neg_eq_neg_div,div_self hz]; ring
theorem solution_mass (b l i q g f : ℝ) :
    (i+g+f+q)+(b-g)+(l-f) = i+b+l+q := by ring
theorem solution_dissipation (x y z a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x*(a*(y-x)+b*(z-x))-y*a*(y-x)-z*b*(z-x) ≤ 0 := by
  nlinarith [mul_nonneg ha (sq_nonneg (x-y)), mul_nonneg hb (sq_nonneg (x-z))]

end BioProblems.Proofs.LymphTransferBalance
