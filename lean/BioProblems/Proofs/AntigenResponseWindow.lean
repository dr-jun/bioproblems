import BioProblems.Statements.AntigenResponseWindow
open BioProblems.Statements.AntigenResponseWindow

namespace BioProblems.Proofs.AntigenResponseWindow

/- PMC8616073 · Eqs. (5)–(8), §§2.1–2.2, Figs. 1 and 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8616073/ -/
theorem solution_ceiling (x k r : ℝ) (hk : 0 < k) (hr : 1 < r) :
    signal (x*r) k - signal x k ≤ (r-1)/(r+1) ∧
    (signal (x*r) k - signal x k = (r-1)/(r+1) ↔ k^2 = r*x^2) := by
  have hr0 : 0 < r := by linarith
  have h1 : 0 < r-1 := by linarith
  have h2 : 0 < (r+1)*(k^2+r^2*x^2)*(k^2+x^2) := by positivity
  have eq : (r-1)/(r+1)-(signal (x*r) k-signal x k) =
      (r-1)*(k^2-r*x^2)^2/((r+1)*(k^2+r^2*x^2)*(k^2+x^2)) := by
    unfold signal; field_simp; ring
  constructor
  · apply sub_nonneg.mp
    rw [eq]; positivity
  · rw [eq_comm,← sub_eq_zero,eq,div_eq_zero_iff]
    simp [h2.ne',mul_eq_zero,h1.ne',sub_eq_zero]
theorem solution_projection (a d y x z : ℝ) :
    x*(a*(d-y)*x) + z*(a*(d-y)*z) = a*(d-y)*(x^2+z^2) := by ring
theorem solution_learning (a d y n : ℝ) (ha : 0 < a) (hn : 0 < n) :
    0 < a*(d-y)*n ↔ y < d := by
  rw [mul_pos_iff_of_pos_right hn,mul_pos_iff_of_pos_left ha,sub_pos]

end BioProblems.Proofs.AntigenResponseWindow
