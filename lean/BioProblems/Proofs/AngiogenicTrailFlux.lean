import BioProblems.Statements.AngiogenicTrailFlux
open BioProblems.Statements.AngiogenicTrailFlux

namespace BioProblems.Proofs.AngiogenicTrailFlux

/- PMC7900093 · Eqs. (1)–(7), no-flux conditions and asymptotic comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC7900093/ -/
theorem solution_cancel (n e a b m f g : ℝ) :
    tip n e a b m f g + trail n a m f = (1-b*e)*(f+m*n)+g*n := by
  unfold tip trail
  ring

theorem solution_match (n e a b m f g : ℝ) :
    tip n e a b m f g = snail n e a b m f g ↔ f = 0 ∨ a*n+b*e = 0 := by
  rw [← sub_eq_zero, ← mul_eq_zero]
  have he : tip n e a b m f g - snail n e a b m f g = -(f*(a*n+b*e)) := by
    unfold tip snail
    ring
  rw [he, neg_eq_zero]

theorem solution_stagnant (n m k : ℝ) (hn : 0 < n) (hm : 0 < m) :
    k*|(0 : ℝ)| < trail n 0 m 0 := by
  simpa [trail] using mul_pos hm hn

theorem solution_absolute_gap (k d v w m : ℝ) (hk : 0 < k) (hv : 0 ≤ v)
    (he : k*v = m) : |k*|v-d*w| - m| ≤ k*|d*w| := by
  rw [← he, ← mul_sub, abs_mul, abs_of_pos hk]
  apply mul_le_mul_of_nonneg_left _ hk.le
  have h := abs_abs_sub_abs_le (v-d*w) v
  simpa [abs_of_nonneg hv] using h

theorem solution_table_mismatch :
    |(1 : ℝ)-2| = 1 ∧ |(2 : ℝ)*1-2| = 0 := by norm_num

theorem solution_restore (d q r : ℝ) :
    |d*q-r| = |q-r| ↔ (d-1)*q = 0 ∨ (d+1)*q = 2*r := by
  rw [abs_eq_abs]
  constructor
  · rintro (h|h)
    · left; linarith
    · right; linarith
  · rintro (h|h)
    · left; linarith
    · right; linarith

end BioProblems.Proofs.AngiogenicTrailFlux
