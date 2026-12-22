import BioProblems.Statements.EpidermalWindowCovariance
open BioProblems.Statements.EpidermalWindowCovariance

namespace BioProblems.Proofs.EpidermalWindowCovariance

/- PMC6214709 · Fig. 2B–C, STAR Methods, variance correction for overlapping windows · https://pmc.ncbi.nlm.nih.gov/articles/PMC6214709/ -/
theorem solution_pairwise (n v c : ℝ) (hn : 1 < n) :
    centered n v c = (n-1)*(v-c)/n := by
  have hp : 0 < n := by linarith
  unfold centered
  field_simp
  ring

theorem solution_valid_iff (n v c r : ℝ) (hn : 1 < n) (hr : r < 1) :
    adjust n v c r = v ↔ c = v*r := by
  have hp : 0 < n := by linarith
  have hm : 0 < n-1 := by linarith
  have hs : 0 < 1-r := by linarith
  unfold adjust
  rw [solution_pairwise _ _ _ hn, div_eq_iff hs.ne']
  have he : n/(n-1)*((n-1)*(v-c)/n)=v-c := by field_simp
  rw [he]
  constructor <;> intro h <;> nlinarith

theorem solution_shared (n v c d : ℝ) (hn : 1 < n) :
    centered n (v+d) (c+d) = centered n v c := by
  rw [solution_pairwise _ _ _ hn,solution_pairwise _ _ _ hn]
  ring

theorem solution_perfect (n v : ℝ) (hn : 1 < n) : centered n v v = 0 := by
  rw [solution_pairwise _ _ _ hn]
  ring

theorem solution_divisor (v : ℝ) :
    centered 4096 v 0 = (4095/4096)*v := by unfold centered; ring

end BioProblems.Proofs.EpidermalWindowCovariance
