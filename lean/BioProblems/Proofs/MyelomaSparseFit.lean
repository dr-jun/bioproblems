import BioProblems.Statements.MyelomaSparseFit
open BioProblems.Statements.MyelomaSparseFit

namespace BioProblems.Proofs.MyelomaSparseFit

/- PMC4539608 · Model optimization, Eqs. (1)–(3) and interaction graphs · https://pmc.ncbi.nlm.nih.gov/articles/PMC4539608/ -/
theorem solution_and (z y n : ℕ) (hy : y ≤ 1) (hz : z ≤ n)
    (h : y*n ≤ z) (k : 1-y ≤ n-z) : y=1 ↔ z=n := by
  constructor
  · intro a
    rw [a, one_mul] at h
    exact le_antisymm hz h
  · omega
theorem solution_gap (a c y z n b : ℝ) (hc : a+1 ≤ c) (hy : 0 ≤ y) (hz : z ≤ n)
    (hb : b < 0) (hw : -1 < b*n) : score a y b < score c z b := by
  unfold score
  linarith [mul_nonpos_of_nonpos_of_nonneg hb.le hy, mul_le_mul_of_nonpos_left hz hb.le]
theorem solution_tie (a y z b : ℝ) (hb : b < 0) (h : y < z) : score a z b < score a y b :=
  add_lt_add_right (mul_lt_mul_of_neg_left h hb) a
theorem solution_boundary (n : ℝ) (hn : 0 < n) : score 0 0 (-1/n)=score 1 n (-1/n) := by
  unfold score
  field_simp
  ring
theorem solution_reversal : (1:ℤ) < 2 ∧ (0-1:ℤ)^2+(0-1)^2 < (-1-1:ℤ)^2+(1-1)^2 := by norm_num

end BioProblems.Proofs.MyelomaSparseFit
