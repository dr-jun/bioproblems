import BioProblems.Statements.ColonBasinPriority
open BioProblems.Statements.ColonBasinPriority

namespace BioProblems.Proofs.ColonBasinPriority

/- PMC5072344 · Genetic algorithm, Fitness formula and attractor basins · https://pmc.ncbi.nlm.nih.gov/articles/PMC5072344/ -/
theorem solution_threshold (n k j b : ℝ) (hb : b < 1) (hj : j < n) :
    fitness n j b < fitness n k 1 ↔ b^3 < 2*(n-k)^2/(n-j)^2 := by
  have h := sub_pos.mpr hj
  rw [lt_div_iff₀ (by positivity)]
  simp [fitness,hb.ne]
  rw [mul_comm 2]

theorem solution_domination (n k j b : ℝ) (hb : b < 1) (hj : j < n)
    (h : (n-j)^2 ≤ 2*(n-k)^2) : fitness n j b < fitness n k 1 := by
  apply (solution_threshold _ _ _ _ hb hj).2
  have hp := sub_pos.mpr hj
  refine lt_of_lt_of_le (b:=1) ?_ ?_
  nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < b^2+b+1 by nlinarith [sq_nonneg (b+1/2)])]

  rw [le_div_iff₀ (by positivity),one_mul]
  exact h

theorem solution_fewer (n i j b : ℝ) (h : i < j) (hj : j ≤ n) (hb : 0 < b) :
    fitness n j b < fitness n i b := by
  have ht : (n-j)^2 < (n-i)^2 := by nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 2*n-i-j by linarith)]
  unfold fitness
  apply mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht (by positivity))
  split <;> norm_num

theorem solution_reversal :
    fitness 5 4 1 < fitness 5 1 (3/4) ∧ fitness 5 5 1 = 0 ∧
    fitness 4 3 1 = fitness 4 0 (1/2) := by norm_num [fitness]

end BioProblems.Proofs.ColonBasinPriority
