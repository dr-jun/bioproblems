import BioProblems.Statements.MotileAlignment
open BioProblems.Statements.MotileAlignment

namespace BioProblems.Proofs.MotileAlignment

/- eq:angular_direction_both_pa_noise, eq:globalorderparameterP and eq:meanclustersize · https://arxiv.org/abs/2406.14196 -/
theorem solution_noise (N q u : ℝ) (h : 0<N) :
    orderSecond N q u = (1-q)/N + q*u := by
  unfold orderSecond
  field_simp
  ring
theorem solution_random_counter : orderSecond 2 0 0 = 1/2 ∧ orderSecond 2 0 0 ≠ 0 := by
  norm_num [orderSecond]
theorem solution_random (N u : ℝ) (h : 0<N) : orderSecond N 0 u = 1/N ∧ 0 < orderSecond N 0 u := by
  rw [solution_noise _ _ _ h]
  simp
  positivity
theorem solution_cluster (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (a+b)/2 ≤ (a^2+b^2)/(a+b) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a-b)]

end BioProblems.Proofs.MotileAlignment
