import BioProblems.Statements.CollectiveMigrationMemory
open BioProblems.Statements.CollectiveMigrationMemory

namespace BioProblems.Proofs.CollectiveMigrationMemory

/- PMC5460121, (1)–(4b), confluent migration and treatment comparisons
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5460121.1/PMC5460121.1.xml -/

theorem solution_force_minimum (z : ℝ) :
    -1/2 ≤ pairResponse z ∧ (pairResponse z = -1/2 ↔ z = 1/2) := by
  unfold pairResponse
  constructor
  · nlinarith [sq_nonneg (z-1/2)]
  constructor
  · intro h
    have he : (z-1/2)^2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · intro h
    rw [h]
    norm_num

theorem solution_pair_sum {n : ℕ} (F : Fin n → Fin n → ℝ)
    (ha : ∀ i j, F i j = - F j i) : (∑ i, ∑ j, F i j) = 0 := by
  have h : (∑ i, ∑ j, F i j) = -(∑ i, ∑ j, F i j) := by
    calc
      _ = ∑ i, ∑ j, - F j i := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_congr rfl (fun j _ => ha i j)
      _ = _ := by simp only [Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  linarith

theorem solution_memory_boundary (t k m : ℝ) :
    (1+t*k)^2-4*t*k*(1+m) < 0 ↔ (1-t*k)^2 < 4*m*t*k := by
  constructor <;> intro h <;> linarith

theorem solution_compressed_acceleration (F z a A τ : ℝ)
    (hf : 0 < F) (hz : 1 < z) (ht : 0 < τ) :
    0 < (F*pairResponse z)*(A/τ-4*a*F*z*(2*z-1)) ↔
    4*a*F*z*(2*z-1)*τ < A := by
  have hp : 0 < F*pairResponse z := mul_pos hf (by unfold pairResponse; nlinarith)
  rw [mul_pos_iff_of_pos_left hp, sub_pos, lt_div_iff₀ ht]

theorem solution_attractive_acceleration (a F z : ℝ) (ha : 0 < a) (hf : 0 < F)
    (hz : 0 < z) (h : z < 1/2) :
    0 < (-F*pairResponse z)*(4*a*F*z*(1-2*z)) := by
  have hn : pairResponse z < 0 := by
    unfold pairResponse
    nlinarith [mul_pos hz (show 0 < 1-z by linarith)]
  exact mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos hf) hn)
    (mul_pos (by positivity) (by linarith))

end BioProblems.Proofs.CollectiveMigrationMemory
