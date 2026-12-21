import BioProblems.Statements.ColonTreeTail
open BioProblems.Statements.ColonTreeTail

namespace BioProblems.Proofs.ColonTreeTail

/- PMC3145618 · Methods, Hypergeometric tests, pgen.1002192.e013 and lineage reconstruction · https://pmc.ncbi.nlm.nih.gov/articles/PMC3145618/ -/
open Finset
theorem solution_normalization (s b n : ℕ) :
    tail s b n 0 = (s+b).choose n := by
  simp [tail,Nat.add_choose_eq]

theorem solution_order (s b n x y : ℕ) (h : x ≤ y) :
    tail s b n y ≤ tail s b n x := by
  unfold tail
  apply sum_le_sum
  intro ij _
  split_ifs with h1 h2 h3
  · exact le_rfl
  · exact False.elim (h2 (le_trans h h1))
  · exact Nat.zero_le _
  · exact le_rfl

theorem solution_range (s b n x : ℕ) :
    tail s b n x ≤ (s+b).choose n := by
  rw [← solution_normalization]
  exact solution_order s b n 0 x (Nat.zero_le x)

theorem solution_recurrence (s b n x : ℕ) :
    tail s b n x = tail s b n (x+1) +
    ∑ ij ∈ antidiagonal n, if x = ij.1 then s.choose ij.1 * b.choose ij.2 else 0 := by
  unfold tail
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro ij _
  split_ifs <;> omega

theorem solution_printed_counter :
    Nat.choose 2 3 * Nat.choose 3 (2-2) = 0 ∧ Nat.choose 5 2 = 10 ∧
    tail 2 3 3 2 = 3 ∧ Nat.choose 5 3 = 10 := by decide

end BioProblems.Proofs.ColonTreeTail
