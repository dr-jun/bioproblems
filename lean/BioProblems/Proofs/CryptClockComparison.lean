import BioProblems.Statements.CryptClockComparison
open BioProblems.Statements.CryptClockComparison

namespace BioProblems.Proofs.CryptClockComparison

/- PMC5330541, Eq. 13, Table 3 and Figs. 5–7, crypt clonal comparison · https://doi.org/10.1371/journal.pcbi.1005387 -/
theorem solution_threshold (n : ℕ) (a w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (r s : ℝ) (h : r ≤ s) : clock n a w s ≤ clock n a w r := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hs : s ≤ a i
  · simp [hs,h.trans hs]
  · simp only [if_neg hs]
    split
    · exact hw i
    · exact le_rfl

theorem solution_all_truncated_clocks (x y lo : ℝ) :
    (∀ g : ℝ, lo ≤ g → g ≤ y → g ≤ x) ↔ (y < lo ∨ y ≤ x) := by
  constructor
  · intro h
    by_cases k : y < lo
    · exact Or.inl k
    exact Or.inr (h y (le_of_not_gt k) le_rfl)
  · rintro (h|h) g h₁ h₂ <;> linarith

theorem solution_clone_loss (S T : Finset ℕ) (h : T ⊆ S) :
    (S \ T).card + T.card = S.card := by
  rw [Finset.card_sdiff_of_subset h, Nat.sub_add_cancel (Finset.card_le_card h)]

end BioProblems.Proofs.CryptClockComparison
