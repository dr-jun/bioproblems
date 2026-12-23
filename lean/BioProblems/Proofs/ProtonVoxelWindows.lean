import BioProblems.Statements.ProtonVoxelWindows
open BioProblems.Statements.ProtonVoxelWindows

namespace BioProblems.Proofs.ProtonVoxelWindows

/- PMC11515894 · Section 2.2 dose rate definitions and Figures 5–7 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11515894/ -/
theorem solution_dual (D : ℕ → ℝ) (hd : Monotone D) (k j : ℕ) (m q : ℝ)
    (upper : ∀ i, incrementD D i k ≤ m)
    (peak : ∃ i, incrementD D i k = m)
    (first : ∀ i a, q ≤ incrementD D i a → j ≤ a)
    (hit : ∃ i, q ≤ incrementD D i j) :
    q ≤ m ↔ j ≤ k := by
  constructor
  · obtain ⟨i,hi⟩ := peak
    exact fun h => first i k (h.trans_eq hi.symm)
  · obtain ⟨i,hi⟩ := hit
    intro h
    exact hi.trans ((sub_le_sub (hd (Nat.add_le_add_left h i)) (le_refl (D i))).trans (upper i))

theorem solution_double (D : ℕ → ℝ) (k : ℕ) (m : ℝ)
    (upper : ∀ i, incrementD D i k ≤ m) (i : ℕ) :
    incrementD D i (k+k) ≤ 2*m := by
  unfold incrementD at *
  rw [← Nat.add_assoc]
  linarith [upper i,upper (i+k)]

theorem solution_reversal :
    max ((1:ℝ)+0) (0+1)/2 < (1+0+1)/3 := by norm_num

theorem solution_effective (a b d u t : ℝ) (ht : 0 < t) :
    ((b-a)/t = (d-u-a)/t ↔ b=d-u) ∧
    ((b-a)/t < (d-u-a)/t ↔ b<d-u) := by
  rw [div_left_inj' ht.ne',div_lt_div_iff_of_pos_right ht]
  simp

theorem solution_threshold {n : ℕ} (a : Fin n → ℝ) (p q : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hp : p ≤ q) :
    (∑ i, if q ≤ a i then a i else 0) ≤ ∑ i, if p ≤ a i then a i else 0 := by
  apply Finset.sum_le_sum
  intro i _
  by_cases h : q ≤ a i
  · simp [h,hp.trans h]
  · simp only [if_neg h]
    split
    · exact ha i
    · exact le_rfl

theorem solution_achieved (q t u : ℝ) (hq : 0 < q) (ht : 0 < t) (hu : 0 < u) :
    q/t ≤ q/u ↔ u ≤ t := by
  rw [div_le_div_iff₀ ht hu,mul_le_mul_iff_right₀ hq]

end BioProblems.Proofs.ProtonVoxelWindows
