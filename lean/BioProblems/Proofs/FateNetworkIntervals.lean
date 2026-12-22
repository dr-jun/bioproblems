import BioProblems.Statements.FateNetworkIntervals
open BioProblems.Statements.FateNetworkIntervals

namespace BioProblems.Proofs.FateNetworkIntervals

/- PMC12364581, theorem 2.1, steady-state prevalence and §4.5, (4.11) and T3–T6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12364581/ -/
theorem solution_interval (u v w z : Set ℕ) :
    monoSquare u v w z ↔ v ∈ Set.Icc z u ∧ w ∈ Set.Icc z u := by
  simp only [Set.mem_Icc]
  unfold monoSquare
  tauto

theorem solution_square_count (I : Finset ℕ) :
    (I ×ˢ I).card = I.card^2 := by rw [Finset.card_product, pow_two]

theorem solution_potential (M x : ℤ) (hx : x = 1 ∨ x = -1)
    (hf : x * (x-M) < 0) : (M-2*x)^2 < M^2 := by
  rcases hx with rfl | rfl <;> nlinarith

theorem solution_tie (M x : ℤ) (hx : x = 1 ∨ x = -1)
    (hm : -1 ≤ M ∧ M ≤ 1) : 0 ≤ x * (x-M) := by
  rcases hx with rfl | rfl <;> nlinarith

theorem solution_unbalanced (M : ℤ) :
    (M > 1 → 1-M < 0) ∧ (M < -1 → -1-M > 0) := by omega

theorem solution_T3_printed : (3:ℕ)*3*3 ≠ 45 ∧ (3:ℕ)^3 ≠ 1 := by decide
theorem solution_T3_corrected : (5:ℕ)*3^2 = 45 ∧ (3:ℕ)^2*5 = 45 ∧ (1:ℕ)^3=1 := by decide

theorem solution_tied_rival (n : ℝ) (hn : 3 ≤ n) :
    -(n-2)+(n-2) = 0 ∧ -(n-2)+(n-4) < 0 ∧ 0 ≤ n-3 := by
  constructor
  · ring
  constructor <;> linarith

/- m counts high rivals. Low A contributes +1, high A contributes -w. -/
theorem solution_rival_fields (n m w : ℤ) (hm : 1 ≤ m) (hw : n-2 < w) :
    -w-(2*m-n) < 0 ∧ -w-(2*m-n+2) < 0 := by omega

theorem solution_even_threshold (a m : ℤ) :
    (m ≤ a → 0 < 2+(2*a-1)-2*m ∧ 2*a-1-2*m < 2*(a-m)) ∧
    (a < m → 2*a+1-2*m < 0) ∧
    (1+(2*a-1)-2*a = 0 ∧ 2*a+1-2*a ≥ 0 ∧ 2*a-1-2*a ≤ 0) := by omega

theorem solution_odd_threshold (a m : ℤ) :
    (m ≤ a+1 → 0 < 3+2*a-2*m) ∧
    (a+1 < m → 2*a+2-2*m < 0) ∧
    (2+2*a-2*(a+1)=0 ∧ 2*a+2-2*(a+1) ≥ 0 ∧ 2*a-2*(a+1) ≤ 0) := by omega

theorem solution_T4_counter (m : ℤ) (hm : 0 ≤ m) (ht : m ≤ 3) :
    (m=3 → 5-2*m < 0) ∧ (m ≤ 2 → 2+3-2*m > 0) ∧
    (m ≥ 1 → -3-(2*m-4) < 0) ∧ (m ≥ 2 → 3-2*m < 0) := by omega

end BioProblems.Proofs.FateNetworkIntervals
