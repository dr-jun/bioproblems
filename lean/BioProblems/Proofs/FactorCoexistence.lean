import BioProblems.Statements.FactorCoexistence
open BioProblems.Statements.FactorCoexistence

namespace BioProblems.Proofs.FactorCoexistence

/- PMC3901545 · Public goods game, spatial updates, gradient of selection, Figs. 1–10 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3901545/ -/
theorem solution_weight_error :
    printed 4 2 3 0 + printed 4 2 3 1 + printed 4 2 3 2 = 8 ∧
    ways 4 2 3 0 + ways 4 2 3 1 + ways 4 2 3 2 = 3 := by decide

theorem solution_normalization (Z i n : ℕ) (h : i < Z) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n-1), Nat.choose i p.1 * Nat.choose (Z-i-1) p.2 =
    Nat.choose (Z-1) (n-1) := by
  rw [← Nat.add_choose_eq, show i+(Z-i-1)=Z-1 by omega]

theorem solution_crossing (x : ℝ) : grad x = 2/7*(x-1/4)*(3/4-x) := by
  unfold grad
  ring

theorem solution_stable (x : ℝ) (h : 1/4 < x) (hne : x ≠ 3/4) :
    (x-3/4)*grad x < 0 := by
  rw [solution_crossing]
  have hp : 0 < 2/7*(x-1/4)*(x-3/4)^2 :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr h)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  linarith

theorem solution_update_error : ((0:ℝ)-1)/2 < 0 ∧ max 0 (((0:ℝ)-1)/2)=0 := by
  norm_num

theorem solution_update (x y M : ℝ) (h : 0<M) (hb : y-x ≤ M) :
    max 0 ((y-x)/M) ∈ Set.Icc (0:ℝ) 1 ∧ (max 0 ((y-x)/M) = 0 ↔ y ≤ x) := by
  refine ⟨⟨le_max_left _ _,max_le (by norm_num) ((div_le_iff₀ h).2 (by simpa using hb))⟩,?_⟩
  rw [max_eq_left_iff, div_le_iff₀ h, zero_mul, sub_nonpos]

end BioProblems.Proofs.FactorCoexistence
