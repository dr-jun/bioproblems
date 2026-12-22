import BioProblems.Statements.PassengerRestartScores

noncomputable section
namespace BioProblems.Proofs.PassengerRestartScores
open BioProblems.Statements.PassengerRestartScores

theorem solution_mass (r s : ℝ) (h : s=1) : (1-r)*s+r=1 := by rw [h]; ring
theorem solution_tail (D : ℕ → ℝ) (r : ℝ) (hr : r≤1)
    (h0 : D 0 ≤ 2) (hc : ∀ n, D (n+1) ≤ (1-r)*D n) (n : ℕ) :
    D n ≤ 2*(1-r)^n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    apply (hc n).trans
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hr)]
theorem solution_residual (D e r : ℝ) (hr : 0 < r) (h : D ≤ (1-r)*D + e) :
    D ≤ e/r := by rw [le_div_iff₀ hr]; nlinarith
theorem solution_order (x y a b e : ℝ) (hx : |x-a| ≤ e)
    (hy : |y-b| ≤ e) (h : b + 2*e < a) : y < x := by
  rw [abs_le] at hx hy
  linarith
theorem solution_strict_cut (n : ℕ) :
    (n : ℝ)/100 < 5/100 ↔ n ≤ 4 := by
  rw [div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ)<100)]
  norm_cast
  omega

end BioProblems.Proofs.PassengerRestartScores
