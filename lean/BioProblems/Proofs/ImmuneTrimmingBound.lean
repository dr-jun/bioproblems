import BioProblems.Statements.ImmuneTrimmingBound

noncomputable section
namespace BioProblems.Proofs.ImmuneTrimmingBound
open BioProblems.Statements.ImmuneTrimmingBound

theorem solution_unstopped (U L : ℕ → ℝ) (a b : ℝ) (n : ℕ)
    (hb : 1 < b) (h0 : a * U 0 ≤ L 0)
    (move : ∀ j < n, b * L j ≤ L (j+1)) :
    b^n*(a*U 0) ≤ L n := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (ih (fun j hj => move j (by omega)))
      (by linarith)) (move n (by omega))
theorem solution_stop (U L : ℕ → ℝ) (a b : ℝ) (n : ℕ)
    (hb : 1 < b) (h0 : a*U 0 ≤ L 0) (hu : 0 ≤ U 0)
    (hcap : U n ≤ U 0) (h : 1 ≤ b^n*a)
    (hr : ∀ j < n, L (j+1) < U (j+1) → b * L j ≤ L (j+1)) :
    ∃ j ≤ n, U j ≤ L j := by
  by_contra! hn
  have h1 := solution_unstopped U L a b n hb h0 (fun j hj => hr j hj (hn _ hj))
  rw [← mul_assoc] at h1
  exact (not_lt.mpr ((hcap.trans (by simpa using mul_le_mul_of_nonneg_right h hu)).trans h1))
    (hn n le_rfl)
theorem solution_masking (b : ℝ) :
    err b = 100/51 + 102*(b-50/51)^2 ∧
    (10:ℝ)-10*(50/51) < 50/51 ∧ (50:ℝ)/51 < 2*(50/51) := by
  unfold err
  constructor
  · ring
  · norm_num
theorem solution_count_not_upper : (0:ℕ) < 1 ∧ (10:ℝ)/51 ≤ 2*(50/51) := by norm_num
theorem solution_identifiability (d s e σ : ℝ) (hp : 0 < σ)
    (hl : σ*d ≤ s) (hn : s ≤ 2*e) : d ≤ 2*e/σ := by
  rw [le_div_iff₀ hp, mul_comm]
  exact hl.trans hn

end BioProblems.Proofs.ImmuneTrimmingBound
