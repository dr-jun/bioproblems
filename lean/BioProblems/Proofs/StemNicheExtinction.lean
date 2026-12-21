import BioProblems.Statements.StemNicheExtinction
open BioProblems.Statements.StemNicheExtinction

namespace BioProblems.Proofs.StemNicheExtinction

/- PMC11829763, Supplement Eqs. S18 and S21–S26, stochastic implementation of vSL · https://doi.org/10.1242/dev.202796 -/
theorem solution_lyapunov (s l N a b c : ℝ) (hn : 0 < N) :
    drift s l (1-s/N) a b c ≤ N/4-2*c*l*(l-1) := by
  unfold drift
  field_simp
  nlinarith [sq_nonneg (2*s-N)]

theorem solution_pair_drift (s l N a b c : ℝ) (hn : 0 < N)
    (hl : N/4 + 1 ≤ 2*c*l*(l-1)) :
    drift s l (1-s/N) a b c ≤ -1 := by
  linarith [solution_lyapunov s l N a b c hn]

theorem solution_S18_refutation : 1 < (2:ℝ)*(3/4) := by norm_num

theorem solution_S18_corrected (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1) :
    HasSum (fun n : ℕ => (1-q)^n*q) 1 := by
  have h : ‖1-q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have hs := (hasSum_geometric_of_norm_lt_one h).mul_right q
  simpa [inv_mul_cancel₀ hq.ne'] using hs

end BioProblems.Proofs.StemNicheExtinction
