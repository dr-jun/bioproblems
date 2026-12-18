import BioProblems.Statements.CombinationControlEndpoints

open BioProblems.Statements.CombinationControlEndpoints

/- Eqs. (2a)–(2e), Optimal Control, all three K objectives and immune average L
   https://arxiv.org/src/2101.12120 -/
namespace BioProblems.Proofs.CombinationControlEndpoints
noncomputable section

theorem solution_no_cure (n v : ℝ) (hn : 0 < n) : 0 < terminal n v :=
 mul_pos hn (Real.exp_pos _)

theorem solution_feasible (n v : ℝ) : terminal n v = 0 ↔ n = 0 := by
 simp [terminal, Real.exp_ne_zero]

theorem solution_box (u c : ℝ) (h : 0 ≤ u) (k : u ≤ 1) :
 c * (if c < 0 then 1 else 0) ≤ c*u := by
 split
 · next hneg => exact mul_le_mul_of_nonpos_left k hneg.le
 · next hpos => exact mul_le_mul_of_nonneg_left h (le_of_not_gt hpos)

theorem solution_endpoint : (∀ u : ℝ, 0 ≤ u → (1:ℝ)*0 ≤ 1*u) ∧ (1:ℝ) ≠ 0 := by
 simp

end
end BioProblems.Proofs.CombinationControlEndpoints
