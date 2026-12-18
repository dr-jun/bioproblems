import BioProblems.Statements.AngiogenesisMitosisGap

open BioProblems.Statements.AngiogenesisMitosisGap

/- system, initial, GB, GB-1, LT and the χ=0 corollary
   https://arxiv.org/src/2106.11525 -/
namespace BioProblems.Proofs.AngiogenesisMitosisGap
noncomputable section

theorem solution_first (t : ℝ) : HasDerivAt growth (growth t) t := Real.hasDerivAt_exp t
theorem solution_second (t : ℝ) : HasDerivAt response (growth t-response t) t := by
  unfold response growth
  convert ((Real.hasDerivAt_exp t).add (Real.hasDerivAt_exp (-t) |>.comp t (hasDerivAt_id' t).neg)).div_const 2 using 1 <;> first | rfl | (simp; ring)
theorem solution_unbounded (M : ℝ) (h : 0 ≤ M) : ∃ t > 0, M < growth t := by
  exact ⟨M+1, by linarith, by unfold growth; linarith [Real.add_one_le_exp (M+1)]⟩
theorem solution_loss (a b x : ℝ) (hb : 0 < b) (h : a/b < x) (hx : 0 < x) :
    x*(a-b*x) < 0 := by
  rw [mul_comm b]; exact mul_neg_of_pos_of_neg hx (sub_neg.mpr ((div_lt_iff₀ hb).mp h))

end
end BioProblems.Proofs.AngiogenesisMitosisGap
