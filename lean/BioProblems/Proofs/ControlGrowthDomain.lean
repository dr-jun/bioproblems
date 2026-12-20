import BioProblems.Statements.ControlGrowthDomain
open BioProblems.Statements.ControlGrowthDomain

/- C1–C4, definition of U, foc:first, hinreichend and THM:SECOND:SUFF, displayed domain of the conclusion.
   https://arxiv.org/src/2009.07574 -/
namespace BioProblems.Proofs.ControlGrowthDomain
noncomputable section

theorem solution_box (x y : ℝ) (h : Box x y) :
    0 ≤ 1*(x-1)+0*(y-0) ∧
    cost 1 0 + ((x-1)^2+y^2)/2 ≤ cost x y := by
  unfold cost
  constructor <;> linarith [h.1]

theorem solution_no_unrestricted_growth (r k : ℝ) (hr : 0 < r) (hk : 0 < k) :
    ∃ x : ℝ, 0 < |x-1| ∧ |x-1| < r ∧ ¬ Box x 0 ∧
      cost x 0 < cost 1 0 + k*(x-1)^2 := by
  let t := min (r/2) (1/2)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ r/2 := min_le_left _ _
  have hv : t ≤ 1/2 := min_le_right _ _
  refine ⟨1-t, ?_⟩
  rw [show 1-t-1 = -t by ring, abs_neg, abs_of_pos ht]
  refine ⟨ht, by linarith, fun h => by linarith [h.1], ?_⟩
  unfold cost
  nlinarith [mul_nonneg hk.le (sq_nonneg (-t))]

-- Corrected Taylor argument. x,y are squared norms off/on the strongly
-- active set. M absorbs the cross term by Young's inequality.
theorem solution_feasible_growth (D Q R x y δ M : ℝ)
    (hy : 0 ≤ y) (hd : 0 < δ)
    (hf : (M+δ)*y ≤ D) (hh : δ*x/2 - M*y ≤ Q)
    (hr : -(δ/8)*(x+y) ≤ R) (hm : 0 ≤ M) :
    δ/8*(x+y) ≤ D + Q/2 + R := by
  linarith [mul_nonneg hm hy, mul_nonneg hd.le hy]

end
end BioProblems.Proofs.ControlGrowthDomain
