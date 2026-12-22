import BioProblems.Statements.PathReversalCost
open BioProblems.Statements.PathReversalCost

namespace BioProblems.Proofs.PathReversalCost

/- 2504.08096 · Computational Reconstruction of Action, Fig entropy_production, trajectory loss derivation · https://arxiv.org/src/2504.08096 -/
theorem solution_gap (q p : ℝ) :
    ce q p - ce p p = (p-q)*(Real.log p-Real.log (1-p)) := by
  unfold ce cost; ring
theorem solution_wrong_average : ce (1/2) (3/4) > ce (3/4) (3/4) := by
  have h := Real.log_lt_log (by norm_num : (0:ℝ) < 1-3/4) (by norm_num : (1:ℝ)-3/4 < 3/4)
  linarith [solution_gap (1/2) (3/4)]
theorem solution_pair (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ p*Real.log (p/q) + q*Real.log (q/p) := by
  rw [Real.log_div hp.ne' hq.ne',Real.log_div hq.ne' hp.ne']
  rcases le_total p q with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hp h))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.log_le_log hq h))]
theorem solution_restricted : (1:ℝ)/4 * Real.log ((1/4)/(3/4)) < 0 := by
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
theorem solution_pairs {ι : Type} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 < p i)
    (r : ι ≃ ι) (hr : ∀ i, r (r i) = i) :
    0 ≤ ∑ i, p i * Real.log (p i / p (r i)) := by
  let f := fun i => p i * Real.log (p i / p (r i))
  have h : 0 ≤ ∑ i, (f i + f (r i)) := by
    apply Finset.sum_nonneg
    intro i _
    dsimp [f]
    rw [hr]
    exact solution_pair _ _ (hp i) (hp (r i))
  rw [Finset.sum_add_distrib, Equiv.sum_comp r f] at h
  change 0 ≤ ∑ i, f i
  linarith

end BioProblems.Proofs.PathReversalCost
