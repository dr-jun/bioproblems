import BioProblems.Statements.SarcomaThresholdDose

open BioProblems.Statements.SarcomaThresholdDose

/- 2512.21620 · Radiation treatment theorem (thm:rt) and threshold proof.
   Machine-checked component of TrackBEight §3. Scope and analytic arguments there. -/
namespace BioProblems.Proofs.SarcomaThresholdDose
noncomputable section

theorem solution_gap (w u p cap : ℝ) (hu : isBox u cap) :
    0 ≤ dualGap w u p cap := by
  unfold dualGap
  rcases le_total (w-p) 0 with h|h
  · rw [max_eq_right h]
    nlinarith [hu.1]
  · rw [max_eq_left h]
    nlinarith [hu.2]

theorem solution_equality (w u p cap : ℝ) :
    dualGap w u p cap = 0 ↔ (p < w → u = cap) ∧ (w < p → u = 0) := by
  unfold dualGap
  rcases lt_trichotomy w p with h|h|h
  · rw [max_eq_right (by linarith : w-p ≤ 0)]
    simp [h, not_lt.mpr h.le, sub_ne_zero.mpr h.ne]
  · subst p
    simp
  · rw [max_eq_left (by linarith : 0 ≤ w-p)]
    rw [← mul_sub]
    simp [h, not_lt.mpr h.le, sub_ne_zero.mpr h.ne', sub_eq_zero, eq_comm]

theorem solution_budget_bound (cost budget gain bound p : ℝ)
    (hp : 0 ≤ p) (hc : cost ≤ budget) (hg : gain-p*cost ≤ bound) :
    gain ≤ bound+p*budget := by nlinarith

theorem solution_tie_witness :
    isBox (1/2) 1 ∧ dualGap 1 (1/2) 1 1 = 0 ∧ (1/2:ℝ) ≠ 0 ∧ (1/2:ℝ) ≠ 1 := by
  norm_num [isBox, dualGap]

theorem solution_terminal_order (V a b : ℝ) (hv : 0 < V) :
    V*Real.exp (-a) ≤ V*Real.exp (-b) ↔ b ≤ a := by
  rw [mul_le_mul_iff_right₀ hv, Real.exp_le_exp, neg_le_neg_iff]

end
end BioProblems.Proofs.SarcomaThresholdDose
