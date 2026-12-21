import BioProblems.Statements.InvasionDecay
open BioProblems.Statements.InvasionDecay

namespace BioProblems.Proofs.InvasionDecay

/- TI-model, Reg-initial, bdd-sol., main theorem R5, exp-convergence-u-z and Section 4
   https://arxiv.org/src/1604.03898 -/

theorem solution_modes (lam m : ℝ) (hl : 0 < lam) (hm : 0 < m) :
    0 < invasionRate lam m ∧ invasionRate lam m < m/2 ∧
    invasionRate lam m/2 < lam ∧ min 1 (invasionRate lam m/2) =
      min 1 (min (lam/2) (m/6)) := by
  unfold invasionRate
  have h := min_le_left lam (m/3)
  have g := min_le_right lam (m/3)
  refine ⟨lt_min hl (by positivity),by linarith,by linarith,?_⟩
  rcases le_total lam (m/3) with ha | ha
  · rw [min_eq_left ha, min_eq_left (show lam/2 ≤ m/6 by linarith)]
  · rw [min_eq_right ha, min_eq_right (show m/6 ≤ lam/2 by linarith)]
    ring_nf

theorem solution_enzyme (m z t : ℝ) :
    HasDerivAt (zeroMode m z) (m - zeroMode m z t) t := by
  unfold zeroMode
  rw [show m - (m+(z-m)*Real.exp (-t)) = 0 + (z-m)*(Real.exp (-t)*(-1)) by ring]
  exact (hasDerivAt_const t m).add (((hasDerivAt_id' t).neg.exp).const_mul (z-m))

theorem solution_initial_dependence (m A : ℝ) (hm : 0 < m) (ha : 0 < A) :
    ∃ z : ℝ, 0 < z ∧ A < |zeroMode m z 0 - m| := by
  refine ⟨m+A+1,by positivity,?_⟩
  simp only [zeroMode, neg_zero, Real.exp_zero, mul_one]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

theorem solution_corrected (m z t : ℝ) :
    |zeroMode m z t - m| = |z-m| * Real.exp (-t) := by
  simp [zeroMode, abs_mul, abs_of_pos (Real.exp_pos (-t))]

end BioProblems.Proofs.InvasionDecay
