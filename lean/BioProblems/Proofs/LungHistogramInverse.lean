import BioProblems.Statements.LungHistogramInverse
open BioProblems.Statements.LungHistogramInverse

namespace BioProblems.Proofs.LungHistogramInverse

/- PMC4761430, Methods §2.2–2.3, Eq. 1 and Fig. 4 · https://doi.org/10.1088/0031-9155/60/17/6719 -/
theorem solution_printed_sign (x : ℝ) :
    HasDerivAt cumulative (-cumulative x) x ∧ -cumulative x ≠ cumulative x := by
  constructor
  · unfold cumulative; simpa only [Pi.neg_apply, mul_neg, mul_one] using ((hasDerivAt_id' x).neg.exp)
  · unfold cumulative
    linarith [Real.exp_pos (-x)]

theorem solution_parts (c d p q : ℝ) :
    (c-d)*q = c*(q-p)+c*p-d*q := by ring

theorem solution_invisible (A : Matrix (Fin 2) (Fin 4) ℝ) (p h : Fin 4 → ℝ)
    (hz : A.mulVec h = 0) (hn : h ≠ 0) :
    A.mulVec (p+h) = A.mulVec p ∧ p+h ≠ p := by
  rw [Matrix.mulVec_add, hz, add_zero]
  exact ⟨rfl, fun he => hn (add_left_cancel (he.trans (add_zero p).symm))⟩

end BioProblems.Proofs.LungHistogramInverse
