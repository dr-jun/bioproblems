import BioProblems.Statements.BlastocystFateEntropy

noncomputable section
namespace BioProblems.Proofs.BlastocystFateEntropy
open BioProblems.Statements.BlastocystFateEntropy

theorem solution_fibre (p m : ℝ) (hm : 0 < m) :
    liftMass m p = ent p + p * Real.log m := by
  by_cases hp : p = 0
  · simp [hp,liftMass,ent]
  unfold liftMass ent
  rw [Real.log_div hp hm.ne']
  field_simp
  ring

theorem solution_lift_total {ι : Type} (s : Finset ι) (p m : ι → ℝ)
    (hm : ∀ i ∈ s, 0 < m i) :
    ∑ i ∈ s, liftMass (m i) (p i) =
      ∑ i ∈ s, ent (p i) + ∑ i ∈ s, p i * Real.log (m i) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => solution_fibre _ _ (hm i hi)

theorem solution_max_term (q u : ℝ) (hq : 0 ≤ q) (hu : 0 < u) :
    ent q ≤ -q * Real.log u + u - q := by
  rcases hq.eq_or_lt with h | h
  · subst q
    simpa [ent] using hu.le
  have e := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu h)) h.le
  rw [Real.log_div hu.ne' h.ne',mul_sub q,mul_sub q _ 1, mul_div_cancel₀ _ h.ne'] at e
  unfold ent
  linarith

theorem solution_fixed_counts_ambiguous :
    liftMass 2 1 / 2 = Real.log 2 / 2 ∧ 0 < liftMass 2 1 / 2 ∧ ent 1 = 0 := by
  rw [solution_fibre 1 2 (by norm_num)]
  simp only [ent, Real.log_one, mul_zero, zero_add, one_mul]
  exact ⟨trivial,div_pos (Real.log_pos (by norm_num)) (by norm_num),trivial⟩

theorem solution_count_space (n : ℕ) :
    2 * (∑ i ∈ Finset.range (n+1), (i+1)) = (n+1)*(n+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    ring

end BioProblems.Proofs.BlastocystFateEntropy
