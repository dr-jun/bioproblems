import BioProblems.Statements.MutationClockAudit
open BioProblems.Statements.MutationClockAudit

namespace BioProblems.Proofs.MutationClockAudit

/- PMC10266611, (1)–(20), low-dose comparison
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10266611.1/PMC10266611.1.xml -/

theorem solution_sum (x y : ℝ) : HasSum (weights x y) (Real.exp (x-y)) := by
  rw [sub_eq_add_neg, Real.exp_add]
  have h : HasSum (fun k : ℕ => x^k / k.factorial) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  exact h.mul_right (Real.exp (-y))

theorem solution_normalization (x y : ℝ) : HasSum (weights x y) 1 ↔ x = y := by
  constructor
  · intro h
    exact sub_eq_zero.mp ((Real.exp_eq_one_iff _).mp ((solution_sum x y).unique h))
  · rintro rfl
    simpa using solution_sum x x

theorem solution_mismatch : ¬ HasSum (weights 1 2) 1 := by
  rw [solution_normalization]
  norm_num

theorem solution_omitted_index :
    ∃ w : Fin 2 → Fin 2 → ℝ, (∀ i j, w i j ≥ 0) ∧
      (∑ i, (i.val:ℝ) * w i 0) = 0 ∧ (∑ i, ∑ j, (i.val:ℝ) * w i j) = 1 := by
  refine ⟨fun i j => if i = 1 ∧ j = 1 then 1 else 0, ?_, ?_, ?_⟩
  · intro i j
    dsimp only
    split <;> norm_num
  · simp
  · norm_num [Fin.sum_univ_two]

theorem solution_both_indices {I J : Type} [Fintype I] [Fintype J]
    (w : I → J → ℝ) (f : I → ℝ) (g : J → ℝ) :
    (∑ i, ∑ j, (f i + g j) * w i j) =
      (∑ i, f i * ∑ j, w i j) + ∑ j, g j * ∑ i, w i j := by
  simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => g j * w i j)]

theorem solution_sensitivity (n : ℕ) (x : ℝ) :
    HasDerivAt (tailRisk n) (Real.exp (-x) * (x^n / n.factorial)) x := by
  have hd : HasDerivAt (fun a : ℝ => Real.exp (-a)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id' x).neg.exp
  induction n with
  | zero =>
    have h : tailRisk 0 = fun t => 1-Real.exp (-t) := by funext t; simp [tailRisk]
    rw [h]
    simpa using hd.const_sub (1:ℝ)
  | succ n ih =>
    have h : tailRisk (n+1) = fun t => tailRisk n t -
        Real.exp (-t) * (t^(n+1) / (n+1).factorial) := by
      funext t
      simp only [tailRisk, Finset.sum_range_succ]
      ring
    rw [h]
    have hm := ih.sub (hd.mul (((hasDerivAt_id' x).pow (n+1)).div_const
        ((n+1).factorial : ℝ)))
    apply HasDerivAt.congr_deriv hm
    simp only [Pi.pow_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel, mul_one]
    field_simp
    ring

end BioProblems.Proofs.MutationClockAudit
