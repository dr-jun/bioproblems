import BioProblems.Statements.MuscleCloneSpatialLaw

open BioProblems.Statements.MuscleCloneSpatialLaw

namespace BioProblems.Proofs.MuscleCloneSpatialLaw

noncomputable section

theorem solution_initial (k : ℕ) (r : ℝ) : cloneMass (k+1) r 0 = 0 := by
  simp [cloneMass]

theorem solution_base (r t : ℝ) :
    HasDerivAt (cloneMass 0 r) (-2*r*cloneMass 0 r t) t := by
  have h := (((hasDerivAt_id' t).const_mul (-r)).exp.pow 2)
  unfold cloneMass
  simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, mul_one]
  convert h using 1 <;> first | rfl | push_cast; ring

/-- Incoming rate must include the previous state mass. -/
theorem solution_birth (k : ℕ) (r t : ℝ) :
    HasDerivAt (cloneMass (k+1) r)
      (r*((k:ℝ)+2)*cloneMass k r t - r*((k:ℝ)+3)*cloneMass (k+1) r t) t := by
  have h := ((hasDerivAt_id' t).const_mul (-r)).exp
  have h' := ((h.pow 2).const_mul ((↑(k+1 : ℕ):ℝ)+1)).mul ((h.const_sub 1).pow (k+1))
  unfold cloneMass
  convert h' using 1 <;> first | rfl | (simp only [Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, Pi.pow_apply, pow_succ, pow_zero, mul_one]; ring)

/-- Unit rate, n=4, time zero. A bare λ(n−1) would supply three units. -/
theorem solution_missing_mass :
    HasDerivAt (cloneMass 2 1) 0 0 ∧ (1:ℝ)*(4-1)-1*4*cloneMass 2 1 0 ≠ 0 := by
  constructor
  · simpa [solution_initial] using solution_birth 1 1 0
  · norm_num [cloneMass]

/-- With normalized conditional masses and density 2u, freezing g at 1 doubles total mass. -/
theorem solution_initiation :
    (∫ _u in (0:ℝ)..1, (2:ℝ)*1) = 2 ∧ (∫ u in (0:ℝ)..1, 2*u) = 1 := by
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  norm_num

theorem solution_cdf_counterexample : cdfPrinted 1 < 0 := by
  unfold cdfPrinted
  exact sub_neg.mpr (Real.one_lt_exp_iff.mpr (by norm_num))

theorem solution_cdf_range (z : ℝ) (hz : 0 ≤ z) :
    0 ≤ cdfFixed z ∧ cdfFixed z < 1 ∧ 1-cdfFixed z = Real.exp (-z) := by
  unfold cdfFixed
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)),
    sub_lt_self _ (Real.exp_pos _), by ring⟩

theorem solution_cdf_increasing : StrictMono cdfFixed := by
  intro x y h
  unfold cdfFixed
  exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg h)) _

theorem solution_radius (ρ d : ℝ) (hρ : 0 < ρ) (hd : 0 ≤ d) :
    Real.sqrt (-Real.log (1-cdfFixed (ρ*Real.pi*d^2))/(ρ*Real.pi)) = d := by
  rw [(solution_cdf_range _ (by positivity)).2.2, Real.log_exp, neg_neg,
    mul_div_cancel_left₀ _ (by positivity), Real.sqrt_sq hd]

end

end BioProblems.Proofs.MuscleCloneSpatialLaw
