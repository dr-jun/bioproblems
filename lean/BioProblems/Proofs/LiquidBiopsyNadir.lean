import BioProblems.Statements.LiquidBiopsyNadir

open BioProblems.Statements.LiquidBiopsyNadir

namespace BioProblems.Proofs.LiquidBiopsyNadir

noncomputable section

theorem solution_deriv (s r a b t : ℝ) :
    HasDerivAt (burden s r a b) (growthSlope s r a b t) t := by
  unfold burden growthSlope
  convert ((((hasDerivAt_id' t).const_mul (-a)).exp.const_mul s).add
    (((hasDerivAt_id' t).const_mul b).exp.const_mul r)) using 1 <;> first | rfl | ring

theorem solution_stationary (s r a b t : ℝ)
    (hs : 0 < s) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    growthSlope s r a b t = 0 ↔ t = nadir s r a b := by
  have h : 0 < a*s/(b*r) := by positivity
  unfold growthSlope nadir
  rw [sub_eq_zero, eq_div_iff (by positivity), ← Real.exp_eq_exp (x := t*(a+b)), Real.exp_log h,
      eq_div_iff (by positivity), show t*(a+b) = b*t-(-a*t) by ring, Real.exp_sub]
  field_simp

theorem solution_future (s r a b : ℝ)
    (hs : 0 < s) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) :
    0 < nadir s r a b ↔ b*r < a*s := by
  unfold nadir
  rw [lt_div_iff₀ (by positivity), zero_mul, Real.log_pos_iff (by positivity),
      lt_div_iff₀ (by positivity), one_mul]

/-- A strict tangent bound, also covering monotone responses on t ≥ 0. -/
theorem solution_tangent (s r a b u t : ℝ) (hs : 0 < s) (hr : 0 < r)
    (ha : 0 < a) (hne : t ≠ u) :
    burden s r a b u + growthSlope s r a b u * (t-u) < burden s r a b t := by
  have L := mul_lt_mul_of_pos_left
    (Real.add_one_lt_exp (mul_ne_zero (neg_ne_zero.mpr ha.ne') (sub_ne_zero.mpr hne)))
    (show 0 < s*Real.exp (-a*u) by positivity)
  have R := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (b*(t-u)))
    (show 0 ≤ r*Real.exp (b*u) by positivity)
  rw [mul_assoc s _ (Real.exp _), ← Real.exp_add, show -a*u + -a*(t-u) = -a*t by ring] at L
  rw [mul_assoc r _ (Real.exp _), ← Real.exp_add, show b*u + b*(t-u) = b*t by ring] at R
  unfold burden growthSlope
  linarith

theorem solution_global_min (s r a b t : ℝ)
    (hs : 0 < s) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (ht : t ≠ nadir s r a b) :
    burden s r a b (nadir s r a b) < burden s r a b t := by
  have h := solution_tangent s r a b _ t hs hr ha ht
  rw [(solution_stationary s r a b _ hs hr ha hb).mpr rfl, zero_mul, add_zero] at h
  exact h

theorem solution_boundary (s r a b t : ℝ) (hs : 0 < s) (hr : 0 < r)
    (ha : 0 < a) (h : a*s ≤ b*r) (ht : 0 < t) :
    burden s r a b 0 < burden s r a b t := by
  have hgrowthSlope : 0 ≤ growthSlope s r a b 0 := by simpa [growthSlope] using sub_nonneg.mpr h
  have q := solution_tangent s r a b 0 t hs hr ha ht.ne'
  exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hgrowthSlope (sub_nonneg.mpr ht.le))) q

end

end BioProblems.Proofs.LiquidBiopsyNadir
