import BioProblems.Statements.TumorSmoothSwitch

open BioProblems.Statements.TumorSmoothSwitch

namespace BioProblems.Proofs.TumorSmoothSwitch

noncomputable section

/-- All cells divide into two, with constant hazard 1/T. The generator
    of the count observable has slope 1/T, not log(2)/T. -/
theorem solution_exponential_cycle (T x : ℝ) (hT : 0 < T) (hx : 0 < x) :
    (x/T)*((x+1)-x) = (1/T)*x ∧
    (Real.log 2/T)*x < (x/T)*((x+1)-x) := by
  have h : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have he : (x/T)*((x+1)-x) = (1/T)*x := by ring
  exact ⟨he, he.symm ▸ (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right h hT) hx)⟩

theorem solution_cycle_witness : early (Real.log 2) 1 1 = 2 ∧ 2 < early 1 1 1 := by
  unfold early
  simp only [one_mul, mul_one, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  exact ⟨trivial, by linarith [Real.add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]⟩

theorem solution_derivatives (a b v τ : ℝ) :
    HasDerivAt (early a v) (a * early a v τ) τ ∧
    HasDerivAt (late a b v τ) b τ := by
  constructor
  · unfold early
    convert (((hasDerivAt_id' τ).const_mul a).exp.const_mul v) using 1 <;> first | rfl | ring
  · unfold late
    simpa using ((((hasDerivAt_id' τ).sub_const τ).const_mul b).const_add (early a v τ))

theorem solution_unique_match (a b v t : ℝ) (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    MatchSlope a b v t ↔ t = switchTime a b v := by
  have h : 0 < b/(a*v) := by positivity
  unfold MatchSlope early switchTime
  rw [eq_div_iff ha.ne', ← Real.exp_eq_exp (x := t*a), Real.exp_log h, mul_comm t,
      eq_div_iff (show a*v ≠ 0 by positivity)]
  ring_nf

theorem solution_forward (a b v : ℝ) (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    (∃ t : ℝ, 0 ≤ t ∧ MatchSlope a b v t) ↔ a*v ≤ b := by
  simp only [solution_unique_match a b v _ ha hb hv, exists_eq_right]
  unfold switchTime
  rw [le_div_iff₀ ha, zero_mul, Real.log_nonneg_iff (by positivity),
      le_div_iff₀ (by positivity), one_mul]

theorem solution_negative_switch : ¬ ∃ t : ℝ, 0 ≤ t ∧ MatchSlope 2 1 1 t := by
  rw [solution_forward 2 1 1 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- The linear extension is the tangent, strictly below continued exponential growth. -/
theorem solution_strict_gap (a b v τ t : ℝ) (ha : 0 < a) (hv : 0 < v)
    (h : MatchSlope a b v τ) (ht : τ < t) : late a b v τ t < early a v t := by
  unfold MatchSlope at h
  have he : early a v t = early a v τ * Real.exp (a*(t-τ)) := by
    unfold early
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hp : 0 < early a v τ := by unfold early; positivity
  have hd := Real.add_one_lt_exp (ne_of_gt (mul_pos ha (sub_pos.mpr ht)))
  rw [he, ← h]
  unfold late
  linarith [mul_lt_mul_of_pos_left hd hp]

end

end BioProblems.Proofs.TumorSmoothSwitch
