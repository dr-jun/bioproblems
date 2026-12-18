import BioProblems.Statements.ResistancePotentialSign

open BioProblems.Statements.ResistancePotentialSign

namespace BioProblems.Proofs.ResistancePotentialSign

noncomputable section

open Real

theorem solution_sign : TargetSign := by
  intro A B K c d x hK hx
  have h : 0 < x+K := by positivity
  have i := hasDerivAt_id' x
  have j := (i.add_const K).log h.ne'
  unfold printed drift
  convert! (((i.sub (j.const_mul K)).const_mul (A-B)).add
    (i.const_mul c)).sub (((i.pow 2).const_mul d).div_const 2) using 1
  field_simp
  ring

/-- At t=1 with unit time exponents and denominators t+1, take a=4, b=2. -/
theorem solution_counterexample :
    HasDerivAt (printed 2 1 1 1 1) (1/2) 1 ∧
    -(deriv (printed 2 1 1 1 1) 1) ≠ drift 2 1 1 1 1 1 := by
  have h := solution_sign 2 1 1 1 1 1 (by norm_num) (by norm_num)
  norm_num [drift] at h
  exact ⟨h, by rw [h.deriv]; norm_num [drift]⟩

theorem solution_corrected (g : ℝ → ℝ) (x : ℝ)
    (hi : IntervalIntegrable g MeasureTheory.volume 0 x)
    (hm : StronglyMeasurableAtFilter g (nhds x))
    (hc : ContinuousAt g x) :
    HasDerivAt (potential g) (-g x) x := by
  exact (intervalIntegral.integral_hasDerivAt_right hi hm hc).neg

/-- Dissipation for a fixed time slice only. A moving landscape also
has a partial time derivative. -/
theorem solution_dissipation (V x : ℝ → ℝ) (t v : ℝ)
    (hv : HasDerivAt V (-v) (x t)) (hx : HasDerivAt x v t) :
    HasDerivAt (V ∘ x) (-(v^2)) t ∧ (-(v^2) < 0 ↔ v ≠ 0) := by
  constructor
  · convert! hv.comp t hx using 1
    ring
  · rw [neg_lt_zero, sq_pos_iff]

end

end BioProblems.Proofs.ResistancePotentialSign
