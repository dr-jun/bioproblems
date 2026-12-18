import BioProblems.Statements.ChromatinContactTilt

open BioProblems.Statements.ChromatinContactTilt

namespace BioProblems.Proofs.ChromatinContactTilt

noncomputable section

open Real

theorem solution_range (A B u : ℝ) (ha : 0 < A) (hb : 0 < B) :
    0 < contact A B u ∧ contact A B u < 1 := by
  unfold contact
  exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem solution_inverse : TargetInverse := by
  intro A B f ha hb hf hl u
  have hpos : 0 < A * f / (B * (1-f)) := by
    have : 0 < 1-f := by linarith
    positivity
  have hd : 0 < A + B * exp (-u) := by positivity
  have h : 0 < B * (1-f) := mul_pos hb (by linarith)
  unfold contact fit
  rw [div_eq_iff hd.ne']
  constructor
  · intro e
    have ee : exp (-u) = A*f/(B*(1-f)) := (eq_div_iff h.ne').2 (by linarith)
    rw [← ee, log_exp, neg_neg]
  · rintro rfl
    rw [neg_neg, exp_log hpos]
    have h1 : 0 < 1-f := by linarith
    field_simp
    ring

theorem solution_slope (A B u : ℝ) (ha : 0 < A) (hb : 0 < B) :
    HasDerivAt (contact A B) (-(contact A B u) * (1 - contact A B u)) u := by
  have h := (hasDerivAt_id' u).neg.exp.const_mul B
  have hd : 0 < A + B * exp (-u) := by positivity
  unfold contact
  convert! h.div (h.const_add A) hd.ne' using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem solution_decreasing (A B : ℝ) (ha : 0 < A) (hb : 0 < B) :
    StrictAnti (contact A B) := by
  intro u v huv
  unfold contact
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := mul_lt_mul_of_pos_left (exp_lt_exp.mpr (neg_lt_neg huv)) (mul_pos ha hb)
  linarith

/-- An always-present contact contributes a constant to the energy. -/
theorem solution_forced (B u : ℝ) (hb : 0 < B) : contact 0 B u = 1 := by
  simp [contact, hb.ne']

end

end BioProblems.Proofs.ChromatinContactTilt
