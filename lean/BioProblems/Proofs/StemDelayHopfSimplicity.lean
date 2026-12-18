import BioProblems.Statements.StemDelayHopfSimplicity

open BioProblems.Statements.StemDelayHopfSimplicity

namespace BioProblems.Proofs.StemDelayHopfSimplicity

noncomputable section

open Real

private theorem angle (x : ℝ) (hx : 0 < x) (hu : x < π/2) :
    x*cos x < sin x := by
  have h := lt_tan hx hu
  rw [tan_eq_sin_div_cos] at h
  exact (lt_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith,hu⟩)).mp h

theorem solution_simplicity : TargetSimplicity := by
  intro x b τ hx hu h
  have hs := sin_pos_of_pos_of_lt_pi hx hu
  have hc : 0 < 1-cos x := by
    have g := cos_lt_cos_of_nonneg_of_le_pi le_rfl hu.le hx
    rw [cos_zero] at g
    linarith
  have he : 2*b*τ = -(x^2)/(1-cos x) := (eq_div_iff hc.ne').mpr (by linarith)
  have hr : rePart x b τ = 2-x*sin x/(1-cos x) := by
    rw [rePart, he]
    field_simp
    ring
  have hi : imPart x b τ = (sin x-x*cos x)/(1-cos x) := by
    rw [imPart, he]
    field_simp
    ring
  refine ⟨hr, hi, ?_, ?_, ?_⟩
  · rw [hr, sub_pos, div_lt_iff₀ hc]
    have g := angle (x/2) (by linarith) (by linarith)
    have hhalf := sin_pos_of_pos_of_lt_pi (show 0 < x/2 by linarith) (by linarith)
    have hsin : sin x = 2*sin (x/2)*cos (x/2) := by
      simpa only [show 2*(x/2) = x by ring] using sin_two_mul (x/2)
    have hcos : cos x = cos (x/2)^2 - sin (x/2)^2 := by
      simpa only [show 2*(x/2) = x by ring] using cos_two_mul' (x/2)
    rw [hsin,hcos]
    nlinarith [mul_lt_mul_of_pos_right g hhalf, sin_sq_add_cos_sq (x/2)]
  · rw [hr, sub_lt_comm, lt_div_iff₀ hc]
    nlinarith [mul_lt_mul_of_pos_right (sin_lt hx) hs, sin_sq_add_cos_sq x]
  · rw [hi]
    apply div_pos _ hc
    apply sub_pos.mpr
    rcases lt_or_ge x (π/2) with hlt | hge
    · exact angle x hx hlt
    · exact lt_of_le_of_lt
        (mul_nonpos_of_nonneg_of_nonpos hx.le
          (cos_nonpos_of_pi_div_two_le_of_le hge (by linarith))) hs

/-- A concrete critical pair at τ=1. Its sinc value is above 1/(2π),
which bounds every positive lobe with x ≥ 2π. -/
theorem solution_counterexample :
    ∃ b δ : ℝ, b < 0 ∧ 0 < δ ∧
      (δ+b)*phase = 2*b*sin phase ∧ 2*b*1*(cos phase-1) = phase^2 ∧
      rePart phase b 1 ≠ 1-cos phase := by
  obtain ⟨hx, hu, hs, _, _⟩ := nonvacuous
  have hc : cos phase < 1 := by
    simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl hu.le hx
  let b := phase^2 / (2*(cos phase-1))
  have hb : b < 0 := div_neg_of_pos_of_neg (by positivity) (by linarith)
  have he : 2*b*1*(cos phase-1) = phase^2 := by
    have h := (div_eq_iff (by linarith : 2*(cos phase-1) ≠ 0)).mp (show
      phase^2 / (2*(cos phase-1)) = b from rfl)
    linarith
  refine ⟨b, b/phase-b, hb, ?_, ?_, he, (solution_simplicity phase b 1 hx hu he).2.2.2.1.ne⟩
  · rw [sub_pos, lt_div_iff₀ hx]
    have hp : 1 < phase := by unfold phase; linarith [pi_gt_three]
    nlinarith
  · rw [hs, sub_add_cancel, div_mul_cancel₀ _ hx.ne']
    ring

end

end BioProblems.Proofs.StemDelayHopfSimplicity
