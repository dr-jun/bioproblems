import BioProblems.Statements.ResistanceFitBounds

open BioProblems.Statements.ResistanceFitBounds

namespace BioProblems.Proofs.ResistanceFitBounds

noncomputable section

open Finset Real

theorem solution_fit : TargetFit := by
  intro n s e w he
  have hp (i : Fin n) : 0 < e i + 1/10 := by linarith [he i]
  refine ⟨?_, ?_, ?_⟩
  · unfold score
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    constructor
    · intro h
      funext i
      have hz := h i (mem_univ _)
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp (sq_eq_zero_iff.mp hz)).resolve_right (hp i).ne')
    · rintro rfl i _
      simp
  · have h := sum_mul_sq_le_sq_mul_sq univ
      (fun i => (s i-e i)/(e i+1/10)) (fun i => w i*(e i+1/10))
    have key (i : Fin n) : (s i-e i)/(e i+1/10) * (w i*(e i+1/10)) = w i*(s i-e i) := by
      rw [mul_comm (w i), ← mul_assoc, div_mul_cancel₀ _ (hp i).ne', mul_comm]
    simpa only [key, score] using h
  · intro c h
    have k₁ (i : Fin n) : w i*(s i-e i) = c*(w i*(e i+1/10))^2 := by rw [h]; ring
    have k₂ (i : Fin n) : ((s i-e i)/(e i+1/10))^2 = c^2*(w i*(e i+1/10))^2 := by
      have h0 := hp i
      rw [h, add_sub_cancel_left]
      field_simp
    simp only [score, k₁, k₂, ← mul_sum]
    ring

theorem solution_log_slope : TargetElasticity := by
  intro q v d hv hq hd
  have g := Real.hasDerivAt_exp (log v)
  rw [exp_log hv] at g
  have h : HasDerivAt q d (exp (log v)) := by simpa [exp_log hv] using hd
  have hh := (h.comp (log v) g).log (by simpa [Function.comp, exp_log hv] using hq.ne')
  simpa only [Function.comp_apply, exp_log hv] using hh

/-- The one-percent relative change quotient need not equal the derivative. -/
theorem solution_finite_step :
    ((101/100:ℝ)^2-1)/(1/100) = 201/100 ∧ (201/100:ℝ) ≠ 2 := by norm_num

end

end BioProblems.Proofs.ResistanceFitBounds
