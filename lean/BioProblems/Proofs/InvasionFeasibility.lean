import BioProblems.Statements.InvasionFeasibility
open BioProblems.Statements.InvasionFeasibility

/- Eqstate, PC, H1–H2, state constraint, cost, problem P and existence solution of P.
   https://arxiv.org/src/2606.21765 -/
namespace BioProblems.Proofs.InvasionFeasibility
noncomputable section

theorem solution_state (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ profile x ∧ growth x * profile x - profile x ^ 4 - 1 * profile x = 2 := by
  have h : 1 ≤ profile x := le_add_of_nonneg_right (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
  refine ⟨h,?_⟩
  unfold growth
  have hp : 0 < profile x := by linarith
  field_simp
  ring

theorem solution_trace (m : ℝ → ℝ) (hc : ContinuousAt m 0)
    (b : ℝ) (hb : b < m 0) : ¬ capOK m b := by
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp hc (m 0-b) (by linarith)
  intro h
  obtain ⟨t,ht,htu,hm⟩ := h δ hδ
  specialize H (x := t) (by simpa [Real.dist_eq, abs_of_pos ht] using htu)
  rw [Real.dist_eq,abs_lt] at H
  linarith
theorem solution_no_optimum :
    ¬ ∃ m : ℝ → ℝ, ContinuousAt m 0 ∧ m 0 = 41/30 ∧ capOK m 1 := by
  rintro ⟨m,hc,he,hb⟩
  exact solution_trace m hc 1 (by linarith) hb
theorem solution_repair {X : Type} [TopologicalSpace X] (S : Set X)
    (J : X → ℝ) (h : IsCompact S) (hf : S.Nonempty) (hj : ContinuousOn J S) :
    ∃ u ∈ S, ∀ v ∈ S, J u ≤ J v := h.exists_isMinOn hf hj

end
end BioProblems.Proofs.InvasionFeasibility
