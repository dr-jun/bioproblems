import BioProblems.Statements.DoseIntervalAdjoint
open BioProblems.Statements.DoseIntervalAdjoint

/- Assumption Optimal Control Problem, Remark 3.1, Eqs. (1)–(12) including graphics 8 and 11.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8550736.1/PMC8550736.1.xml -/
namespace BioProblems.Proofs.DoseIntervalAdjoint
noncomputable section

theorem solution_attainment {m : ℕ} (b : Fin m → ℝ) (h : 0 ≤ b)
    (J : (Fin m → ℝ) → ℝ) (hc : ContinuousOn J (Set.Icc 0 b)) :
    ∃ u ∈ Set.Icc 0 b, ∀ v ∈ Set.Icc 0 b, J u ≤ J v := by
  obtain ⟨u,hu,ho⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr h) hc
  exact ⟨u,hu,fun _ hv => ho hv⟩

-- A and B are the state and control derivatives of the residual.
theorem solution_adjoint {U Y Z : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (A : Y →ₗ[ℝ] Z) (B : U →ₗ[ℝ] Z) (D : U →ₗ[ℝ] Y)
    (q : Y →ₗ[ℝ] ℝ) (r : U →ₗ[ℝ] ℝ) (p : Z →ₗ[ℝ] ℝ)
    (state : ∀ h, A (D h) + B h = 0) (adj : ∀ y, q y + p (A y) = 0) :
    ∀ h, q (D h)+r h = r h+p (B h) := by
  intro h
  have g := congrArg p (state h)
  rw [map_add,map_zero] at g
  linarith [adj (D h)]

theorem solution_gate (b x d : ℝ) (hx : 0 ≤ x) (hu : x ≤ b) :
    Gate 0 b x d ↔ (0 < d → x=0) ∧ (d < 0 → x=b) := by
  constructor
  · intro h
    constructor
    · intro hp
      nlinarith [h 0 le_rfl (hx.trans hu)]
    · intro hn
      nlinarith [h b (hx.trans hu) le_rfl]
  · rintro ⟨hp,hn⟩ v hv hv'
    rcases lt_trichotomy d 0 with k|k|k
    · exact mul_nonneg_of_nonpos_of_nonpos k.le (by linarith [hn k])
    · simp [k]
    · exact mul_nonneg k.le (by linarith [hp k])

theorem solution_clipped (w s T : ℝ) (h : 0 < w) :
    (min T (s+w)-s)/w=1 ↔ s+w ≤ T := by
  rw [div_eq_iff h.ne',one_mul, sub_eq_iff_eq_add,add_comm w s]
  exact min_eq_right_iff

-- T=1, input rate u throughout, y(0)=0, h(y)=y^2, reference 1,
-- zero input weight. The first-order test alone is insufficient.
theorem solution_stationary_gap :
    let J := fun u : ℝ => u^4/10-u^2/3+1/2
    HasDerivAt J 0 0 ∧ Gate 0 1 0 0 ∧ J 1 < J 0 := by
  dsimp
  refine ⟨?_,by simp [Gate],by norm_num⟩
  have deriv := (((((hasDerivAt_id' (0:ℝ)).pow 4).div_const 10).sub
    (((hasDerivAt_id' (0:ℝ)).pow 2).div_const 3)).add_const (1/2))
  simpa [Pi.pow_apply, Pi.mul_def] using deriv


end
end BioProblems.Proofs.DoseIntervalAdjoint
