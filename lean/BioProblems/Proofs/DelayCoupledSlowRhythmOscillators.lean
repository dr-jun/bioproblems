import BioProblems.Statements.DelayCoupledSlowRhythmOscillators

/-!
# Formal Proofs for Emerging Slow Rhythms in Delay-Coupled Neural Oscillators

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim audit of `Eq. (11)` (`I_K(V_i, w_j) = g_K w_j (V_j - E_K)` subscript mismatch) for
Qie, Martin, Liu, and Pedersen (2026, `arXiv:2606.20733`, `ex_article.tex`).
-/

namespace BioProblems.DelayCoupledSlowRhythmOscillators

noncomputable section

/-! ### Suite 1: Ring Phase-Difference In-Phase Synchronization Invariance (`Eq. 6`) -/

theorem solution_ring_inphase_sync_invariance :
    -- In-phase synchronous state `Delta_{1j} = 0` is an exact equilibrium for ANY coupling `H`, gain `g`, and delay `eta`!
    (∀ (g eta : ℝ) (H : ℝ → ℝ), ringPhaseDiffDot g eta H 0 0 0 0 0 = 0) ∧
    -- Uniform splay state with constant neighbor phase step `d` (`d12 = d, d1N = -d, d1j - d1jm1 = d, d1j - d1jp1 = -d`)
    -- is ALSO an exact equilibrium for ANY coupling `H`, gain `g`, and delay `eta`!
    (∀ (g eta d : ℝ) (H : ℝ → ℝ),
      ringPhaseDiffDot g eta H d (-d) 0 d (2 * d) = 0) := by
  refine ⟨fun g eta H => by unfold ringPhaseDiffDot; simp, ?_⟩
  intro g eta d H
  unfold ringPhaseDiffDot
  have h1 : -(-d) - eta = d - eta := by ring
  have h2 : d - 0 - eta = d - eta := by ring
  have h3 : d - 2 * d - eta = -d - eta := by ring
  rw [h1, h2, h3]; ring

/-! ### Suite 2: FHN Sigmoidal Synaptic Coupling Bounds & Reversal Sign (`Eqs. 8-9`) -/

theorem solution_fhn_synaptic_coupling_bounds :
    (∀ vTh v : ℝ, 0 < fhnSynGamma vTh v ∧ fhnSynGamma vTh v < 1) ∧
    (∀ vTh v1 v2 : ℝ, v1 < v2 → fhnSynGamma vTh v1 < fhnSynGamma vTh v2) ∧
    (∀ vTh vRev vj vi : ℝ,
      (vj < vRev → 0 < gFHN vTh vRev vj vi) ∧
      (vRev < vj → gFHN vTh vRev vj vi < 0) ∧
      gFHN vTh vRev vRev vi = 0) := by
  have hgam : ∀ vTh v : ℝ, 0 < fhnSynGamma vTh v ∧ fhnSynGamma vTh v < 1 := by
    intro vTh v
    unfold fhnSynGamma
    have he : 0 < Real.exp (-100 * (v - vTh)) := Real.exp_pos _
    have hden : 0 < 1 + Real.exp (-100 * (v - vTh)) := by linarith
    exact ⟨one_div_pos.mpr hden, (div_lt_one hden).mpr (by linarith)⟩
  refine ⟨hgam, ?_, ?_⟩
  · intro vTh v1 v2 hlt
    unfold fhnSynGamma
    have he : Real.exp (-100 * (v2 - vTh)) < Real.exp (-100 * (v1 - vTh)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hd2 : 0 < 1 + Real.exp (-100 * (v2 - vTh)) := by
      linarith [Real.exp_pos (-100 * (v2 - vTh))]
    exact div_lt_div_of_pos_left (by norm_num) hd2 (by linarith)
  · intro vTh vRev vj vi
    have hg := (hgam vTh vi).1
    unfold gFHN
    refine ⟨fun h => mul_pos hg (by linarith), fun h => mul_neg_of_pos_of_neg hg (by linarith), by ring⟩

/-! ### Suite 3: Morris-Lecar Hyperbolic Gating & Unimodal Time Constant (`Eq. 12`) -/

theorem solution_morris_lecar_gating_and_time_constant :
    (∀ V0 s0 V : ℝ, 0 < mlGate V0 s0 V ∧ mlGate V0 s0 V < 1) ∧
    (∀ Vw sw V : ℝ, 0 < mlTauW Vw sw V ∧ mlTauW Vw sw V ≤ 1) ∧
    -- Exact reflection symmetry around `V_w` and unique peak `tau_w(V_w) = 1`
    (∀ Vw sw d : ℝ, mlTauW Vw sw (Vw + d) = mlTauW Vw sw (Vw - d)) ∧
    (∀ Vw sw : ℝ, mlTauW Vw sw Vw = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V0 s0 V
    unfold mlGate
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch : 0 < Real.cosh ((V - V0) / s0) := Real.cosh_pos _
    have hlt1 : Real.sinh ((V - V0) / s0) < Real.cosh ((V - V0) / s0) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      have : 0 < Real.exp (-((V - V0) / s0)) := Real.exp_pos _
      linarith
    have hgt1 : -Real.cosh ((V - V0) / s0) < Real.sinh ((V - V0) / s0) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      have : 0 < Real.exp ((V - V0) / s0) := Real.exp_pos _
      linarith
    have hd1 : -1 < Real.sinh ((V - V0) / s0) / Real.cosh ((V - V0) / s0) := by
      rw [lt_div_iff₀ hch]; linarith
    have hd2 : Real.sinh ((V - V0) / s0) / Real.cosh ((V - V0) / s0) < 1 := by
      rw [div_lt_one hch]; exact hlt1
    constructor <;> linarith
  · intro Vw sw V
    unfold mlTauW
    set u := (V - Vw) / (2 * sw)
    have hch : 1 ≤ Real.cosh u := by
      rw [Real.cosh_eq]
      have hsq : 0 ≤ (Real.exp (u / 2) - Real.exp (-(u / 2))) ^ 2 := sq_nonneg _
      have he1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
        rw [← Real.exp_add]; congr 1; ring
      have he3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith
    have hpos : 0 < Real.cosh u := by linarith
    exact ⟨inv_pos.mpr hpos, inv_le_one_of_one_le₀ hch⟩
  · intro Vw sw d
    unfold mlTauW
    have hr : (Vw - d - Vw) / (2 * sw) = -((Vw + d - Vw) / (2 * sw)) := by ring
    rw [hr, Real.cosh_neg]
  · intro Vw sw
    unfold mlTauW
    simp

/-! ### Suite 4: Montbrio-Pazo-Roxin 3-Population Mean-Field Equilibrium (`Eq. 15`) -/

theorem solution_mpr_mean_field_equilibrium :
    ∀ delta tauM piVal r v : ℝ, 0 < delta → 0 < tauM → 0 < piVal → 0 < r →
      (mprRDot delta tauM piVal r v = 0 ↔ v = -delta / (2 * tauM * piVal * r)) ∧
      -delta / (2 * tauM * piVal * r) < 0 := by
  intro delta tauM piVal r v hd ht hpi hr
  refine ⟨?_, div_neg_of_neg_of_pos (by linarith) (by positivity)⟩
  unfold mprRDot
  have hden : 2 * tauM * piVal * r ≠ 0 := ne_of_gt (by positivity)
  have ht0 : tauM ≠ 0 := ne_of_gt ht
  have hpi0 : piVal ≠ 0 := ne_of_gt hpi
  constructor
  · intro h
    have hmul := congrArg (fun x => tauM ^ 2 * piVal * x) h
    field_simp [ht0, hpi0] at hmul
    rw [eq_div_iff hden]; linarith
  · intro hv
    rw [hv]; field_simp [ht0, hpi0, ne_of_gt hr]; ring

/-! ### Suite 5: Verbatim Audit of `Eq. (11)` Subscript Mismatch `I_K(V_i, w_j)` (`ex_article.tex`) -/

theorem solution_verbatim_audit_eq11_subscript_mismatch :
    -- In Eq. (11), `I_K(V_i, w_j) = g_K w_j (V_j - E_K)` depends on `V_j` (not `V_i`),
    -- so evaluating with `V_i` vs `V_j` differs by `g_K * w_j * (V_i - V_j) != 0` whenever `V_i != V_j`!
    (∀ gK wj Vi Vj EK : ℝ,
      gK * wj * (Vi - EK) - gK * wj * (Vj - EK) = gK * wj * (Vi - Vj)) ∧
    (∀ gK wj Vi Vj EK : ℝ, 0 < gK → 0 < wj → Vi ≠ Vj →
      gK * wj * (Vi - EK) ≠ gK * wj * (Vj - EK)) := by
  refine ⟨fun _ _ _ _ _ => by ring, ?_⟩
  intro gK wj Vi Vj EK hg hw hne heq
  have hdiff : gK * wj * (Vi - Vj) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · have : 0 < gK * wj := mul_pos hg hw
    linarith
  · exact hne (by linarith)

end

end BioProblems.DelayCoupledSlowRhythmOscillators
