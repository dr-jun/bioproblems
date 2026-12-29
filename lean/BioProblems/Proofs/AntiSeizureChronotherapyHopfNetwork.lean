import BioProblems.Statements.AntiSeizureChronotherapyHopfNetwork

/-!
# Formal Proofs for Optimising Anti-Seizure Medication Timing via Seizure-Rhythm Networks

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim audit (`Eqs. 5-6` acausal negative `ASM(eta) < 0` for `eta < 0`) for Ahern et al. (2025,
*Frontiers in Network Physiology* 5:1728848, `PMC12891084.xml`).
-/

namespace BioProblems.AntiSeizureChronotherapyHopfNetwork

noncomputable section

/-! ### Suite 1: Subcritical Hopf Bistability & Saddle-Node of Limit Cycles (`Eq. 1`) -/

theorem solution_subcritical_hopf_bistability_and_snlc :
    (∀ lam r2 : ℝ, hopfFactor lam r2 = lam - (r2 - 1) ^ 2) ∧
    -- Below saddle-node of limit cycles (`lam < 0`), `r_dot < 0` strictly for all `r > 0` (global seizure extinction!)
    (∀ lam r : ℝ, lam < 0 → 0 < r → hopfRadDot lam r < 0) ∧
    -- At `lam = 0`, unique nonzero fold limit cycle at `r^2 = 1`
    (∀ r2 : ℝ, hopfFactor 0 r2 = 0 ↔ r2 = 1) ∧
    -- In bistable ictal/interictal window `0 < lam < 1`, exact unstable & stable limit cycles `r2 = 1 +- sqrt(lam)`
    (∀ lam : ℝ, 0 < lam → lam < 1 →
      0 < 1 - Real.sqrt lam ∧ 1 - Real.sqrt lam < 1 + Real.sqrt lam ∧
      hopfFactor lam (1 - Real.sqrt lam) = 0 ∧ hopfFactor lam (1 + Real.sqrt lam) = 0) := by
  have hcomp : ∀ lam r2 : ℝ, hopfFactor lam r2 = lam - (r2 - 1) ^ 2 := by
    intro lam r2; unfold hopfFactor; ring
  refine ⟨hcomp, ?_, ?_, ?_⟩
  · intro lam r hlam hr
    unfold hopfRadDot
    have hfac : lam - 1 + 2 * r ^ 2 - r ^ 4 = lam - (r ^ 2 - 1) ^ 2 := by ring
    rw [hfac]
    have hneg : lam - (r ^ 2 - 1) ^ 2 < 0 := by nlinarith [sq_nonneg (r ^ 2 - 1)]
    exact mul_neg_of_pos_of_neg hr hneg
  · intro r2
    rw [hcomp]
    constructor
    · intro h
      have hsq : (r2 - 1) ^ 2 = 0 := by linarith
      linarith [sq_eq_zero_iff.mp hsq]
    · intro h; rw [h]; ring
  · intro lam h0 h1
    have hsr_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr h0
    have hsr_lt1 : Real.sqrt lam < 1 := by
      calc Real.sqrt lam < Real.sqrt 1 := Real.sqrt_lt_sqrt (le_of_lt h0) h1
        _ = 1 := Real.sqrt_one
    have hsq : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt (le_of_lt h0)
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [hcomp]; nlinarith [hsq]
    · rw [hcomp]; nlinarith [hsq]

/-! ### Suite 2: Bateman Oral ASM Concentration Positivity & Peak Time `t_max` (`Eq. 5`) -/

theorem solution_bateman_asm_positivity_and_tmax :
    (∀ C ke ka : ℝ, asmConc C ke ka 0 = 0) ∧
    (∀ C ke ka eta : ℝ, 0 < C → 0 < ke → ke < ka → 0 < eta →
      0 < asmConc C ke ka eta) ∧
    (∀ ke ka : ℝ, 0 < ke → ke < ka →
      0 < asmTmax ke ka ∧
      ke * Real.exp (-ke * asmTmax ke ka) = ka * Real.exp (-ka * asmTmax ke ka)) := by
  refine ⟨fun C ke ka => by unfold asmConc; simp, ?_, ?_⟩
  · intro C ke ka eta hC hke hlt heta
    unfold asmConc
    have hexp : Real.exp (-ka * eta) < Real.exp (-ke * eta) := Real.exp_lt_exp.mpr (by nlinarith)
    exact mul_pos hC (sub_pos.mpr hexp)
  · intro ke ka hke hlt
    have hka : 0 < ka := lt_trans hke hlt
    have hdiff : 0 < ka - ke := sub_pos.mpr hlt
    have hrat : 1 < ka / ke := (one_lt_div hke).mpr hlt
    have hlog : 0 < Real.log (ka / ke) := Real.log_pos hrat
    refine ⟨div_pos hlog hdiff, ?_⟩
    unfold asmTmax
    have hratio : Real.exp (-ke * (Real.log (ka / ke) / (ka - ke))) /
        Real.exp (-ka * (Real.log (ka / ke) / (ka - ke))) = ka / ke := by
      rw [← Real.exp_sub]
      have harg : -ke * (Real.log (ka / ke) / (ka - ke)) - -ka * (Real.log (ka / ke) / (ka - ke)) =
          Real.log (ka / ke) := by
        have hd0 : ka - ke ≠ 0 := ne_of_gt hdiff
        field_simp [hd0]; ring
      rw [harg, Real.exp_log (div_pos hka hke)]
    have he2 : Real.exp (-ka * (Real.log (ka / ke) / (ka - ke))) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hke0 : ke ≠ 0 := ne_of_gt hke
    rw [div_eq_div_iff he2 hke0] at hratio
    linarith

/-! ### Suite 3: Exact Bateman Derivative & Unique Stationary Peak at `t_max` (`Eq. 5`) -/

theorem solution_bateman_derivative_and_unique_peak :
    (∀ C ke ka eta : ℝ,
      HasDerivAt (asmConc C ke ka)
        (C * (-ke * Real.exp (-ke * eta) + ka * Real.exp (-ka * eta))) eta) ∧
    (∀ C ke ka : ℝ, 0 < ke → ke < ka →
      C * (-ke * Real.exp (-ke * asmTmax ke ka) + ka * Real.exp (-ka * asmTmax ke ka)) = 0) := by
  refine ⟨?_, ?_⟩
  · intro C ke ka eta
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-ke * t)) (Real.exp (-ke * eta) * (-ke)) eta := by
      have hl : HasDerivAt (fun t : ℝ => -ke * t) (-ke) eta := by
        simpa using (hasDerivAt_id eta).const_mul (-ke)
      exact hl.exp
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-ka * t)) (Real.exp (-ka * eta) * (-ka)) eta := by
      have hl : HasDerivAt (fun t : ℝ => -ka * t) (-ka) eta := by
        simpa using (hasDerivAt_id eta).const_mul (-ka)
      exact hl.exp
    have hsub := h1.sub h2
    have hmul := hsub.const_mul C
    exact hmul.congr_deriv (by ring)
  · intro C ke ka hke hlt
    have heq := (solution_bateman_asm_positivity_and_tmax.2.2 ke ka hke hlt).2
    rw [← heq]
    ring

/-! ### Suite 4: Bateman AUC Positivity & Split-Dose Chronotherapy Area Invariance (`Eqs. 5-6`) -/

theorem solution_split_dose_chronotherapy_auc_invariance :
    (∀ C ke ka : ℝ, 0 < C → 0 < ke → ke < ka →
      0 < asmAUC C ke ka ∧ asmAUC C ke ka = C * (ka - ke) / (ke * ka)) ∧
    -- Total cycle suppression AUC is invariant to morning/evening split fraction `f`!
    (∀ a f1 f2 C ke ka : ℝ,
      splitDoseTotalSuppressionAUC a f1 C ke ka = -a * asmAUC C ke ka ∧
      splitDoseTotalSuppressionAUC a f1 C ke ka = splitDoseTotalSuppressionAUC a f2 C ke ka) := by
  refine ⟨?_, fun a f1 f2 C ke ka => by unfold splitDoseTotalSuppressionAUC; constructor <;> ring⟩
  intro C ke ka hC hke hlt
  have hka : 0 < ka := lt_trans hke hlt
  unfold asmAUC
  have heq : C * (1 / ke - 1 / ka) = C * (ka - ke) / (ke * ka) := by
    field_simp [ne_of_gt hke, ne_of_gt hka]
  rw [heq]
  exact ⟨div_pos (mul_pos hC (sub_pos.mpr hlt)) (mul_pos hke hka), rfl⟩

/-! ### Suite 5: Verbatim Audit of Acausal Pre-Dose Negativity in `Eqs. (5)-(6)` (`PMC12891084.xml`) -/

theorem solution_verbatim_audit_eq5_acausal_negativity :
    -- Without Heaviside gating `eta >= 0`, Eq. (5) becomes STRICTLY NEGATIVE for every pre-dose time `eta < 0`,
    -- which flips Eq. (6)'s anti-seizure suppression `-a * ASM` into pro-convulsant excitation (`> 0`)!
    (∀ C ke ka eta : ℝ, 0 < C → 0 < ke → ke < ka → eta < 0 →
      asmConc C ke ka eta < 0) ∧
    (∀ a C ke ka eta : ℝ, 0 < a → 0 < C → 0 < ke → ke < ka → eta < 0 →
      0 < -a * asmConc C ke ka eta) := by
  have hneg : ∀ C ke ka eta : ℝ, 0 < C → 0 < ke → ke < ka → eta < 0 →
      asmConc C ke ka eta < 0 := by
    intro C ke ka eta hC hke hlt heta
    unfold asmConc
    have hexp : Real.exp (-ke * eta) < Real.exp (-ka * eta) := Real.exp_lt_exp.mpr (by nlinarith)
    exact mul_neg_of_pos_of_neg hC (sub_neg.mpr hexp)
  refine ⟨hneg, ?_⟩
  intro a C ke ka eta ha hC hke hlt heta
  have h := hneg C ke ka eta hC hke hlt heta
  nlinarith

end

end BioProblems.AntiSeizureChronotherapyHopfNetwork
