import BioProblems.Statements.AntiAmyloidTauBiomarkerQSP

/-!
# Formal Proofs for Anti-Amyloid QSP Effects on Tau Biomarkers and Cortical Circuits

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim audit (`Eq. 7` baseline normalization residual `+1211/300000` and missing parentheses on
`Ab_oligo*(t)`) for Geerts, Short, Grant, and van der Graaf (2026, *Front. Pharmacol.* 17:1813290,
`PMC13172624.xml`).
-/

namespace BioProblems.AntiAmyloidTauBiomarkerQSP

noncomputable section

/-! ### Suite 1: Synaptic Conductance Baseline Exactness & Physical Positivity Domains (`Eqs. 2-6`) -/

theorem solution_synaptic_conductance_positivity_domains :
    (∀ gBase : ℝ,
      gAMPA gBase 1 = gBase ∧ gGABA gBase 1 = gBase ∧
      gKpyr gBase 1 = gBase ∧ gKint gBase 1 = gBase ∧ gKtau gBase 1 = gBase) ∧
    (∀ gBase s : ℝ, 0 < gBase →
      (0 < gAMPA gBase s ↔ -4 < s) ∧
      (0 < gGABA gBase s ↔ s < 6) ∧
      (0 < gKpyr gBase s ↔ s < 11) ∧
      (0 < gKint gBase s ↔ -4 < s) ∧
      (0 < gKtau gBase s ↔ s < 21)) ∧
    (∀ gBase : ℝ, gGABA gBase 6 = 0 ∧ gKpyr gBase 11 = 0 ∧ gKtau gBase 21 = 0) := by
  refine ⟨fun gBase => by unfold gAMPA gGABA gKpyr gKint gKtau; norm_num, ?_,
    fun gBase => by unfold gGABA gKpyr gKtau; norm_num⟩
  intro gBase s hg
  unfold gAMPA gGABA gKpyr gKint gKtau
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩

/-! ### Suite 2: Excitatory-to-Inhibitory (`E/I`) Hyperexcitability Ratio, Monotonicity & Convexity -/

theorem solution_excitatory_inhibitory_ratio_hyperexcitability :
    (∀ s : ℝ, s ≠ 6 → eiRatioRel s = (4 + s) / (6 - s)) ∧
    (eiRatioRel 1 = 1 ∧ eiRatioRel 2 = 3 / 2) ∧
    (∀ s1 s2 : ℝ, s1 < s2 → s2 < 6 → eiRatioRel s1 < eiRatioRel s2) ∧
    (∀ s1 s2 : ℝ, s1 < 6 → s2 < 6 → s1 ≠ s2 →
      eiRatioRel ((s1 + s2) / 2) < (eiRatioRel s1 + eiRatioRel s2) / 2) := by
  have hform : ∀ s : ℝ, s ≠ 6 → eiRatioRel s = (4 + s) / (6 - s) := by
    intro s hs
    unfold eiRatioRel
    have h6 : 6 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    have hd : 1 - (s - 1) / 5 ≠ 0 := by intro h; apply h6; linarith
    rw [div_eq_div_iff hd h6]
    ring
  refine ⟨hform, by unfold eiRatioRel; norm_num, ?_, ?_⟩
  · intro s1 s2 h12 h26
    have h16 : s1 < 6 := lt_trans h12 h26
    rw [hform s1 (ne_of_lt h16), hform s2 (ne_of_lt h26)]
    rw [div_lt_div_iff₀ (sub_pos.mpr h16) (sub_pos.mpr h26)]
    nlinarith
  · intro s1 s2 h16 h26 hne
    have hm6 : (s1 + s2) / 2 < 6 := by linarith
    rw [hform s1 (ne_of_lt h16), hform s2 (ne_of_lt h26), hform ((s1 + s2) / 2) (ne_of_lt hm6)]
    have d1 : 0 < 6 - s1 := sub_pos.mpr h16
    have d2 : 0 < 6 - s2 := sub_pos.mpr h26
    have dm : 0 < 6 - (s1 + s2) / 2 := sub_pos.mpr hm6
    have h12 : 0 < 12 - s1 - s2 := by linarith
    have hdiff : ((4 + s1) / (6 - s1) + (4 + s2) / (6 - s2)) / 2 -
        (4 + (s1 + s2) / 2) / (6 - (s1 + s2) / 2) =
        5 * (s1 - s2) ^ 2 / ((6 - s1) * (6 - s2) * (12 - s1 - s2)) := by
      have hd1 : 6 - s1 ≠ 0 := ne_of_gt d1
      have hd2 : 6 - s2 ≠ 0 := ne_of_gt d2
      have h12ne : 12 - s1 - s2 ≠ 0 := ne_of_gt h12
      rw [show (6 : ℝ) - (s1 + s2) / 2 = (12 - s1 - s2) / 2 by ring]
      field_simp [hd1, hd2, h12ne]
      ring
    have hpos : 0 < 5 * (s1 - s2) ^ 2 / ((6 - s1) * (6 - s2) * (12 - s1 - s2)) := by
      have hsq : 0 < (s1 - s2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      positivity
    linarith

/-! ### Suite 3: p-tau181 Monomer Affine Reduction & Exact Sensitivity Hierarchy (`Eq. 7`) -/

theorem solution_ptau_monomer_affine_reduction_and_sensitivities :
    (∀ p : PtauParams, ∀ m o pr pl : ℝ, p.c5 ≠ 0 →
      ptauRatio p m o pr pl =
        (p.c1 + p.c2 * (p.c3 + 2 * p.c4)) - (p.c2 * p.c4 / p.c5) * m +
          (p.c2 * p.c6) * o + (p.c2 * p.c7) * pr + (p.c2 * p.c8) * pl) ∧
    (let p := publishedPtauParams
     p.c2 * p.c7 = 7685 / 10000 ∧
     p.c2 * p.c6 = 2279 / 10000 ∧
     p.c2 * p.c8 = -212 / 10000 ∧
     -(p.c2 * p.c4 / p.c5) = -1219 / 300000 ∧
     |-(p.c2 * p.c4 / p.c5)| < |p.c2 * p.c8| ∧
     |p.c2 * p.c8| < |p.c2 * p.c6| ∧
     |p.c2 * p.c6| < |p.c2 * p.c7|) := by
  refine ⟨?_, ?_⟩
  · intro p m o pr pl hc5
    unfold ptauRatio
    field_simp [hc5]; ring
  · dsimp only
    unfold publishedPtauParams
    norm_num

/-! ### Suite 4: Anti-Amyloid Species Clearance Counterfactuals (`Eq. 7`) -/

theorem solution_anti_amyloid_clearance_counterfactuals :
    (let p := publishedPtauParams
     let base := ptauRatio p 1 1 1 1
     -- Complete protofibril clearance (`Ab_proto* = 0`) drops p-tau181 by 0.7685
     ptauRatio p 1 1 0 1 = base - 7685 / 10000 ∧
     ptauRatio p 1 1 0 1 = 70661 / 300000 ∧
     -- Complete oligomer clearance (`Ab_oligo* = 0`) drops p-tau181 by 0.2279
     ptauRatio p 1 0 1 1 = base - 2279 / 10000 ∧
     -- Pure plaque clearance (`Ab_plaque* = 0`) slightly elevates p-tau181 by +0.0212
     ptauRatio p 1 1 1 0 = base + 212 / 10000 ∧
     -- Joint oligomer + protofibril clearance (`Ab_oligo* = Ab_proto* = 0`) drops p-tau181 below 1% of baseline
     ptauRatio p 1 0 0 1 = 2291 / 300000 ∧
     0 < ptauRatio p 1 0 0 1 ∧ ptauRatio p 1 0 0 1 < 1 / 100) := by
  dsimp only
  unfold ptauRatio publishedPtauParams
  norm_num

/-! ### Suite 5: Verbatim Audit of `Eq. (7)` Baseline Gap & Missing Parentheses (`PMC13172624.xml`) -/

theorem solution_verbatim_audit_eq7_baseline_gap_and_syntax :
    -- Verbatim Audit 1: at t = 0 (`Ab_X*(0) = 1`), Eq. (7) yields 301211/300000 != 1 (+1211/300000 residual)
    (ptauRatio publishedPtauParams 1 1 1 1 - 1 = 1211 / 300000 ∧
      ptauRatio publishedPtauParams 1 1 1 1 ≠ 1 ∧
      ptauRatio { publishedPtauParams with c1 := 242389 / 300000 } 1 1 1 1 = 1) ∧
    -- Verbatim Audit 2: literal `C6 * Ab_oligo * t` (missing parentheses on `(t)`) adds `0.2279 * (t - 1)` drift
    (∀ m o t pr pl : ℝ,
      ptauRatioLiteralTime publishedPtauParams m o t pr pl -
        ptauRatio publishedPtauParams m o pr pl = (2279 / 10000) * o * (t - 1)) ∧
    -- Concrete 10-year witness: spurious +2.0511 elevation (tripling baseline p-tau181)
    (ptauRatioLiteralTime publishedPtauParams 1 1 10 1 1 -
        ptauRatio publishedPtauParams 1 1 1 1 = 20511 / 10000) := by
  refine ⟨by unfold ptauRatio publishedPtauParams; norm_num, ?_,
    by unfold ptauRatioLiteralTime ptauRatio publishedPtauParams; norm_num⟩
  intro m o t pr pl
  unfold ptauRatioLiteralTime ptauRatio publishedPtauParams
  ring

end

end BioProblems.AntiAmyloidTauBiomarkerQSP
