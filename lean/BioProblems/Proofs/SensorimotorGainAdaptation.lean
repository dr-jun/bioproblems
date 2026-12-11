import BioProblems.Statements.SensorimotorGainAdaptation

/-!
# Verified Proofs for Zebrafish Closed-Loop Visuomotor Feedback Gain Adaptation

Machine-checked Lean 4 proofs for Ahrens, Li, Orger, Robson, Schier, Engert & Portugues (2012),
*Nature* 485(7399):471–477 (`PMC3618960`):
1. Zero-drift motor recalibration `m*(g) = v₀ / g`, monotonicity, sensitivity, and convexity
   (`solution_zero_drift_motor_recalibration`).
2. Proportional visual-error adaptation ODE, exact exponential convergence, monotonicity, and
   quadratic error contraction (`solution_exponential_adaptation_convergence`).
3. Exact gain-switch transient asymmetry ratio `g_high / g_low`, periodic cycle drift
   conservation, and Methods 1 experimental gain-ratio bounds
   (`solution_gain_switch_transient_ratio`).
-/

namespace BioProblems.Proofs.SensorimotorGainAdaptation

open BioProblems.Statements.SensorimotorGainAdaptation

theorem solution_zero_drift_motor_recalibration : TargetZeroDriftMotorRecalibration := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v0 g m
    unfold virtualFishVelocity stimulusVelocity
    ring
  · intro v0 g hv0 hg
    refine ⟨div_pos hv0 hg, ?_⟩
    intro m
    unfold stimulusVelocity optimalMotorDrive
    have hgne : g ≠ 0 := ne_of_gt hg
    constructor
    · intro h
      have hgm : g * m = v0 := by linarith
      calc m = (g * m) / g := by field_simp [hgne]
        _ = v0 / g := by rw [hgm]
    · intro hm
      rw [hm]
      have hgm : g * (v0 / g) = v0 := by field_simp [hgne]
      linarith
  · intro v0 g m hg
    unfold stimulusVelocity optimalMotorDrive
    have hgne : g ≠ 0 := ne_of_gt hg
    constructor
    · constructor
      · intro h
        have hmul : g * m < g * (v0 / g) := mul_lt_mul_of_pos_left h hg
        have hcancel : g * (v0 / g) = v0 := by field_simp [hgne]
        linarith
      · intro h
        have hmul : g * m < v0 := by linarith
        exact (lt_div_iff₀ hg).2 (by linarith)
    · constructor
      · intro h
        have hmul : g * (v0 / g) < g * m := mul_lt_mul_of_pos_left h hg
        have hcancel : g * (v0 / g) = v0 := by field_simp [hgne]
        linarith
      · intro h
        have hmul : v0 < g * m := by linarith
        exact (div_lt_iff₀ hg).2 (by linarith)
  · intro v0 gLow gHigh hv0 hgLow hlt
    unfold optimalMotorDrive
    exact div_lt_div_of_pos_left hv0 hgLow hlt
  · intro v0 g hg
    unfold optimalMotorDrive
    have hdiv : HasDerivAt (fun u : ℝ => v0 / u) ((0 * g - v0 * 1) / g ^ 2) g :=
      (hasDerivAt_const g v0).div (hasDerivAt_id g) (ne_of_gt hg)
    have hsimp : (0 * g - v0 * 1) / g ^ 2 = -v0 / g ^ 2 := by ring
    rwa [hsimp] at hdiv
  · intro v0 g1 g2 t hv0 hg1 hg2 ht0 ht1
    unfold optimalMotorDrive
    have h1t : 0 ≤ 1 - t := by linarith
    have hgmix_pos : 0 < t * g1 + (1 - t) * g2 := by
      rcases lt_or_eq_of_le ht0 with htpos | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos htpos hg1) (mul_nonneg h1t (le_of_lt hg2))
      · linarith
    have hdiff :
        t * (v0 / g1) + (1 - t) * (v0 / g2) - v0 / (t * g1 + (1 - t) * g2) =
          v0 * t * (1 - t) * (g1 - g2) ^ 2 / (g1 * g2 * (t * g1 + (1 - t) * g2)) := by
      have hg1ne : g1 ≠ 0 := ne_of_gt hg1
      have hg2ne : g2 ≠ 0 := ne_of_gt hg2
      have hmixne : t * g1 + (1 - t) * g2 ≠ 0 := ne_of_gt hgmix_pos
      field_simp [hg1ne, hg2ne, hmixne]
      ring
    have hnonneg :
        0 ≤ v0 * t * (1 - t) * (g1 - g2) ^ 2 / (g1 * g2 * (t * g1 + (1 - t) * g2)) :=
      div_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hv0) ht0) h1t) (sq_nonneg _))
        (le_of_lt (mul_pos (mul_pos hg1 hg2) hgmix_pos))
    linarith

private lemma adaptedStimulusError_eq (v0 g k m0 t : ℝ) (hg : 0 < g) :
    adaptedStimulusError v0 g k m0 t = stimulusVelocity v0 g m0 * Real.exp (-(k * g) * t) := by
  unfold adaptedStimulusError stimulusVelocity adaptedMotorTrajectory optimalMotorDrive
  have hgne : g ≠ 0 := ne_of_gt hg
  field_simp [hgne]
  ring

theorem solution_exponential_adaptation_convergence : TargetExponentialAdaptationConvergence := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v0 g k m0
    unfold adaptedMotorTrajectory
    simp
  · intro v0 g k m0 t hg
    unfold adaptedMotorTrajectory
    have hlin : HasDerivAt (fun s : ℝ => -(k * g) * s) (-(k * g)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(k * g))
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(k * g) * s))
        (Real.exp (-(k * g) * t) * (-(k * g))) t :=
      hlin.exp
    have hmul : HasDerivAt
        (fun s : ℝ => (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * s))
        ((m0 - optimalMotorDrive v0 g) * (Real.exp (-(k * g) * t) * (-(k * g)))) t :=
      hexp.const_mul (m0 - optimalMotorDrive v0 g)
    have hadd : HasDerivAt
        (fun s : ℝ => optimalMotorDrive v0 g +
          (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * s))
        ((m0 - optimalMotorDrive v0 g) * (Real.exp (-(k * g) * t) * (-(k * g)))) t :=
      hmul.const_add (optimalMotorDrive v0 g)
    have hderiv_eq :
        (m0 - optimalMotorDrive v0 g) * (Real.exp (-(k * g) * t) * (-(k * g))) =
          k * adaptedStimulusError v0 g k m0 t := by
      rw [adaptedStimulusError_eq v0 g k m0 t hg]
      unfold stimulusVelocity optimalMotorDrive
      have hgne : g ≠ 0 := ne_of_gt hg
      field_simp [hgne]
      ring
    rwa [hderiv_eq] at hadd
  · intro v0 g k m0 t hg
    exact adaptedStimulusError_eq v0 g k m0 t hg
  · intro v0 g k m0 hg hk
    have hkg_neg : -(k * g) < 0 := neg_lt_zero.mpr (mul_pos hk hg)
    have hlin_bot : Filter.Tendsto (fun t : ℝ => -(k * g) * t) Filter.atTop Filter.atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg hkg_neg
    have hexp_zero : Filter.Tendsto (fun t : ℝ => Real.exp (-(k * g) * t))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hlin_bot
    constructor
    · have h1 := hexp_zero.const_mul (m0 - optimalMotorDrive v0 g)
      have h2 := h1.const_add (optimalMotorDrive v0 g)
      simpa [adaptedMotorTrajectory] using h2
    · have h1 := hexp_zero.const_mul (stimulusVelocity v0 g m0)
      have hfun : (fun t : ℝ => adaptedStimulusError v0 g k m0 t) =
          (fun t : ℝ => stimulusVelocity v0 g m0 * Real.exp (-(k * g) * t)) := by
        funext t
        exact adaptedStimulusError_eq v0 g k m0 t hg
      rw [hfun]
      simpa using h1
  · intro v0 g k m0 hg hk
    have hkg : 0 < k * g := mul_pos hk hg
    constructor
    · intro hlt
      have hdiff_neg : m0 - optimalMotorDrive v0 g < 0 := sub_neg.mpr hlt
      constructor
      · intro t1 t2 ht12
        unfold adaptedMotorTrajectory
        have hexp_lt : Real.exp (-(k * g) * t2) < Real.exp (-(k * g) * t1) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        have hmul_lt :
            (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * t1) <
              (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * t2) :=
          mul_lt_mul_of_neg_left hexp_lt hdiff_neg
        linarith
      · intro t ht
        unfold adaptedMotorTrajectory
        have hexp_pos : 0 < Real.exp (-(k * g) * t) := Real.exp_pos _
        have hexp_lt1 : Real.exp (-(k * g) * t) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith)
        have h1 : (m0 - optimalMotorDrive v0 g) * 1 <
            (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * t) :=
          mul_lt_mul_of_neg_left hexp_lt1 hdiff_neg
        have h2 : (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * t) < 0 :=
          mul_neg_of_neg_of_pos hdiff_neg hexp_pos
        constructor <;> linarith
    · intro hgt
      have hdiff_pos : 0 < m0 - optimalMotorDrive v0 g := sub_pos.mpr hgt
      constructor
      · intro t1 t2 ht12
        unfold adaptedMotorTrajectory
        have hexp_lt : Real.exp (-(k * g) * t2) < Real.exp (-(k * g) * t1) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        have hmul_lt :
            (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * t2) <
              (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * t1) :=
          mul_lt_mul_of_pos_left hexp_lt hdiff_pos
        linarith
      · intro t ht
        unfold adaptedMotorTrajectory
        have hexp_pos : 0 < Real.exp (-(k * g) * t) := Real.exp_pos _
        have hexp_lt1 : Real.exp (-(k * g) * t) < 1 :=
          Real.exp_lt_one_iff.mpr (by nlinarith)
        have h1 : 0 < (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * t) :=
          mul_pos hdiff_pos hexp_pos
        have h2 : (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * t) <
            (m0 - optimalMotorDrive v0 g) * 1 :=
          mul_lt_mul_of_pos_left hexp_lt1 hdiff_pos
        constructor <;> linarith
  · intro v0 g k m0 t
    unfold adaptedMotorTrajectory
    have hexp_sq : (Real.exp (-(k * g) * t)) ^ 2 = Real.exp (-(2 * k * g) * t) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc (optimalMotorDrive v0 g +
            (m0 - optimalMotorDrive v0 g) * Real.exp (-(k * g) * t) -
            optimalMotorDrive v0 g) ^ 2
        = (m0 - optimalMotorDrive v0 g) ^ 2 * (Real.exp (-(k * g) * t)) ^ 2 := by ring
      _ = (m0 - optimalMotorDrive v0 g) ^ 2 * Real.exp (-(2 * k * g) * t) := by rw [hexp_sq]

private lemma gainSwitch_up_eq (v0 gLow gHigh : ℝ) (hgLow : 0 < gLow) :
    gainSwitchStimulusError v0 gLow gHigh = -v0 * (gHigh / gLow - 1) := by
  unfold gainSwitchStimulusError stimulusVelocity optimalMotorDrive
  have hne : gLow ≠ 0 := ne_of_gt hgLow
  field_simp [hne]
  ring

private lemma gainSwitch_down_eq (v0 gLow gHigh : ℝ) (hgHigh : 0 < gHigh) :
    gainSwitchStimulusError v0 gHigh gLow = v0 * (1 - gLow / gHigh) := by
  unfold gainSwitchStimulusError stimulusVelocity optimalMotorDrive
  have hne : gHigh ≠ 0 := ne_of_gt hgHigh
  field_simp [hne]

private lemma gainSwitch_abs_ratio_eq (v0 gLow gHigh : ℝ)
    (hv0 : 0 < v0) (hgLow : 0 < gLow) (hlt : gLow < gHigh) :
    |gainSwitchStimulusError v0 gLow gHigh| / |gainSwitchStimulusError v0 gHigh gLow| =
      gHigh / gLow := by
  have hgHigh : 0 < gHigh := lt_trans hgLow hlt
  have hup_eq := gainSwitch_up_eq v0 gLow gHigh hgLow
  have hdown_eq := gainSwitch_down_eq v0 gLow gHigh hgHigh
  have hratio_gt1 : 1 < gHigh / gLow := (one_lt_div hgLow).2 hlt
  have hratio_lt1 : gLow / gHigh < 1 := (div_lt_one hgHigh).2 hlt
  have hup_neg : gainSwitchStimulusError v0 gLow gHigh < 0 := by
    rw [hup_eq]
    have : 0 < gHigh / gLow - 1 := sub_pos.mpr hratio_gt1
    nlinarith
  have hdown_pos : 0 < gainSwitchStimulusError v0 gHigh gLow := by
    rw [hdown_eq]
    exact mul_pos hv0 (sub_pos.mpr hratio_lt1)
  rw [abs_of_neg hup_neg, abs_of_pos hdown_pos, hup_eq, hdown_eq]
  have hv0ne : v0 ≠ 0 := ne_of_gt hv0
  have hgLne : gLow ≠ 0 := ne_of_gt hgLow
  have hgHne : gHigh ≠ 0 := ne_of_gt hgHigh
  have hdiffne : gHigh - gLow ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
  field_simp [hv0ne, hgLne, hgHne, hdiffne]

theorem solution_gain_switch_transient_ratio : TargetGainSwitchTransientRatio := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v0 gLow gHigh k hv0 hgLow hlt hk
    have hgHigh : 0 < gHigh := lt_trans hgLow hlt
    have hv0ne : v0 ≠ 0 := ne_of_gt hv0
    have hgLne : gLow ≠ 0 := ne_of_gt hgLow
    have hgHne : gHigh ≠ 0 := ne_of_gt hgHigh
    have hkne : k ≠ 0 := ne_of_gt hk
    refine ⟨?_, ?_, ?_⟩
    · unfold optimalMotorDrive
      field_simp [hv0ne, hgLne, hgHne]
    · unfold adaptationTimeConstant
      field_simp [hkne, hgLne, hgHne]
    · unfold adaptationTimeConstant
      exact one_div_lt_one_div_of_lt (mul_pos hk hgLow) (mul_lt_mul_of_pos_left hlt hk)
  · intro v0 gLow gHigh hv0 hgLow hlt
    have hgHigh : 0 < gHigh := lt_trans hgLow hlt
    have hup_eq := gainSwitch_up_eq v0 gLow gHigh hgLow
    have hdown_eq := gainSwitch_down_eq v0 gLow gHigh hgHigh
    have hratio_gt1 : 1 < gHigh / gLow := (one_lt_div hgLow).2 hlt
    have hratio_lt1 : gLow / gHigh < 1 := (div_lt_one hgHigh).2 hlt
    refine ⟨hup_eq, ?_, hdown_eq, ?_⟩
    · rw [hup_eq]
      have : 0 < gHigh / gLow - 1 := sub_pos.mpr hratio_gt1
      nlinarith
    · rw [hdown_eq]
      exact mul_pos hv0 (sub_pos.mpr hratio_lt1)
  · intro v0 gLow gHigh hv0 hgLow hlt
    have hratio := gainSwitch_abs_ratio_eq v0 gLow gHigh hv0 hgLow hlt
    have hgHigh : 0 < gHigh := lt_trans hgLow hlt
    have hdown_pos : 0 < |gainSwitchStimulusError v0 gHigh gLow| := by
      rw [gainSwitch_down_eq v0 gLow gHigh hgHigh]
      have hpos : 0 < v0 * (1 - gLow / gHigh) :=
        mul_pos hv0 (sub_pos.mpr ((div_lt_one hgHigh).2 hlt))
      rwa [abs_of_pos hpos]
    refine ⟨hratio, ?_⟩
    have hgt1 : 1 < |gainSwitchStimulusError v0 gLow gHigh| /
        |gainSwitchStimulusError v0 gHigh gLow| := by
      rw [hratio]
      exact (one_lt_div hgLow).2 hlt
    exact (one_lt_div hdown_pos).1 hgt1
  · intro v0 gLow gHigh k hgLow hgHigh hk
    unfold gainSwitchStimulusError stimulusVelocity optimalMotorDrive adaptationTimeConstant
    have hgLne : gLow ≠ 0 := ne_of_gt hgLow
    have hgHne : gHigh ≠ 0 := ne_of_gt hgHigh
    have hkne : k ≠ 0 := ne_of_gt hk
    field_simp [hgLne, hgHne, hkne]
    ring
  · intro v0 gLow gHigh hv0 hgLow hge2 hle5
    have hlt : gLow < gHigh := by linarith
    have hgHigh : 0 < gHigh := lt_trans hgLow hlt
    have hratio := gainSwitch_abs_ratio_eq v0 gLow gHigh hv0 hgLow hlt
    have hR_ge2 : 2 ≤ gHigh / gLow := (le_div_iff₀ hgLow).2 (by linarith)
    have hR_le5 : gHigh / gLow ≤ 5 := (div_le_iff₀ hgLow).2 (by linarith)
    have hinv_ge : 1 / 5 ≤ gLow / gHigh := (le_div_iff₀ hgHigh).2 (by linarith)
    have hinv_le : gLow / gHigh ≤ 1 / 2 := (div_le_iff₀ hgHigh).2 (by linarith)
    have hup_abs : |gainSwitchStimulusError v0 gLow gHigh| = v0 * (gHigh / gLow - 1) := by
      rw [gainSwitch_up_eq v0 gLow gHigh hgLow]
      have hneg : -v0 * (gHigh / gLow - 1) < 0 := by nlinarith
      rw [abs_of_neg hneg]
      ring
    have hdown_abs : |gainSwitchStimulusError v0 gHigh gLow| = v0 * (1 - gLow / gHigh) := by
      rw [gainSwitch_down_eq v0 gLow gHigh hgHigh]
      have hpos : 0 < v0 * (1 - gLow / gHigh) := by nlinarith
      exact abs_of_pos hpos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · rw [hup_abs]; nlinarith
    · rw [hup_abs]; nlinarith
    · rw [hdown_abs]; nlinarith
    · rw [hdown_abs]; nlinarith

end BioProblems.Proofs.SensorimotorGainAdaptation
