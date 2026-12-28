import BioProblems.Statements.NeuronalAvalancheCriticalScaling

/-!
# Formal Proofs for Scaling Properties of Neuronal Avalanches in Critical Cortical Dynamics

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering critical power-law scaling & exact truncated mean `E[s | 1 <= s <= S] = sqrt(S)` via FTC,
rate stationarity & Omori-law temporal clustering, finite-size spatial scaling duality `d_F = -1 / b`,
60-electrode cornerless MEA geometry & time-scale separation, and 4 verbatim published errata audited
directly against `arXiv:0912.5369` for Plenz & Chialvo (2009).
-/

namespace BioProblems.NeuronalAvalancheCriticalScaling

noncomputable section

/-! ### Suite 1: Critical Power-Law (`alpha = -3/2`) & Exact Truncated Moment Scaling -/

theorem solution_powerlaw_scaling_and_truncation_moments :
    (∀ γ smin c s : ℝ, 0 < smin → 0 < c → 0 < s →
      powerLawPDF γ smin (c * s) = c ^ (-γ) * powerLawPDF γ smin s) ∧
    (∀ S : ℝ, 1 < S →
      (∫ s in (1 : ℝ)..S, s ^ (-(3 / 2 : ℝ)) = truncNorm32 S) ∧
      (∫ s in (1 : ℝ)..S, s * s ^ (-(3 / 2 : ℝ)) = truncFirstMom32 S) ∧
      truncMean32 S = Real.sqrt S) ∧
    Filter.Tendsto (fun S : ℝ => Real.sqrt S) Filter.atTop Filter.atTop := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ smin c s hsmin hc hs
    unfold powerLawPDF
    have hmul : c * s / smin = c * (s / smin) := by ring
    rw [hmul, Real.mul_rpow (le_of_lt hc) (by positivity)]
    ring
  · intro S hS
    have hS0 : 0 < S := by linarith
    have h0nmem : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) S := by
      rw [Set.uIcc_of_le (le_of_lt hS)]
      intro hmem; linarith [hmem.1]
    have hI1 : ∫ s in (1 : ℝ)..S, s ^ (-(3 / 2 : ℝ)) = truncNorm32 S := by
      rw [integral_rpow (Or.inr ⟨by norm_num, h0nmem⟩)]
      unfold truncNorm32
      have h1 : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
      rw [h1, Real.one_rpow]
      ring
    have hI2 : ∫ s in (1 : ℝ)..S, s * s ^ (-(3 / 2 : ℝ)) = truncFirstMom32 S := by
      have hcongr : ∀ s ∈ Set.uIcc (1 : ℝ) S, s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
        intro s hs
        rw [Set.uIcc_of_le (le_of_lt hS)] at hs
        have hs0 : 0 < s := by linarith [hs.1]
        conv_lhs => arg 1; rw [← Real.rpow_one s]
        rw [← Real.rpow_add hs0]
        norm_num
      rw [intervalIntegral.integral_congr hcongr]
      rw [integral_rpow (Or.inr ⟨by norm_num, h0nmem⟩)]
      unfold truncFirstMom32
      have h1 : -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) := by norm_num
      rw [h1, Real.one_rpow]
      ring
    have hmean : truncMean32 S = Real.sqrt S := by
      unfold truncMean32 truncFirstMom32 truncNorm32
      rw [Real.sqrt_eq_rpow]
      have hS12 : 0 < S ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hS0 _
      have hS12_gt1 : 1 < S ^ (1 / 2 : ℝ) := Real.one_lt_rpow hS (by norm_num)
      have hneg : S ^ (-(1 / 2 : ℝ)) = (S ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg (le_of_lt hS0) (1 / 2)
      rw [hneg]
      have hne1 : S ^ (1 / 2 : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : S ^ (1 / 2 : ℝ) ≠ 0 := ne_of_gt hS12
      field_simp [hne1, hne2]
    exact ⟨hI1, hI2, hmean⟩
  · rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 0 b ^ 2, fun x hx => ?_⟩
    have hmb : 0 ≤ max 0 b := le_max_left 0 b
    calc b ≤ max 0 b := le_max_right 0 b
      _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq hmb).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx

/-! ### Suite 2: Rate Stationarity Collapse & Omori-Law Temporal Clustering (`Figs. 2-3`) -/

theorem solution_stationarity_and_omori_scaling :
    (∀ (r η : ℝ → ℝ) (s0 t : ℝ), r s0 ≠ 0 → rescaledRate r η s0 t = η t) ∧
    (∃ (lam1 lam2 : ℝ → ℝ) (t1 t2 : ℝ),
      lam1 t1 / (lam1 t1 + lam1 t2) ≠ lam2 t1 / (lam2 t1 + lam2 t2)) ∧
    (∀ c p a dt : ℝ, 0 < a → dt ≠ 0 →
      omoriRate c p (a * dt) = a ^ (-p) * omoriRate c p dt ∧
      omoriRate c p (-dt) = omoriRate c p dt) ∧
    (∀ c t1 t2 : ℝ, 0 < t1 → t1 ≤ t2 →
      ∫ t in t1..t2, omoriRate c 1 t = c * Real.log (t2 / t1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r η s0 t hr
    unfold rescaledRate
    field_simp [hr]
  · refine ⟨fun t => if t = 0 then 1 else 1, fun t => if t = 0 then 1 else 3, 0, 1, ?_⟩
    norm_num
  · intro c p a dt ha _hdt
    unfold omoriRate
    refine ⟨?_, by simp [abs_neg]⟩
    rw [abs_mul, abs_of_pos ha, Real.mul_rpow (le_of_lt ha) (abs_nonneg dt)]
    ring
  · intro c t1 t2 ht1 h12
    have h0nmem : (0 : ℝ) ∉ Set.uIcc t1 t2 := by
      rw [Set.uIcc_of_le h12]
      intro hmem; linarith [hmem.1]
    have hcongr : ∀ t ∈ Set.uIcc t1 t2, omoriRate c 1 t = c * t⁻¹ := by
      intro t ht
      rw [Set.uIcc_of_le h12] at ht
      have ht0 : 0 < t := lt_of_lt_of_le ht1 ht.1
      unfold omoriRate
      rw [abs_of_pos ht0, Real.rpow_neg_one]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ht1 (lt_of_lt_of_le ht1 h12)]

/-! ### Suite 3: Finite-Size Spatial Scaling Duality & Fractal Dimension (`Fig. 4`, `p. 6`) -/

theorem solution_finite_size_scaling_and_fractal_duality :
    (∀ b dF L s0 : ℝ, b < 0 → 0 < dF → 0 < L → 0 < s0 →
      dF = -1 / b → scaleVarL b L s0 = (scaleVarS dF L s0) ^ b) ∧
    (∀ dF L s0 lam : ℝ, 0 < dF → 0 < L → 0 < s0 → 0 < lam →
      scaleVarS dF (lam * L) (lam ^ dF * s0) = scaleVarS dF L s0 ∧
      scaleVarL (-1 / dF) (lam * L) (lam ^ dF * s0) = scaleVarL (-1 / dF) L s0) ∧
    (∀ b dF L s0 : ℝ, b < 0 → 0 < dF → 1 < L → 0 < s0 →
      scaleVarL b L s0 = (scaleVarS dF L s0) ^ b → dF = -1 / b) ∧
    (1 < witnessPlenzChialvo2009.dFND ∧ witnessPlenzChialvo2009.dFND < 2 ∧
      1 < witnessPlenzChialvo2009.dFD ∧ witnessPlenzChialvo2009.dFD < 2 ∧
      1 < witnessPlenzChialvo2009.dFElecND ∧ witnessPlenzChialvo2009.dFElecND < 2) := by
  refine ⟨?_, ?_, ?_, by unfold witnessPlenzChialvo2009; norm_num⟩
  · intro b dF L s0 hb _hdF hL hs0 heq
    unfold scaleVarL scaleVarS
    rw [Real.div_rpow (le_of_lt hs0) (le_of_lt (Real.rpow_pos_of_pos hL dF)),
      ← Real.rpow_mul (le_of_lt hL)]
    have hprod : dF * b = -1 := by rw [heq]; field_simp [ne_of_lt hb]
    rw [hprod, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  · intro dF L s0 lam hdF hL hs0 hlam
    have hLlam : 0 < lam * L := mul_pos hlam hL
    have hpow : 0 < lam ^ dF := Real.rpow_pos_of_pos hlam dF
    refine ⟨?_, ?_⟩
    · unfold scaleVarS
      rw [Real.mul_rpow (le_of_lt hlam) (le_of_lt hL)]
      have hne : lam ^ dF ≠ 0 := ne_of_gt hpow
      have hLn : L ^ dF ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hL dF)
      field_simp [hne, hLn]
    · unfold scaleVarL
      rw [Real.mul_rpow (le_of_lt hpow) (le_of_lt hs0), ← Real.rpow_mul (le_of_lt hlam)]
      have hprod : dF * (-1 / dF) = -1 := by field_simp [ne_of_gt hdF]
      rw [hprod, Real.rpow_neg_one]
      have hne : lam ≠ 0 := ne_of_gt hlam
      field_simp [hne]
  · intro b dF L s0 hb _hdF hL1 hs0 heq
    have hL0 : 0 < L := by linarith
    unfold scaleVarL scaleVarS at heq
    rw [Real.div_rpow (le_of_lt hs0) (le_of_lt (Real.rpow_pos_of_pos hL0 dF)),
      ← Real.rpow_mul (le_of_lt hL0)] at heq
    have hs0b : s0 ^ b ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hs0 b)
    have hLdb : L ^ (dF * b) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hL0 _)
    have hLpow : L * L ^ (dF * b) = 1 := by
      have h1 : L * s0 ^ b * L ^ (dF * b) = s0 ^ b := by
        calc L * s0 ^ b * L ^ (dF * b)
            = s0 ^ b / L ^ (dF * b) * L ^ (dF * b) := by rw [heq]
          _ = s0 ^ b := div_mul_cancel₀ _ hLdb
      have h2 : (L * L ^ (dF * b)) * s0 ^ b = 1 * s0 ^ b := by linarith
      exact mul_right_cancel₀ hs0b h2
    have hlog : Real.log (L * L ^ (dF * b)) = 0 := by rw [hLpow, Real.log_one]
    rw [Real.log_mul (ne_of_gt hL0) hLdb, Real.log_rpow hL0] at hlog
    have hlogL : Real.log L ≠ 0 := ne_of_gt (Real.log_pos hL1)
    have hfac : (1 + dF * b) * Real.log L = 0 := by linarith
    have h1db : 1 + dF * b = 0 := (mul_eq_zero.mp hfac).resolve_right hlogL
    have hbne : b ≠ 0 := ne_of_lt hb
    field_simp [hbne]
    linarith

/-! ### Suite 4: 60-Electrode Cornerless MEA Geometry & Time-Scale Separation (`p. 3, 9`) -/

theorem solution_mea_geometry_and_timescale_separation :
    (cornerlessElectrodes witnessPlenzChialvo2009.meaGridN = 60 ∧
      exactSubregions witnessPlenzChialvo2009.meaGridN 4 = 25 ∧
      exactSubregions witnessPlenzChialvo2009.meaGridN 4 - 4 = 21 ∧
      witnessPlenzChialvo2009.nNonDriven + witnessPlenzChialvo2009.nDriven = 13) ∧
    (∀ dtMs : ℝ, witnessPlenzChialvo2009.dtMinMs ≤ dtMs →
      dtMs ≤ witnessPlenzChialvo2009.dtMaxMs →
      (33000 : ℝ) < (witnessPlenzChialvo2009.drivePeriodSec * 1000) / dtMs) ∧
    (|witnessPlenzChialvo2009.alphaND - (-3 / 2)| < 5 / 100 ∧
      |witnessPlenzChialvo2009.alphaD - (-3 / 2)| < 5 / 100) := by
  refine ⟨by unfold witnessPlenzChialvo2009 cornerlessElectrodes exactSubregions; norm_num, ?_,
    by unfold witnessPlenzChialvo2009; norm_num⟩
  intro dtMs hlo hhi
  unfold witnessPlenzChialvo2009 at hlo hhi ⊢
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-! ### Suite 5: Verbatim Published Errata Audit (`arXiv:0912.5369`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (p. 6): Missing minus sign in printed d_F = 1 / b (negative for every b < 0)
    ((∀ b : ℝ, b < 0 → 1 / b < 0 ∧ 0 < -1 / b) ∧
      1 / witnessPlenzChialvo2009.bND = -25 / 14 ∧
      -1 / witnessPlenzChialvo2009.bND = 25 / 14 ∧
      1 / witnessPlenzChialvo2009.bD = -5 / 3 ∧
      -1 / witnessPlenzChialvo2009.bD = 5 / 3) ∧
    -- Erratum 2 (p. 6): -1 / b_nd = 25/14 > 1.7 lies strictly outside d_F^nd = 1.6 +- 0.1
    (witnessPlenzChialvo2009.dFND + 1 / 10 < -1 / witnessPlenzChialvo2009.bND ∧
      witnessPlenzChialvo2009.dFD - 1 / 10 < -1 / witnessPlenzChialvo2009.bD ∧
      -1 / witnessPlenzChialvo2009.bD < witnessPlenzChialvo2009.dFD + 1 / 10) ∧
    -- Erratum 3 (p. 3): "by ~500%" vs exact relative increase 400% (5x ratio = 500% of baseline)
    ((witnessPlenzChialvo2009.rateHiHz - witnessPlenzChialvo2009.rateLoHz) /
        witnessPlenzChialvo2009.rateLoHz = 4 ∧
      witnessPlenzChialvo2009.rateHiHz / witnessPlenzChialvo2009.rateLoHz = 5 ∧
      witnessPlenzChialvo2009.rateLoHz * (1 + 5) = 6 / 5) ∧
    -- Erratum 4 (p. 9): Off-by-one fencepost subregion count 16 != 25 (and != 21 non-corner)
    (exactSubregions 8 4 = 25 ∧ fencepostSubregions 8 4 = 16 ∧
      exactSubregions 8 4 ≠ fencepostSubregions 8 4) := by
  refine ⟨⟨fun b hb => ⟨div_neg_of_pos_of_neg one_pos hb, div_pos_of_neg_of_neg (by norm_num) hb⟩,
    by unfold witnessPlenzChialvo2009; norm_num, by unfold witnessPlenzChialvo2009; norm_num,
    by unfold witnessPlenzChialvo2009; norm_num, by unfold witnessPlenzChialvo2009; norm_num⟩,
    by unfold witnessPlenzChialvo2009; norm_num,
    by unfold witnessPlenzChialvo2009; norm_num,
    by unfold exactSubregions fencepostSubregions; norm_num⟩

end

end BioProblems.NeuronalAvalancheCriticalScaling
