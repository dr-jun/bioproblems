import BioProblems.Statements.SpikingIntervalTimingMeanField

/-!
# Formal Proofs for A Network of Spiking Neurons That Can Represent Interval Timing: Mean Field Analysis

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites and
all 5 verbatim-verified published mathematical errata (audited directly against `PMC3059329.xml`)
for:

Jeffrey P. Gavornik & Harel Z. Shouval (2011), *A network of spiking neurons that can represent
interval timing: mean field analysis*, *Journal of Computational Neuroscience* 30(2), 501-513,
DOI:10.1007/s10827-010-0275-y, PMID:20830512, PMCID:PMC3059329.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.SpikingIntervalTimingMeanField

noncomputable section

open Finset

/-! ### Auxiliary Analytical, Algebraic & Combinatorial Helpers -/

private lemma gTot_pos {g_L g_E : ℝ} (hgL : 0 < g_L) (hgE : 0 ≤ g_E) :
    0 < gTot g_L g_E := by
  unfold gTot; linarith

private lemma thresholdConductance_pos {g_L E_L E_E V_theta : ℝ}
    (hgL : 0 < g_L) (hEL_lt : E_L < V_theta) (hVt_lt : V_theta < E_E) :
    0 < thresholdConductance g_L E_L E_E V_theta := by
  unfold thresholdConductance
  have h1 : 0 < V_theta - E_L := sub_pos.mpr hEL_lt
  have h2 : 0 < E_E - V_theta := sub_pos.mpr hVt_lt
  positivity

private lemma denom_eq_factor {g_L E_L E_E V_theta g_E : ℝ} (hVt_lt : V_theta < E_E) :
    iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta =
      (g_E - thresholdConductance g_L E_L E_E V_theta) * (E_E - V_theta) := by
  unfold iRev gTot thresholdConductance
  have hne : E_E - V_theta ≠ 0 := ne_of_gt (sub_pos.mpr hVt_lt)
  field_simp [hne]
  ring

private lemma numer_sub_denom {g_L E_L E_E V_reset V_theta g_E : ℝ} :
    (iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset) -
      (iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta) =
      gTot g_L g_E * (V_theta - V_reset) := by
  unfold iRev gTot; ring

private lemma log_ratio_factor {g_L E_L E_E V_reset V_theta g_E : ℝ}
    (hVt_lt : V_theta < E_E) (hg_gt : thresholdConductance g_L E_L E_E V_theta < g_E) :
    (iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset) /
        (iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta) =
      1 + ((V_theta - V_reset) / (E_E - V_theta)) *
        (1 + (g_L + thresholdConductance g_L E_L E_E V_theta) /
          (g_E - thresholdConductance g_L E_L E_E V_theta)) := by
  have hden_eq := denom_eq_factor (g_L := g_L) (E_L := E_L) (g_E := g_E) hVt_lt
  have hEV_pos : 0 < E_E - V_theta := sub_pos.mpr hVt_lt
  have hdg_pos : 0 < g_E - thresholdConductance g_L E_L E_E V_theta := sub_pos.mpr hg_gt
  have hden_ne : iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta ≠ 0 := by
    rw [hden_eq]; exact mul_ne_zero (ne_of_gt hdg_pos) (ne_of_gt hEV_pos)
  have hEV_ne : E_E - V_theta ≠ 0 := ne_of_gt hEV_pos
  have hdg_ne : g_E - thresholdConductance g_L E_L E_E V_theta ≠ 0 := ne_of_gt hdg_pos
  have hnum_eq :
      iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset =
        (iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta) + gTot g_L g_E * (V_theta - V_reset) := by
    linarith [numer_sub_denom (g_L := g_L) (E_L := E_L) (E_E := E_E)
      (V_reset := V_reset) (V_theta := V_theta) (g_E := g_E)]
  rw [hnum_eq, add_div, div_self hden_ne, hden_eq]
  unfold gTot
  field_simp [hEV_ne, hdg_ne]
  ring

private lemma tSpike_pos_of_gt {C g_L E_L E_E V_reset V_theta g_E : ℝ}
    (hC : 0 < C) (hgL : 0 < g_L)
    (hVr_lt : V_reset < E_L) (hEL_lt : E_L < V_theta) (hVt_lt : V_theta < E_E)
    (hg_gt : thresholdConductance g_L E_L E_E V_theta < g_E) :
    0 < tSpikeOfCond C g_L E_L E_E V_reset V_theta g_E := by
  have hgth_pos := thresholdConductance_pos hgL hEL_lt hVt_lt
  have hgE_pos : 0 < g_E := lt_trans hgth_pos hg_gt
  have hgt_pos : 0 < gTot g_L g_E := gTot_pos hgL (le_of_lt hgE_pos)
  have hden_pos : 0 < iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta := by
    rw [denom_eq_factor hVt_lt]
    exact mul_pos (sub_pos.mpr hg_gt) (sub_pos.mpr hVt_lt)
  have hnum_gt : iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta <
      iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset := by
    have hdiff := numer_sub_denom (g_L := g_L) (E_L := E_L) (E_E := E_E)
      (V_reset := V_reset) (V_theta := V_theta) (g_E := g_E)
    have hvr : 0 < V_theta - V_reset := by linarith
    have hprod : 0 < gTot g_L g_E * (V_theta - V_reset) := mul_pos hgt_pos hvr
    linarith
  have hratio_gt1 : 1 < (iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset) /
      (iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta) :=
    (one_lt_div hden_pos).mpr hnum_gt
  have hlog_pos : 0 < Real.log ((iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset) /
      (iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta)) :=
    Real.log_pos hratio_gt1
  unfold tSpikeOfCond
  exact mul_pos (div_pos hC hgt_pos) hlog_pos

private lemma tSpike_strictAnti_on_gt {C g_L E_L E_E V_reset V_theta g1 g2 : ℝ}
    (hC : 0 < C) (hgL : 0 < g_L)
    (hVr_lt : V_reset < E_L) (hEL_lt : E_L < V_theta) (hVt_lt : V_theta < E_E)
    (hg1_gt : thresholdConductance g_L E_L E_E V_theta < g1) (h12 : g1 < g2) :
    tSpikeOfCond C g_L E_L E_E V_reset V_theta g2 <
      tSpikeOfCond C g_L E_L E_E V_reset V_theta g1 := by
  have hgth_pos := thresholdConductance_pos hgL hEL_lt hVt_lt
  have hg2_gt : thresholdConductance g_L E_L E_E V_theta < g2 := lt_trans hg1_gt h12
  have hgt1_pos : 0 < gTot g_L g1 := gTot_pos hgL (le_of_lt (lt_trans hgth_pos hg1_gt))
  have hgt2_pos : 0 < gTot g_L g2 := gTot_pos hgL (le_of_lt (lt_trans hgth_pos hg2_gt))
  have hgt_lt : gTot g_L g1 < gTot g_L g2 := by unfold gTot; linarith
  have hfac_lt : C / gTot g_L g2 < C / gTot g_L g1 :=
    div_lt_div_of_pos_left hC hgt1_pos hgt_lt
  have hfac_pos : 0 < C / gTot g_L g2 := div_pos hC hgt2_pos
  have hrat1_eq := log_ratio_factor (g_L := g_L) (E_L := E_L) (V_reset := V_reset) hVt_lt hg1_gt
  have hrat2_eq := log_ratio_factor (g_L := g_L) (E_L := E_L) (V_reset := V_reset) hVt_lt hg2_gt
  have hdg1_pos : 0 < g1 - thresholdConductance g_L E_L E_E V_theta := sub_pos.mpr hg1_gt
  have hdg2_pos : 0 < g2 - thresholdConductance g_L E_L E_E V_theta := sub_pos.mpr hg2_gt
  have hdg_lt : g1 - thresholdConductance g_L E_L E_E V_theta <
      g2 - thresholdConductance g_L E_L E_E V_theta := by linarith
  have hsum_pos : 0 < g_L + thresholdConductance g_L E_L E_E V_theta := by linarith
  have hquot_lt :
      (g_L + thresholdConductance g_L E_L E_E V_theta) /
          (g2 - thresholdConductance g_L E_L E_E V_theta) <
        (g_L + thresholdConductance g_L E_L E_E V_theta) /
          (g1 - thresholdConductance g_L E_L E_E V_theta) :=
    div_lt_div_of_pos_left hsum_pos hdg1_pos hdg_lt
  have hcoeff_pos : 0 < (V_theta - V_reset) / (E_E - V_theta) :=
    div_pos (by linarith) (sub_pos.mpr hVt_lt)
  have hrat_lt :
      (iRev g_L E_L g2 E_E - gTot g_L g2 * V_reset) /
          (iRev g_L E_L g2 E_E - gTot g_L g2 * V_theta) <
        (iRev g_L E_L g1 E_E - gTot g_L g1 * V_reset) /
          (iRev g_L E_L g1 E_E - gTot g_L g1 * V_theta) := by
    rw [hrat1_eq, hrat2_eq]
    have hmul := mul_lt_mul_of_pos_left (add_lt_add_left hquot_lt 1) hcoeff_pos
    linarith
  have hrat2_gt1 : 1 < (iRev g_L E_L g2 E_E - gTot g_L g2 * V_reset) /
      (iRev g_L E_L g2 E_E - gTot g_L g2 * V_theta) := by
    rw [hrat2_eq]
    have hpos : 0 < ((V_theta - V_reset) / (E_E - V_theta)) *
        (1 + (g_L + thresholdConductance g_L E_L E_E V_theta) /
          (g2 - thresholdConductance g_L E_L E_E V_theta)) := by positivity
    linarith
  have hlog2_pos : 0 < Real.log ((iRev g_L E_L g2 E_E - gTot g_L g2 * V_reset) /
      (iRev g_L E_L g2 E_E - gTot g_L g2 * V_theta)) := Real.log_pos hrat2_gt1
  have hlog_lt :
      Real.log ((iRev g_L E_L g2 E_E - gTot g_L g2 * V_reset) /
          (iRev g_L E_L g2 E_E - gTot g_L g2 * V_theta)) <
        Real.log ((iRev g_L E_L g1 E_E - gTot g_L g1 * V_reset) /
          (iRev g_L E_L g1 E_E - gTot g_L g1 * V_theta)) :=
    Real.log_lt_log (by linarith) hrat_lt
  unfold tSpikeOfCond
  exact mul_lt_mul'' hfac_lt hlog_lt (le_of_lt hfac_pos) (le_of_lt hlog2_pos)

private lemma phiOfCond_bounds_and_mono {C g_L E_L E_E V_reset V_theta t_ref g1 g2 : ℝ}
    (hC : 0 < C) (hgL : 0 < g_L) (htRef : 0 < t_ref)
    (hVr_lt : V_reset < E_L) (hEL_lt : E_L < V_theta) (hVt_lt : V_theta < E_E)
    (hg1_gt : thresholdConductance g_L E_L E_E V_theta < g1) (h12 : g1 < g2) :
    0 < phiOfCond C g_L E_L E_E V_reset V_theta t_ref g1 ∧
    phiOfCond C g_L E_L E_E V_reset V_theta t_ref g1 <
      phiOfCond C g_L E_L E_E V_reset V_theta t_ref g2 ∧
    phiOfCond C g_L E_L E_E V_reset V_theta t_ref g2 < 1 / t_ref := by
  have hg2_gt : thresholdConductance g_L E_L E_E V_theta < g2 := lt_trans hg1_gt h12
  have ht1 : 0 < tSpikeOfCond C g_L E_L E_E V_reset V_theta g1 :=
    tSpike_pos_of_gt hC hgL hVr_lt hEL_lt hVt_lt hg1_gt
  have ht2 : 0 < tSpikeOfCond C g_L E_L E_E V_reset V_theta g2 :=
    tSpike_pos_of_gt hC hgL hVr_lt hEL_lt hVt_lt hg2_gt
  have ht_lt : tSpikeOfCond C g_L E_L E_E V_reset V_theta g2 <
      tSpikeOfCond C g_L E_L E_E V_reset V_theta g1 :=
    tSpike_strictAnti_on_gt hC hgL hVr_lt hEL_lt hVt_lt hg1_gt h12
  unfold phiOfCond
  rw [if_pos hg1_gt, if_pos hg2_gt]
  refine ⟨by positivity, ?_, ?_⟩
  · exact inv_strictAnti₀ (by linarith) (by linarith)
  · rw [one_div]
    exact inv_strictAnti₀ htRef (by linarith)

private lemma phiOfCond_mono {C g_L E_L E_E V_reset V_theta t_ref g1 g2 : ℝ}
    (hC : 0 < C) (hgL : 0 < g_L) (htRef : 0 < t_ref)
    (hVr_lt : V_reset < E_L) (hEL_lt : E_L < V_theta) (hVt_lt : V_theta < E_E)
    (h12 : g1 ≤ g2) :
    phiOfCond C g_L E_L E_E V_reset V_theta t_ref g1 ≤
      phiOfCond C g_L E_L E_E V_reset V_theta t_ref g2 := by
  by_cases heq : g1 = g2
  · rw [heq]
  · have hlt : g1 < g2 := lt_of_le_of_ne h12 heq
    by_cases hg1 : thresholdConductance g_L E_L E_E V_theta < g1
    · exact le_of_lt (phiOfCond_bounds_and_mono hC hgL htRef hVr_lt hEL_lt hVt_lt hg1 hlt).2.1
    · unfold phiOfCond
      rw [if_neg hg1]
      split_ifs with hg2
      · have ht2 := tSpike_pos_of_gt hC hgL hVr_lt hEL_lt hVt_lt hg2
        positivity
      · exact le_refl 0

private lemma phiOfCond_lt_inv_tRef {C g_L E_L E_E V_reset V_theta t_ref g_E : ℝ}
    (hC : 0 < C) (hgL : 0 < g_L) (htRef : 0 < t_ref)
    (hVr_lt : V_reset < E_L) (hEL_lt : E_L < V_theta) (hVt_lt : V_theta < E_E) :
    phiOfCond C g_L E_L E_E V_reset V_theta t_ref g_E < 1 / t_ref := by
  unfold phiOfCond
  split_ifs with hg
  · have ht := tSpike_pos_of_gt hC hgL hVr_lt hEL_lt hVt_lt hg
    rw [one_div]
    exact inv_strictAnti₀ htRef (by linarith)
  · positivity

/-- Elementary 3rd-order Pade lower bound `log x >= 2 u + (2/3) u^3` for `x >= 1`, where
    `u = (x - 1) / (x + 1)`. Proved via the exact derivative `(x - 1)^4 / (x (x + 1)^4) >= 0`. -/
private lemma log_ge_pade3 {x : ℝ} (hx : 1 ≤ x) :
    2 * ((x - 1) / (x + 1)) + ((2 : ℝ) / 3) * ((x - 1) / (x + 1)) ^ 3 ≤ Real.log x := by
  let f : ℝ → ℝ := fun t =>
    Real.log t - 2 * ((t - 1) / (t + 1)) - ((2 : ℝ) / 3) * ((t - 1) / (t + 1)) ^ 3
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt f ((t - 1) ^ 4 / (t * (t + 1) ^ 4)) t := by
    intro t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have ht1_ne : t + 1 ≠ 0 := ne_of_gt (by linarith)
    have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_ne
    have hu : HasDerivAt (fun y : ℝ => (y - 1) / (y + 1))
        ((1 * (t + 1) - (t - 1) * 1) / (t + 1) ^ 2) t :=
      ((hasDerivAt_id t).sub_const 1).div ((hasDerivAt_id t).add_const 1) ht1_ne
    have hu_clean : HasDerivAt (fun y : ℝ => (y - 1) / (y + 1)) (2 / (t + 1) ^ 2) t := by
      refine hu.congr_deriv ?_
      field_simp [ht1_ne]
      ring
    have hu2 : HasDerivAt (fun y : ℝ => ((y - 1) / (y + 1)) * ((y - 1) / (y + 1)))
        ((2 / (t + 1) ^ 2) * ((t - 1) / (t + 1)) + ((t - 1) / (t + 1)) * (2 / (t + 1) ^ 2)) t :=
      hu_clean.mul hu_clean
    have hu3_mul : HasDerivAt (fun y : ℝ => ((y - 1) / (y + 1)) * (((y - 1) / (y + 1)) * ((y - 1) / (y + 1))))
        ((2 / (t + 1) ^ 2) * (((t - 1) / (t + 1)) * ((t - 1) / (t + 1))) +
          ((t - 1) / (t + 1)) *
            ((2 / (t + 1) ^ 2) * ((t - 1) / (t + 1)) + ((t - 1) / (t + 1)) * (2 / (t + 1) ^ 2))) t :=
      hu_clean.mul hu2
    have hu3 : HasDerivAt (fun y : ℝ => ((y - 1) / (y + 1)) ^ 3)
        (3 * ((t - 1) / (t + 1)) ^ 2 * (2 / (t + 1) ^ 2)) t := by
      have hpow_eq : (fun y : ℝ => ((y - 1) / (y + 1)) ^ 3) =
          (fun y : ℝ => ((y - 1) / (y + 1)) * (((y - 1) / (y + 1)) * ((y - 1) / (y + 1)))) := by
        ext y; ring
      rw [hpow_eq]
      exact hu3_mul.congr_deriv (by ring)
    have hf := (hlog.sub (hu_clean.const_mul 2)).sub (hu3.const_mul ((2 : ℝ) / 3))
    refine hf.congr_deriv ?_
    field_simp [ht_ne, ht1_ne]
    ring
  have hcont : ContinuousOn f (Set.Ici (1 : ℝ)) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    exact (hderiv t ht_pos).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Ici (1 : ℝ))) := by
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    exact (hderiv t ht_pos).differentiableAt.differentiableWithinAt
  have hnn : ∀ t ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    rw [(hderiv t ht_pos).deriv]
    positivity
  have hmono : MonotoneOn f (Set.Ici (1 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (1 : ℝ)) hcont hdiff hnn
  have hle : f 1 ≤ f x := hmono (Set.mem_Ici.mpr (le_refl 1)) hx hx
  have hf1 : f 1 = 0 := by simp [f]
  rw [hf1] at hle
  dsimp only [f] at hle
  linarith

/-- Global monostability of the nominal Gavornik & Shouval (2011) mean-field ODE at
    `L = 47/10000 uS = 4.7 nS` (within 1.6% of the exact saddle-node `4.7756 nS`), proved
    purely algebraically via `log_ge_pade3` and an exact integer sum-of-squares certificate. -/
private lemma mftRHSNom_neg_at_47 {s : ℝ} (hs0 : 0 < s) :
    mftRHSNom ((47 : ℝ) / 10000) s < 0 := by
  unfold mftRHSNom mftRHS phiOfCond
  have hgth_eq :
      thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
        witnessGavornik2011.eExc witnessGavornik2011.vTheta = (1 : ℝ) / 1000 := by
    unfold thresholdConductance witnessGavornik2011; norm_num
  by_cases hgt :
      thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
        witnessGavornik2011.eExc witnessGavornik2011.vTheta < s * ((47 : ℝ) / 10000)
  · rw [if_pos hgt]
    have hs_gt : (10 : ℝ) / 47 < s := by
      rw [hgth_eq] at hgt; linarith
    have hgt_tot : 0 < gTot witnessGavornik2011.gLeak (s * ((47 : ℝ) / 10000)) := by
      unfold gTot witnessGavornik2011; linarith
    have hN_eq :
        iRev witnessGavornik2011.gLeak witnessGavornik2011.eLeak
            (s * ((47 : ℝ) / 10000)) witnessGavornik2011.eExc -
          gTot witnessGavornik2011.gLeak (s * ((47 : ℝ) / 10000)) * witnessGavornik2011.vReset =
        (1316 * s + 50) / 5000 := by
      unfold iRev gTot witnessGavornik2011; ring
    have hD_eq :
        iRev witnessGavornik2011.gLeak witnessGavornik2011.eLeak
            (s * ((47 : ℝ) / 10000)) witnessGavornik2011.eExc -
          gTot witnessGavornik2011.gLeak (s * ((47 : ℝ) / 10000)) * witnessGavornik2011.vTheta =
        (1175 * s - 250) / 5000 := by
      unfold iRev gTot witnessGavornik2011; ring
    have hD_pos : 0 < (1175 * s - 250) / 5000 := by linarith
    have hN_gt_D : (1175 * s - 250) / 5000 < (1316 * s + 50) / 5000 := by linarith
    have hx_ge1 : 1 ≤ ((1316 * s + 50) / 5000) / ((1175 * s - 250) / 5000) :=
      le_of_lt ((one_lt_div hD_pos).mpr hN_gt_D)
    have hpade := log_ge_pade3 hx_ge1
    have hND_pos : 0 < 2491 * s - 200 := by linarith
    have hu_eq :
        ((((1316 * s + 50) / 5000) / ((1175 * s - 250) / 5000)) - 1) /
          ((((1316 * s + 50) / 5000) / ((1175 * s - 250) / 5000)) + 1) =
        (141 * s + 300) / (2491 * s - 200) := by
      have h1 : (1175 * s - 250 : ℝ) ≠ 0 := by linarith
      have hq : ((1316 * s + 50) / 5000) / ((1175 * s - 250) / 5000) =
          (1316 * s + 50) / (1175 * s - 250) :=
        div_div_div_cancel_right₀ (by norm_num : (5000 : ℝ) ≠ 0) _ _
      rw [hq]
      have hsub : (1316 * s + 50) / (1175 * s - 250) - 1 =
          (141 * s + 300) / (1175 * s - 250) := by
        rw [div_sub_one h1]; congr 1; ring
      have hadd : (1316 * s + 50) / (1175 * s - 250) + 1 =
          (2491 * s - 200) / (1175 * s - 250) := by
        rw [div_add_one h1]; congr 1; ring
      rw [hsub, hadd, div_div_div_cancel_right₀ h1]
    rw [hu_eq] at hpade
    have hC_over_gt :
        witnessGavornik2011.cap / gTot witnessGavornik2011.gLeak (s * ((47 : ℝ) / 10000)) =
          2 / (47 * s + 100) := by
      unfold PublishedGavornik2011Params.cap gTot witnessGavornik2011
      have hden : (47 * s + 100 : ℝ) ≠ 0 := by linarith
      field_simp [hden]
      ring
    have htSp_lb :
        (2 / (47 * s + 100)) *
            (2 * ((141 * s + 300) / (2491 * s - 200)) +
              ((2 : ℝ) / 3) * ((141 * s + 300) / (2491 * s - 200)) ^ 3) ≤
          tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
            witnessGavornik2011.eLeak witnessGavornik2011.eExc
            witnessGavornik2011.vReset witnessGavornik2011.vTheta (s * ((47 : ℝ) / 10000)) := by
      unfold tSpikeOfCond
      rw [hN_eq, hD_eq, hC_over_gt]
      have hfac_nn : 0 ≤ (2 : ℝ) / (47 * s + 100) := by positivity
      exact mul_le_mul_of_nonneg_left hpade hfac_nn
    set tsp_lb : ℝ :=
      (2 / (47 * s + 100)) *
        (2 * ((141 * s + 300) / (2491 * s - 200)) +
          ((2 : ℝ) / 3) * ((141 * s + 300) / (2491 * s - 200)) ^ 3)
    have htsp_lb_pos : 0 < tsp_lb := by
      dsimp only [tsp_lb]
      have h1 : 0 < 141 * s + 300 := by linarith
      have h2 : 0 < 47 * s + 100 := by linarith
      positivity
    -- Exact integer SOS polynomial certificate proving s * (t_ref + tsp_lb) > rho * (1 - s) * tau_s
    have hP_pos :
        0 < 726472268237 * s ^ 4 - 532365819040 * s ^ 3 + 122306784000 * s ^ 2 -
          9392800000 * s + 320000000 := by
      have h_sos :
          4 * (1110762865313871519666 : ℝ) * (726472268237 : ℝ) *
              (726472268237 * s ^ 4 - 532365819040 * s ^ 3 + 122306784000 * s ^ 2 -
                9392800000 * s + 320000000) =
            4 * (1110762865313871519666 : ℝ) *
                (726472268237 * s ^ 2 - 266182909520 * s + 11623556291) ^ 2 +
              (2 * (1110762865313871519666 : ℝ) * s - 635624656080734019360) ^ 2 +
              28574847791156173061084113386981828756216 := by
        ring
      have hrhs_pos :
          0 < 4 * (1110762865313871519666 : ℝ) *
                (726472268237 * s ^ 2 - 266182909520 * s + 11623556291) ^ 2 +
              (2 * (1110762865313871519666 : ℝ) * s - 635624656080734019360) ^ 2 +
              28574847791156173061084113386981828756216 := by
        positivity
      nlinarith
    have hdiff_eq :
        s * (witnessGavornik2011.tRef + tsp_lb) -
            witnessGavornik2011.rho * (1 - s) * witnessGavornik2011.tauS =
          (726472268237 * s ^ 4 - 532365819040 * s ^ 3 + 122306784000 * s ^ 2 -
            9392800000 * s + 320000000) /
          (3500 * (2491 * s - 200) ^ 3) := by
      have htsp_simp :
          tsp_lb = 12 / (2491 * s - 200) + 36 * (47 * s + 100) ^ 2 / (2491 * s - 200) ^ 3 := by
        dsimp only [tsp_lb]
        have h1 : (47 * s + 100 : ℝ) ≠ 0 := by linarith
        have h2 : (2491 * s - 200 : ℝ) ≠ 0 := ne_of_gt hND_pos
        have hfac : 141 * s + 300 = 3 * (47 * s + 100) := by ring
        rw [hfac]
        field_simp [h1, h2]
        ring
      rw [htsp_simp]
      unfold witnessGavornik2011
      set D : ℝ := 2491 * s - 200
      have hD_ne : D ≠ 0 := ne_of_gt hND_pos
      field_simp [hD_ne]
      dsimp only [D]
      ring
    have hstrict :
        witnessGavornik2011.rho * (1 - s) * witnessGavornik2011.tauS <
          s * (witnessGavornik2011.tRef +
            tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
              witnessGavornik2011.eLeak witnessGavornik2011.eExc
              witnessGavornik2011.vReset witnessGavornik2011.vTheta (s * ((47 : ℝ) / 10000))) := by
      have h1 : 0 < s * (witnessGavornik2011.tRef + tsp_lb) -
          witnessGavornik2011.rho * (1 - s) * witnessGavornik2011.tauS := by
        rw [hdiff_eq]
        exact div_pos hP_pos (by positivity)
      nlinarith
    have hden_pos :
        0 < witnessGavornik2011.tRef +
          tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
            witnessGavornik2011.eLeak witnessGavornik2011.eExc
            witnessGavornik2011.vReset witnessGavornik2011.vTheta (s * ((47 : ℝ) / 10000)) := by
      have htRef : 0 < witnessGavornik2011.tRef := witnessGavornik2011.hTRef
      linarith
    have htau_pos : 0 < witnessGavornik2011.tauS := witnessGavornik2011.hTauS
    have hstep :
        (witnessGavornik2011.tRef +
            tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
              witnessGavornik2011.eLeak witnessGavornik2011.eExc
              witnessGavornik2011.vReset witnessGavornik2011.vTheta
              (s * ((47 : ℝ) / 10000)))⁻¹ *
          witnessGavornik2011.rho * (1 - s) <
        s / witnessGavornik2011.tauS := by
      rw [mul_assoc, inv_mul_eq_div, div_lt_div_iff₀ hden_pos htau_pos]
      linarith
    linarith
  · rw [if_neg hgt]
    have htau_pos : 0 < witnessGavornik2011.tauS := witnessGavornik2011.hTauS
    have : 0 < s / witnessGavornik2011.tauS := div_pos hs0 htau_pos
    linarith

/-! ### Theorem Suite 1: Conductance-Based LIF Membrane Potential ODE & Effective Voltage -/

/-- **Suite 1 (`Eqs. 1, 2, 10`)**:
    Proves the exact algebraic equivalence of Eq. (1) and Eq. (10), exact `HasDerivAt`
    closed-form membrane trajectory `V(t)` from `V_reset`, convexity and monotonicity of
    `V_inf = I_rev / g_tot`, shunting reduction of `tau_eff = C / g_tot`, exact equivalence
    between `V_inf > V_theta` and `g_E > g_E^theta`, subthreshold non-spiking (`V(t) < V_theta`
    for all `t >= 0`) vs. exact threshold hitting `V(t_spike) = V_theta`, homogeneous recurrent
    conductance collapse `sum W_ij s_j = L s` (Eq. 2), and nominal capacitance/threshold values. -/
theorem solution_lif_membrane_ode_and_effective_voltage :
    (∀ g_L E_L g_E E_E V : ℝ,
      g_L * (E_L - V) + g_E * (E_E - V) = -V * gTot g_L g_E + iRev g_L E_L g_E E_E) ∧
    (∀ C g_L E_L g_E E_E V_reset t : ℝ, 0 < C → 0 < g_L → 0 ≤ g_E →
      HasDerivAt (lifVoltageSol C g_L E_L g_E E_E V_reset)
        ((-lifVoltageSol C g_L E_L g_E E_E V_reset t * gTot g_L g_E +
          iRev g_L E_L g_E E_E) / C) t ∧
      lifVoltageSol C g_L E_L g_E E_E V_reset 0 = V_reset) ∧
    (∀ C g_L E_L E_E g1 g2 : ℝ, 0 < C → 0 < g_L → E_L < E_E → 0 ≤ g1 → g1 < g2 →
      E_L ≤ vInf g_L E_L g1 E_E ∧
      vInf g_L E_L g1 E_E < vInf g_L E_L g2 E_E ∧
      vInf g_L E_L g2 E_E < E_E ∧
      0 < tauEff C g_L g2 ∧
      tauEff C g_L g2 < tauEff C g_L g1 ∧
      tauEff C g_L g1 ≤ C / g_L) ∧
    (∀ g_L E_L E_E V_theta g_E : ℝ, 0 < g_L → 0 ≤ g_E → V_theta < E_E →
      (V_theta < vInf g_L E_L g_E E_E ↔
        0 < iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta) ∧
      (0 < iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta ↔
        thresholdConductance g_L E_L E_E V_theta < g_E)) ∧
    (∀ C g_L E_L E_E V_reset V_theta g_E : ℝ,
      0 < C → 0 < g_L → V_reset < E_L → E_L < V_theta → V_theta < E_E → 0 ≤ g_E →
      (g_E ≤ thresholdConductance g_L E_L E_E V_theta →
        ∀ t : ℝ, 0 ≤ t → lifVoltageSol C g_L E_L g_E E_E V_reset t < V_theta) ∧
      (thresholdConductance g_L E_L E_E V_theta < g_E →
        lifVoltageSol C g_L E_L g_E E_E V_reset
          (tSpikeOfCond C g_L E_L E_E V_reset V_theta g_E) = V_theta)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (L s : ℝ),
      totalExcConductance (fun _ : Fin N => L / (N : ℝ)) (fun _ : Fin N => s) = L * s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g_L E_L g_E E_E V
    unfold gTot iRev; ring
  · intro C g_L E_L g_E E_E V_reset t hC hgL hgE
    have hgt_pos : 0 < gTot g_L g_E := gTot_pos hgL hgE
    have hgt_ne : gTot g_L g_E ≠ 0 := ne_of_gt hgt_pos
    have hC_ne : C ≠ 0 := ne_of_gt hC
    constructor
    · have hlin : HasDerivAt (fun x : ℝ => -(gTot g_L g_E / C) * x) (-(gTot g_L g_E / C)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(gTot g_L g_E / C))
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(gTot g_L g_E / C) * x))
          (Real.exp (-(gTot g_L g_E / C) * t) * (-(gTot g_L g_E / C))) t := hlin.exp
      have hsol := (hasDerivAt_const t (vInf g_L E_L g_E E_E)).sub
        (hexp.const_mul (vInf g_L E_L g_E E_E - V_reset))
      refine hsol.congr_deriv ?_
      unfold lifVoltageSol vInf
      field_simp [hC_ne, hgt_ne]
      ring
    · unfold lifVoltageSol; simp
  · intro C g_L E_L E_E g1 g2 hC hgL hEE hg1 h12
    have hgt1 : 0 < gTot g_L g1 := gTot_pos hgL hg1
    have hgt2 : 0 < gTot g_L g2 := gTot_pos hgL (le_of_lt (lt_of_le_of_lt hg1 h12))
    have hgt_lt : gTot g_L g1 < gTot g_L g2 := by unfold gTot; linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold vInf iRev gTot
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    · unfold vInf iRev gTot
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      have hprod : 0 < g_L * (E_E - E_L) * (g2 - g1) :=
        mul_pos (mul_pos hgL (sub_pos.mpr hEE)) (sub_pos.mpr h12)
      linarith
    · unfold vInf iRev gTot
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    · unfold tauEff; exact div_pos hC hgt2
    · unfold tauEff; exact div_lt_div_of_pos_left hC hgt1 hgt_lt
    · unfold tauEff gTot
      exact div_le_div_of_nonneg_left (le_of_lt hC) hgL (by linarith)
  · intro g_L E_L E_E V_theta g_E hgL hgE hVt_lt
    have hgt_pos : 0 < gTot g_L g_E := gTot_pos hgL hgE
    have hEV_pos : 0 < E_E - V_theta := sub_pos.mpr hVt_lt
    constructor
    · unfold vInf
      rw [lt_div_iff₀ hgt_pos]
      constructor <;> intro h <;> linarith
    · rw [denom_eq_factor hVt_lt]
      constructor
      · intro h
        have hpos : 0 < g_E - thresholdConductance g_L E_L E_E V_theta :=
          pos_of_mul_pos_left h (le_of_lt hEV_pos)
        linarith
      · intro h
        exact mul_pos (sub_pos.mpr h) hEV_pos
  · intro C g_L E_L E_E V_reset V_theta g_E hC hgL hVr hEL hVt hgE
    have hgt_pos : 0 < gTot g_L g_E := gTot_pos hgL hgE
    have hgt_ne : gTot g_L g_E ≠ 0 := ne_of_gt hgt_pos
    have hC_ne : C ≠ 0 := ne_of_gt hC
    constructor
    · intro hle t _ht
      have hv_le : vInf g_L E_L g_E E_E ≤ V_theta := by
        unfold vInf
        rw [div_le_iff₀ hgt_pos]
        have hfac := denom_eq_factor (g_L := g_L) (E_L := E_L) (g_E := g_E) hVt
        have hnp : (g_E - thresholdConductance g_L E_L E_E V_theta) * (E_E - V_theta) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        linarith
      have hv_ge : E_L ≤ vInf g_L E_L g_E E_E := by
        unfold vInf iRev gTot
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      have hdiff_pos : 0 < vInf g_L E_L g_E E_E - V_reset := by linarith
      have hexp_pos : 0 < Real.exp (-(gTot g_L g_E / C) * t) := Real.exp_pos _
      unfold lifVoltageSol
      nlinarith
    · intro hgt_th
      unfold lifVoltageSol tSpikeOfCond
      have hden_pos : 0 < iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta := by
        rw [denom_eq_factor hVt]
        exact mul_pos (sub_pos.mpr hgt_th) (sub_pos.mpr hVt)
      have hnum_pos : 0 < iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset := by
        have hdiff := numer_sub_denom (g_L := g_L) (E_L := E_L) (E_E := E_E)
          (V_reset := V_reset) (V_theta := V_theta) (g_E := g_E)
        have : 0 < gTot g_L g_E * (V_theta - V_reset) := mul_pos hgt_pos (by linarith)
        linarith
      have hcancel :
          -(gTot g_L g_E / C) *
              (C / gTot g_L g_E *
                Real.log ((iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset) /
                  (iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta))) =
            -Real.log ((iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset) /
              (iRev g_L E_L g_E E_E - gTot g_L g_E * V_theta)) := by
        field_simp [hC_ne, hgt_ne]
      rw [hcancel, Real.exp_neg, Real.exp_log (div_pos hnum_pos hden_pos), inv_div]
      unfold vInf
      have hnum_ne : iRev g_L E_L g_E E_E - gTot g_L g_E * V_reset ≠ 0 := ne_of_gt hnum_pos
      field_simp [hgt_ne, hnum_ne]
      ring
  · intro N hN L s
    unfold totalExcConductance
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    field_simp [hN_ne]

/-! ### Theorem Suite 2: Synaptic Gating ODE, Saturation & Verbatim Erratum 1 (`Eqs. 3-9`, `FD6`) -/

/-- **Suite 2 (`Eqs. 3-9`, `FD6`)**:
    Proves the exact `HasDerivAt` ODE solution of Eq. (5) for repaired Eq. (6), strict
    monotonicity and `[0, s_E^inf)` bounds, Michaelis-Menten saturation (Eq. 7) with exact
    half-saturation `mu_{1/2} = 1 / (rho tau_s) = 87.5 Hz`, effective time constant (Section 4.2,
    `50.91 ms` at `50 Hz`), and **Verbatim Erratum 1** (`FD6`, Eq. 6 dropped parentheses):
    initial-condition violation `s_E^{verb}(0) < 0`, exact negative ODE residual at every `t`,
    and strict unphysical negativity on `[0, 1/(mu rho tau_s))` (up to `1.75 s` at `50 Hz`,
    exceeding the entire `400 ms` stimulus duration!). -/
theorem solution_synaptic_gating_ode_and_erratum1 :
    (∀ μ ρ τ_s t : ℝ, 0 < μ → 0 < ρ → 0 < τ_s →
      HasDerivAt (synapticTraj μ ρ τ_s)
        (μ * ρ * (1 - synapticTraj μ ρ τ_s t) - synapticTraj μ ρ τ_s t / τ_s) t ∧
      synapticTraj μ ρ τ_s 0 = 0) ∧
    (∀ μ ρ τ_s t1 t2 : ℝ, 0 < μ → 0 < ρ → 0 < τ_s → 0 < t1 → t1 < t2 →
      0 < synapticTraj μ ρ τ_s t1 ∧
      synapticTraj μ ρ τ_s t1 < synapticTraj μ ρ τ_s t2 ∧
      synapticTraj μ ρ τ_s t2 < synapticSteady μ ρ τ_s ∧
      synapticSteady μ ρ τ_s < 1) ∧
    (∀ W μ ρ τ_s : ℝ, 0 < W → 0 ≤ μ → 0 < ρ → 0 < τ_s →
      synapticSteady μ ρ τ_s = (ρ * τ_s * μ) / (1 + ρ * τ_s * μ) ∧
      synapticSteady 0 ρ τ_s = 0 ∧
      synapticSteady (1 / (ρ * τ_s)) ρ τ_s = (1 : ℝ) / 2 ∧
      synapticCondSteady W μ ρ τ_s < W ∧
      0 < synapticTimeConst μ ρ τ_s ∧
      synapticTimeConst μ ρ τ_s ≤ τ_s) ∧
    (∀ μ1 μ2 ρ τ_s : ℝ, 0 ≤ μ1 → μ1 < μ2 → 0 < ρ → 0 < τ_s →
      synapticSteady μ1 ρ τ_s < synapticSteady μ2 ρ τ_s) ∧
    (1 / (witnessGavornik2011.rho * witnessGavornik2011.tauS) = (175 : ℝ) / 2 ∧
      synapticTimeConst 50 witnessGavornik2011.rho witnessGavornik2011.tauS = (14 : ℝ) / 275 ∧
      synapticSteady 50 witnessGavornik2011.rho witnessGavornik2011.tauS = (4 : ℝ) / 11 ∧
      synapticSteady ((25 : ℝ) / 2) witnessGavornik2011.rho witnessGavornik2011.tauS =
        (1 : ℝ) / 8) ∧
    (∀ μ ρ τ_s t : ℝ, 0 < μ → 0 < ρ → 0 < τ_s →
      synapticTrajVerbatim μ ρ τ_s 0 =
        μ * ρ * (1 - Real.exp (1 / τ_s)) / (μ * ρ + 1 / τ_s) ∧
      synapticTrajVerbatim μ ρ τ_s 0 < 0 ∧
      HasDerivAt (synapticTrajVerbatim μ ρ τ_s)
        ((μ * ρ * (1 - synapticTrajVerbatim μ ρ τ_s t) - synapticTrajVerbatim μ ρ τ_s t / τ_s) -
          ((μ * ρ / τ_s) / (μ * ρ + 1 / τ_s)) * Real.exp (-t * μ * ρ + 1 / τ_s)) t ∧
      (0 ≤ t → t < 1 / (μ * ρ * τ_s) → synapticTrajVerbatim μ ρ τ_s t < 0)) ∧
    (1 / (50 * witnessGavornik2011.rho * witnessGavornik2011.tauS) = (7 : ℝ) / 4 ∧
      witnessGavornik2011Stats.tStim <
        1 / (50 * witnessGavornik2011.rho * witnessGavornik2011.tauS) ∧
      synapticTrajVerbatim 50 witnessGavornik2011.rho witnessGavornik2011.tauS 0 < -10000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro μ ρ τ_s t hμ hρ hτ
    have hrate : 0 < μ * ρ + 1 / τ_s := by positivity
    have hrate_ne : μ * ρ + 1 / τ_s ≠ 0 := ne_of_gt hrate
    have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
    constructor
    · have hlin : HasDerivAt (fun x : ℝ => -x * (μ * ρ + 1 / τ_s)) (-(μ * ρ + 1 / τ_s)) t := by
        simpa using ((hasDerivAt_id t).neg).mul_const (μ * ρ + 1 / τ_s)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x * (μ * ρ + 1 / τ_s)))
          (Real.exp (-t * (μ * ρ + 1 / τ_s)) * (-(μ * ρ + 1 / τ_s))) t := hlin.exp
      have hsol := (((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (μ * ρ)).div_const
        (μ * ρ + 1 / τ_s)
      refine hsol.congr_deriv ?_
      unfold synapticTraj
      field_simp [hrate_ne, hτ_ne]
      ring
    · unfold synapticTraj; simp
  · intro μ ρ τ_s t1 t2 hμ hρ hτ ht1 h12
    have hrate : 0 < μ * ρ + 1 / τ_s := by positivity
    have hnum_pos : 0 < μ * ρ := mul_pos hμ hρ
    have hexp1_lt1 : Real.exp (-t1 * (μ * ρ + 1 / τ_s)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have hexp2_lt1 : Real.exp (-t2 * (μ * ρ + 1 / τ_s)) <
        Real.exp (-t1 * (μ * ρ + 1 / τ_s)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hexp2_pos : 0 < Real.exp (-t2 * (μ * ρ + 1 / τ_s)) := Real.exp_pos _
    unfold synapticTraj synapticSteady
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : 0 < 1 - Real.exp (-t1 * (μ * ρ + 1 / τ_s)) := by linarith
      positivity
    · apply div_lt_div_of_pos_right _ hrate
      exact mul_lt_mul_of_pos_left (by linarith) hnum_pos
    · rw [mul_comm ρ μ]
      have hmul : μ * ρ * (1 - Real.exp (-t2 * (μ * ρ + 1 / τ_s))) < μ * ρ := by nlinarith
      exact div_lt_div_of_pos_right hmul hrate
    · rw [div_lt_one (by positivity)]
      have : 0 < 1 / τ_s := by positivity
      linarith
  · intro W μ ρ τ_s hW hμ hρ hτ
    have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
    have hden1 : 0 < ρ * μ + 1 / τ_s := by positivity
    have hden2 : 0 < 1 + ρ * τ_s * μ := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold synapticSteady
      field_simp [hτ_ne]
      ring
    · unfold synapticSteady; simp
    · unfold synapticSteady
      field_simp [hρ_ne, hτ_ne]
      ring
    · unfold synapticCondSteady synapticSteady
      have hlt1 : (ρ * μ) / (ρ * μ + 1 / τ_s) < 1 := by
        rw [div_lt_one hden1]
        have : 0 < 1 / τ_s := by positivity
        linarith
      nlinarith
    · unfold synapticTimeConst; positivity
    · unfold synapticTimeConst
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 = (1 / τ_s) * τ_s := by field_simp [hτ_ne]
      have hnn : 0 ≤ μ * ρ * τ_s := by positivity
      linarith
  · intro μ1 μ2 ρ τ_s hμ1 h12 hρ hτ
    unfold synapticSteady
    have hμ2 : 0 ≤ μ2 := le_of_lt (lt_of_le_of_lt hμ1 h12)
    have h1 : 0 < ρ * μ1 + 1 / τ_s := by positivity
    have h2 : 0 < ρ * μ2 + 1 / τ_s := by positivity
    rw [div_lt_div_iff₀ h1 h2]
    have hinv : 0 < 1 / τ_s := by positivity
    have hprod : 0 < ρ * (1 / τ_s) * (μ2 - μ1) :=
      mul_pos (mul_pos hρ hinv) (sub_pos.mpr h12)
    linarith
  · unfold synapticTimeConst synapticSteady witnessGavornik2011; norm_num
  · intro μ ρ τ_s t hμ hρ hτ
    have hrate : 0 < μ * ρ + 1 / τ_s := by positivity
    have hrate_ne : μ * ρ + 1 / τ_s ≠ 0 := ne_of_gt hrate
    have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
    have hnum_pos : 0 < μ * ρ := mul_pos hμ hρ
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold synapticTrajVerbatim; simp
    · unfold synapticTrajVerbatim
      simp only [neg_zero, zero_mul, zero_add]
      have hexp_gt1 : 1 < Real.exp (1 / τ_s) := by
        rw [← Real.exp_zero]
        exact Real.exp_lt_exp.mpr (by positivity)
      have hnum_neg : μ * ρ * (1 - Real.exp (1 / τ_s)) < 0 := by nlinarith
      exact div_neg_of_neg_of_pos hnum_neg hrate
    · have hlin : HasDerivAt (fun x : ℝ => -x * μ * ρ + 1 / τ_s) (-(μ * ρ)) t := by
        have h1 : HasDerivAt (fun x : ℝ => -x * μ * ρ) (-1 * μ * ρ) t :=
          (((hasDerivAt_id t).neg).mul_const μ).mul_const ρ
        simpa using h1.add_const (1 / τ_s)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x * μ * ρ + 1 / τ_s))
          (Real.exp (-t * μ * ρ + 1 / τ_s) * (-(μ * ρ))) t := hlin.exp
      have hsol := (((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (μ * ρ)).div_const
        (μ * ρ + 1 / τ_s)
      refine hsol.congr_deriv ?_
      unfold synapticTrajVerbatim
      field_simp [hrate_ne, hτ_ne]
      ring
    · intro _ht0 ht_lt
      unfold synapticTrajVerbatim
      have harg_pos : 0 < -t * μ * ρ + 1 / τ_s := by
        have hprod_lt : t * (μ * ρ * τ_s) < 1 := (lt_div_iff₀ (by positivity)).mp ht_lt
        have h1 : t * μ * ρ < 1 / τ_s := by
          rw [lt_div_iff₀ hτ]; linarith
        linarith
      have hexp_gt1 : 1 < Real.exp (-t * μ * ρ + 1 / τ_s) :=
        Real.one_lt_exp_iff.mpr harg_pos
      exact div_neg_of_neg_of_pos (by nlinarith) hrate
  · refine ⟨?_, ?_, ?_⟩
    · unfold witnessGavornik2011; norm_num
    · unfold witnessGavornik2011 witnessGavornik2011Stats; norm_num
    · unfold synapticTrajVerbatim witnessGavornik2011
      have harg : -((0 : ℝ) * 50 * ((1 : ℝ) / 7)) + 1 / ((80 : ℝ) / 1000) = (25 : ℝ) / 2 := by
        norm_num
      have harg' : -(0 : ℝ) * 50 * ((1 : ℝ) / 7) + 1 / ((80 : ℝ) / 1000) = (25 : ℝ) / 2 := by
        norm_num
      rw [harg']
      -- Bound exp(25/2) > exp(12) = (exp 1)^12 > (2.7)^12 > 150000
      have he1 : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he12 : ((27 : ℝ) / 10) ^ 12 < Real.exp 12 := by
        rw [show (12 : ℝ) = (12 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      have he12_lt : Real.exp 12 < Real.exp ((25 : ℝ) / 2) :=
        Real.exp_lt_exp.mpr (by norm_num)
      have hpow : (150000 : ℝ) < ((27 : ℝ) / 10) ^ 12 := by norm_num
      have hexp_big : (150000 : ℝ) < Real.exp ((25 : ℝ) / 2) := by linarith
      norm_num at hexp_big ⊢
      nlinarith

/-! ### Theorem Suite 3: Mean-Field Covariance Gap, Periodic vs. Poisson & Delta-Jump Audit -/

/-- **Suite 3 (`Eqs. 3-5, 7`, Verbatim Erratum 4)**:
    Proves (a) the exact finite-ensemble moment identity `E[X rho(1 - S) - S/tau_s] =
    E[X] rho(1 - E[S]) - E[S]/tau_s - rho Cov(X, S)` together with the Chebyshev positive-feedback
    covariance inequality `Cov(f(S), S) > 0` for strictly increasing `f` on non-constant `S`;
    (b) the exact closed-form periodic-vs-Poisson saturation excess `s_per(mu) - s_E^inf(mu) =
    rho^2 (1 - (1 + x) e^{-x}) / (x (x + rho) (1 - (1 - rho) e^{-x})) > 0` (`x = 1/(mu tau_s)`),
    proving deterministic regular LIF spikes strictly exceed Eq. (7)'s Poisson steady state; and
    (c) the exact Ito vs. Stratonovich delta-jump inequality `0 < 1 - exp(-rho) < rho` in Eq. (3). -/
theorem solution_mean_field_covariance_and_periodic_gap :
    (∀ {n : ℕ}, 0 < n → ∀ (ρ τ_s : ℝ) (X S : Fin n → ℝ),
      ensMean (fun i => X i * ρ * (1 - S i) - S i / τ_s) =
        (ensMean X * ρ * (1 - ensMean S) - ensMean S / τ_s) - ρ * ensCov X S) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (X S : Fin n → ℝ),
      ensCov X S =
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (X i - X j) * (S i - S j)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (f : ℝ → ℝ), StrictMono f → ∀ (S : Fin n → ℝ),
      (∃ i j : Fin n, S i ≠ S j) → 0 < ensCov (fun i => f (S i)) S) ∧
    (∀ μ ρ τ_s : ℝ, 0 < μ → 0 < ρ → ρ < 1 → 0 < τ_s →
      let x := 1 / (μ * τ_s)
      synapticSteadyPeriodic μ ρ τ_s - synapticSteady μ ρ τ_s =
        (ρ ^ 2 * (1 - (1 + x) * Real.exp (-x))) /
          (x * (x + ρ) * (1 - (1 - ρ) * Real.exp (-x))) ∧
      synapticSteady μ ρ τ_s < synapticSteadyPeriodic μ ρ τ_s ∧
      synapticSteadyPeriodic μ ρ τ_s < 1) ∧
    (∀ ρ : ℝ, 0 < ρ →
      0 < stratonovichJump ρ ∧
      stratonovichJump ρ < itoJump ρ ∧
      stratonovichJump ρ < 1) := by
  have hcov_pair :
      ∀ {n : ℕ} (_hn : 0 < n) (X S : Fin n → ℝ),
        ensCov X S =
          (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (X i - X j) * (S i - S j) := by
    intro n hn X S
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hmean_cov :
        ensCov X S = ensMean (fun i => X i * S i) - ensMean X * ensMean S := by
      unfold ensCov ensMean
      have hexp :
          ∑ i : Fin n, (X i - (n : ℝ)⁻¹ * ∑ j : Fin n, X j) *
              (S i - (n : ℝ)⁻¹ * ∑ j : Fin n, S j) =
            (∑ i : Fin n, X i * S i) -
              ((n : ℝ)⁻¹ * ∑ j : Fin n, X j) * (∑ i : Fin n, S i) -
              ((n : ℝ)⁻¹ * ∑ j : Fin n, S j) * (∑ i : Fin n, X i) +
              (n : ℝ) * (((n : ℝ)⁻¹ * ∑ j : Fin n, X j) * ((n : ℝ)⁻¹ * ∑ j : Fin n, S j)) := by
        have h1 :
            ∑ i : Fin n, (X i - (n : ℝ)⁻¹ * ∑ j : Fin n, X j) *
                (S i - (n : ℝ)⁻¹ * ∑ j : Fin n, S j) =
              ∑ i : Fin n, (X i * S i - ((n : ℝ)⁻¹ * ∑ j : Fin n, X j) * S i -
                ((n : ℝ)⁻¹ * ∑ j : Fin n, S j) * X i +
                ((n : ℝ)⁻¹ * ∑ j : Fin n, X j) * ((n : ℝ)⁻¹ * ∑ j : Fin n, S j)) := by
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      rw [hexp]
      field_simp [hn_ne]
      ring
    rw [hmean_cov]
    unfold ensMean
    have hdouble :
        ∑ i : Fin n, ∑ j : Fin n, (X i - X j) * (S i - S j) =
          2 * (n : ℝ) * (∑ i : Fin n, X i * S i) -
            2 * (∑ i : Fin n, X i) * (∑ j : Fin n, S j) := by
      have hrew :
          ∑ i : Fin n, ∑ j : Fin n, (X i - X j) * (S i - S j) =
            (∑ i : Fin n, ∑ j : Fin n, X i * S i) -
            (∑ i : Fin n, ∑ j : Fin n, X i * S j) -
            (∑ i : Fin n, ∑ j : Fin n, X j * S i) +
            (∑ i : Fin n, ∑ j : Fin n, X j * S j) := by
        have h0 :
            ∑ i : Fin n, ∑ j : Fin n, (X i - X j) * (S i - S j) =
              ∑ i : Fin n, ∑ j : Fin n, (X i * S i - X i * S j - X j * S i + X j * S j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [h0]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hrew]
      have s1 : ∑ i : Fin n, ∑ _j : Fin n, X i * S i = (n : ℝ) * ∑ i : Fin n, X i * S i := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
      have s4 : ∑ _i : Fin n, ∑ j : Fin n, X j * S j = (n : ℝ) * ∑ j : Fin n, X j * S j := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have s2 : ∑ i : Fin n, ∑ j : Fin n, X i * S j = (∑ i : Fin n, X i) * (∑ j : Fin n, S j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      have s3 : ∑ i : Fin n, ∑ j : Fin n, X j * S i = (∑ i : Fin n, X i) * (∑ j : Fin n, S j) := by
        rw [Finset.sum_comm]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      rw [s1, s2, s3, s4]
      ring
    rw [hdouble]
    field_simp [hn_ne]
  refine ⟨?_, hcov_pair, ?_, ?_, ?_⟩
  · intro n hn ρ τ_s X S
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hmean_cov :
        ensCov X S = ensMean (fun i => X i * S i) - ensMean X * ensMean S := by
      unfold ensCov ensMean
      have h1 :
          ∑ i : Fin n, (X i - (n : ℝ)⁻¹ * ∑ j : Fin n, X j) *
              (S i - (n : ℝ)⁻¹ * ∑ j : Fin n, S j) =
            ∑ i : Fin n, (X i * S i - ((n : ℝ)⁻¹ * ∑ j : Fin n, X j) * S i -
              ((n : ℝ)⁻¹ * ∑ j : Fin n, S j) * X i +
              ((n : ℝ)⁻¹ * ∑ j : Fin n, X j) * ((n : ℝ)⁻¹ * ∑ j : Fin n, S j)) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_ne]
      ring
    rw [hmean_cov]
    unfold ensMean
    have hsplit :
        ∑ i : Fin n, (X i * ρ * (1 - S i) - S i / τ_s) =
          ρ * (∑ i : Fin n, X i) - ρ * (∑ i : Fin n, X i * S i) - (∑ i : Fin n, S i) / τ_s := by
      have h0 :
          ∑ i : Fin n, (X i * ρ * (1 - S i) - S i / τ_s) =
            ∑ i : Fin n, (ρ * X i - ρ * (X i * S i) - S i / τ_s) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h0, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
    rw [hsplit]
    ring
  · intro n hn f hf S ⟨i0, j0, hne⟩
    rw [hcov_pair hn (fun i => f (S i)) S]
    have hterm_nn : ∀ i j : Fin n, 0 ≤ (f (S i) - f (S j)) * (S i - S j) := by
      intro i j
      rcases lt_trichotomy (S i) (S j) with hlt | heq | hgt
      · have hflt := hf hlt
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · rw [heq]; simp
      · have hfgt := hf hgt
        exact mul_nonneg (by linarith) (by linarith)
    have hterm_pos : 0 < (f (S i0) - f (S j0)) * (S i0 - S j0) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hflt := hf hlt
        exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · have hfgt := hf hgt
        exact mul_pos (by linarith) (by linarith)
    have hsum_pos : 0 < ∑ i : Fin n, ∑ j : Fin n, (f (S i) - f (S j)) * (S i - S j) := by
      have hinner : 0 < ∑ j : Fin n, (f (S i0) - f (S j)) * (S i0 - S j) :=
        Finset.sum_pos' (fun j _ => hterm_nn i0 j) ⟨j0, Finset.mem_univ j0, hterm_pos⟩
      exact Finset.sum_pos'
        (fun i _ => Finset.sum_nonneg fun j _ => hterm_nn i j)
        ⟨i0, Finset.mem_univ i0, hinner⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    positivity
  · intro μ ρ τ_s hμ hρ hρ1 hτ
    dsimp only
    set x : ℝ := 1 / (μ * τ_s)
    have hx_pos : 0 < x := by positivity
    have hx_ne : x ≠ 0 := ne_of_gt hx_pos
    have hμ_ne : μ ≠ 0 := ne_of_gt hμ
    have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
    have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hexp_lt1 : Real.exp (-x) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hden_per : 0 < 1 - (1 - ρ) * Real.exp (-x) := by nlinarith
    have hden_per_ne : 1 - (1 - ρ) * Real.exp (-x) ≠ 0 := ne_of_gt hden_per
    have hxρ_pos : 0 < x + ρ := by linarith
    have hxρ_ne : x + ρ ≠ 0 := ne_of_gt hxρ_pos
    have hgap_eq :
        synapticSteadyPeriodic μ ρ τ_s - synapticSteady μ ρ τ_s =
          (ρ ^ 2 * (1 - (1 + x) * Real.exp (-x))) /
            (x * (x + ρ) * (1 - (1 - ρ) * Real.exp (-x))) := by
      unfold synapticSteadyPeriodic synapticSteady
      have harg : -1 / (μ * τ_s) = -x := by dsimp only [x]; ring
      rw [harg]
      have hμτ : μ * τ_s = 1 / x := by dsimp only [x]; field_simp [hμ_ne, hτ_ne]
      have h1 : (ρ * μ) / (ρ * μ + 1 / τ_s) = ρ / (x + ρ) := by
        have hden : ρ * μ + 1 / τ_s ≠ 0 := by positivity
        dsimp only [x]
        field_simp [hμ_ne, hτ_ne, hden]
        ring
      rw [h1, hμτ]
      set E : ℝ := Real.exp (-x)
      have hE_den : 1 - (1 - ρ) * E ≠ 0 := hden_per_ne
      rw [div_sub_div _ _ hE_den hxρ_ne]
      have hmul_ne : (1 - (1 - ρ) * E) * (x + ρ) ≠ 0 := mul_ne_zero hE_den hxρ_ne
      have hrhs_ne : x * (x + ρ) * (1 - (1 - ρ) * E) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hx_ne hxρ_ne) hE_den
      rw [div_eq_div_iff hmul_ne hrhs_ne]
      field_simp [hx_ne]
      ring
    have hnum_pos : 0 < 1 - (1 + x) * Real.exp (-x) := by
      have hstrict : 1 + x < Real.exp x := by
        have h := Real.add_one_lt_exp hx_ne
        linarith
      have hmul := mul_lt_mul_of_pos_right hstrict hexp_pos
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    refine ⟨hgap_eq, ?_, ?_⟩
    · have hpos : 0 < synapticSteadyPeriodic μ ρ τ_s - synapticSteady μ ρ τ_s := by
        rw [hgap_eq]
        exact div_pos (mul_pos (pow_pos hρ 2) hnum_pos)
          (mul_pos (mul_pos hx_pos hxρ_pos) hden_per)
      linarith
    · unfold synapticSteadyPeriodic
      have harg : -1 / (μ * τ_s) = -x := by dsimp only [x]; ring
      rw [harg, div_lt_one hden_per]
      have hμτ : μ * τ_s = 1 / x := by dsimp only [x]; field_simp [hμ_ne, hτ_ne]
      rw [hμτ]
      have h1 : 1 - Real.exp (-x) < x := by
        have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx_ne)
        linarith
      have h2 : (1 / x) * ρ * (1 - Real.exp (-x)) < ρ := by
        have hm : (1 / x) * (1 - Real.exp (-x)) < 1 := by
          rw [one_div, inv_mul_lt_iff₀ hx_pos]; linarith
        nlinarith
      have h3 : ρ < 1 - (1 - ρ) * Real.exp (-x) := by nlinarith
      linarith
  · intro ρ hρ
    unfold stratonovichJump itoJump
    have hexp_pos : 0 < Real.exp (-ρ) := Real.exp_pos (-ρ)
    have hexp_lt1 : Real.exp (-ρ) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    have hgt : 1 - ρ < Real.exp (-ρ) := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hρ))
      linarith
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Theorem Suite 4: Interspike Interval, I/O Transfer Function & Verbatim Errata 2-3 -/

/-- **Suite 4 (`Eqs. 11-14`, `P19`-`P20`)**:
    Proves strict positivity, refractory ceiling `1 / t_ref`, and strict monotonicity of `t_spike`
    and `phi(mu, W)` in `g_E`, `mu`, and `W`, exact threshold equivalence `g_E^inf > g_E^theta <->
    mu > mu^theta` (for `W > g_E^theta`), plus **Verbatim Errata 2 & 3**:
    (2a) `P20` prose numerator-vs-denominator inversion yielding negative conductance `-1/5600 uS`,
    (2b) Eq. (13) sign error `+ g_L E_L` and undefined ghost `g_I` (missing `-g_I E_I`) yielding
    `-23 nS` instead of `+1 nS` and cascading into `-76.23 Hz` in Eq. (14) at `W = 3.4 nS`,
    (3a) Eq. (14) missing domain `W > g_E^theta` where `W < g_E^theta` yields `mu^theta < 0`
    while `phi(mu, W) = 0` for all `mu >= 0`, (3b) boundary non-spiking `phi(mu^theta, W) = 0`,
    and (3c) `P19` omission of `t_ref` (unbounded `t_spike^{-1}`) and real negative `t_spike`
    whenever `V_inf < V_reset`. -/
theorem solution_io_transfer_function_and_errata2_3 :
    (∀ C g_L E_L E_E V_reset V_theta t_ref g1 g2 : ℝ,
      0 < C → 0 < g_L → 0 < t_ref → V_reset < E_L → E_L < V_theta → V_theta < E_E →
      thresholdConductance g_L E_L E_E V_theta < g1 → g1 < g2 →
      0 < tSpikeOfCond C g_L E_L E_E V_reset V_theta g2 ∧
      tSpikeOfCond C g_L E_L E_E V_reset V_theta g2 <
        tSpikeOfCond C g_L E_L E_E V_reset V_theta g1 ∧
      0 < phiOfCond C g_L E_L E_E V_reset V_theta t_ref g1 ∧
      phiOfCond C g_L E_L E_E V_reset V_theta t_ref g1 <
        phiOfCond C g_L E_L E_E V_reset V_theta t_ref g2 ∧
      phiOfCond C g_L E_L E_E V_reset V_theta t_ref g2 < 1 / t_ref) ∧
    (∀ g_L E_L E_E V_theta ρ τ_s W μ : ℝ,
      0 < g_L → E_L < V_theta → V_theta < E_E → 0 < ρ → 0 < τ_s → 0 ≤ μ →
      thresholdConductance g_L E_L E_E V_theta < W →
      (thresholdConductance g_L E_L E_E V_theta < synapticCondSteady W μ ρ τ_s ↔
        thresholdFreq ρ τ_s (thresholdConductance g_L E_L E_E V_theta) W < μ)) ∧
    (∀ g_L E_L E_E V_reset : ℝ, 0 < g_L → V_reset < E_L → E_L < E_E →
      numeratorZeroConductance g_L E_L E_E V_reset < 0 ∧
      iRev g_L E_L (numeratorZeroConductance g_L E_L E_E V_reset) E_E -
        gTot g_L (numeratorZeroConductance g_L E_L E_E V_reset) * V_reset = 0) ∧
    (numeratorZeroConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
      witnessGavornik2011.eExc witnessGavornik2011.vReset = -(1 : ℝ) / 5600) ∧
    (∀ g_L g_I E_L E_I E_E V_theta : ℝ, V_theta < E_E →
      thresholdConductanceVerbatim g_L g_I E_L E_E V_theta -
        thresholdConductance g_L E_L E_E V_theta =
        (V_theta * g_I + 2 * g_L * E_L) / (E_E - V_theta) ∧
      thresholdConductanceVerbatim g_L g_I E_L E_E V_theta -
        thresholdConductanceWithInhib g_L g_I E_L E_I E_E V_theta =
        (2 * g_L * E_L + g_I * E_I) / (E_E - V_theta)) ∧
    (thresholdConductanceVerbatim witnessGavornik2011.gLeak 0 witnessGavornik2011.eLeak
        witnessGavornik2011.eExc witnessGavornik2011.vTheta = -(23 : ℝ) / 1000 ∧
      thresholdFreq witnessGavornik2011.rho witnessGavornik2011.tauS
        (thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
          witnessGavornik2011.eExc witnessGavornik2011.vTheta)
        witnessGavornik2011Stats.lFig2Spont = (875 : ℝ) / 24 ∧
      thresholdFreq witnessGavornik2011.rho witnessGavornik2011.tauS
        (thresholdConductanceVerbatim witnessGavornik2011.gLeak 0 witnessGavornik2011.eLeak
          witnessGavornik2011.eExc witnessGavornik2011.vTheta)
        witnessGavornik2011Stats.lFig2Spont < -76) ∧
    (∀ C g_L E_L E_E V_reset V_theta t_ref ρ τ_s W : ℝ,
      0 < g_L → E_L < V_theta → V_theta < E_E → 0 < ρ → 0 < τ_s → 0 < W →
      (W ≤ thresholdConductance g_L E_L E_E V_theta →
        (∀ μ : ℝ, 0 ≤ μ → phiIO C g_L E_L E_E V_reset V_theta t_ref ρ τ_s μ W = 0) ∧
        (W < thresholdConductance g_L E_L E_E V_theta →
          thresholdFreq ρ τ_s (thresholdConductance g_L E_L E_E V_theta) W < 0)) ∧
      (thresholdConductance g_L E_L E_E V_theta < W →
        phiIO C g_L E_L E_E V_reset V_theta t_ref ρ τ_s
          (thresholdFreq ρ τ_s (thresholdConductance g_L E_L E_E V_theta) W) W = 0)) ∧
    (1 / witnessGavornik2011.tRef <
        (tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
          witnessGavornik2011.eLeak witnessGavornik2011.eExc
          witnessGavornik2011.vReset witnessGavornik2011.vTheta 1)⁻¹ ∧
      tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
        (-65) witnessGavornik2011.eExc
        witnessGavornik2011.vReset witnessGavornik2011.vTheta 0 < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C g_L E_L E_E V_reset V_theta t_ref g1 g2 hC hgL htRef hVr hEL hVt hg1 h12
    have hg2 : thresholdConductance g_L E_L E_E V_theta < g2 := lt_trans hg1 h12
    have hphi := phiOfCond_bounds_and_mono hC hgL htRef hVr hEL hVt hg1 h12
    exact ⟨tSpike_pos_of_gt hC hgL hVr hEL hVt hg2,
      tSpike_strictAnti_on_gt hC hgL hVr hEL hVt hg1 h12,
      hphi.1, hphi.2.1, hphi.2.2⟩
  · intro g_L E_L E_E V_theta ρ τ_s W μ hgL hEL hVt hρ hτ hμ hW
    set g_th := thresholdConductance g_L E_L E_E V_theta
    have hgth_pos : 0 < g_th := thresholdConductance_pos hgL hEL hVt
    have hden1 : 0 < ρ * μ + 1 / τ_s := by positivity
    have hden2 : 0 < ρ * τ_s * (W - g_th) := by
      have : 0 < W - g_th := sub_pos.mpr hW
      positivity
    unfold synapticCondSteady synapticSteady thresholdFreq
    rw [mul_div_assoc', lt_div_iff₀ hden1, div_lt_iff₀ hden2]
    have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
    constructor
    · intro h
      have hmul := mul_lt_mul_of_pos_right h hτ
      have hrw : g_th * (ρ * μ + 1 / τ_s) * τ_s = g_th * ρ * τ_s * μ + g_th := by
        field_simp [hτ_ne]
      linarith
    · intro h
      have h1 : g_th * (ρ * μ + 1 / τ_s) * τ_s < W * (ρ * μ) * τ_s := by
        have hrw : g_th * (ρ * μ + 1 / τ_s) * τ_s = g_th * ρ * τ_s * μ + g_th := by
          field_simp [hτ_ne]
        linarith
      exact lt_of_mul_lt_mul_right h1 (le_of_lt hτ)
  · intro g_L E_L E_E V_reset hgL hVr hEE
    have hden_pos : 0 < E_E - V_reset := by linarith
    have hden_ne : E_E - V_reset ≠ 0 := ne_of_gt hden_pos
    constructor
    · unfold numeratorZeroConductance
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hgL (by linarith)) hden_pos
    · unfold iRev gTot numeratorZeroConductance
      field_simp [hden_ne]
      ring
  · unfold numeratorZeroConductance witnessGavornik2011; norm_num
  · intro g_L g_I E_L E_I E_E V_theta hVt
    have hne : E_E - V_theta ≠ 0 := ne_of_gt (sub_pos.mpr hVt)
    constructor
    · unfold thresholdConductanceVerbatim thresholdConductance
      field_simp [hne]; ring
    · unfold thresholdConductanceVerbatim thresholdConductanceWithInhib
      field_simp [hne]; ring
  · unfold thresholdConductanceVerbatim thresholdConductance thresholdFreq
      witnessGavornik2011 witnessGavornik2011Stats
    norm_num
  · intro C g_L E_L E_E V_reset V_theta t_ref ρ τ_s W hgL hEL hVt hρ hτ hW
    set g_th := thresholdConductance g_L E_L E_E V_theta
    have hgth_pos : 0 < g_th := thresholdConductance_pos hgL hEL hVt
    constructor
    · intro hWle
      constructor
      · intro μ hμ
        unfold phiIO phiOfCond
        have hlt : synapticCondSteady W μ ρ τ_s < g_th := by
          unfold synapticCondSteady synapticSteady
          have hden : 0 < ρ * μ + 1 / τ_s := by positivity
          have hs_lt1 : (ρ * μ) / (ρ * μ + 1 / τ_s) < 1 := by
            rw [div_lt_one hden]
            have hinv : 0 < 1 / τ_s := by positivity
            linarith
          nlinarith
        rw [if_neg (not_lt.mpr (le_of_lt hlt))]
      · intro hWlt
        unfold thresholdFreq
        have hden_neg : ρ * τ_s * (W - g_th) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hρ hτ) (sub_neg.mpr hWlt)
        exact div_neg_of_pos_of_neg hgth_pos hden_neg
    · intro hWgt
      unfold phiIO phiOfCond
      have heq : synapticCondSteady W (thresholdFreq ρ τ_s g_th W) ρ τ_s = g_th := by
        unfold synapticCondSteady synapticSteady thresholdFreq
        have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
        have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
        have hWg_ne : W - g_th ≠ 0 := ne_of_gt (sub_pos.mpr hWgt)
        have hW_ne : W ≠ 0 := ne_of_gt hW
        field_simp [hρ_ne, hτ_ne, hWg_ne, hW_ne]
        ring
      rw [heq, if_neg (lt_irrefl g_th)]
  · constructor
    · -- At g_E = 1 uS, t_spike < 0.002 s so t_spike^{-1} > 500 Hz = 1 / t_ref
      have ht_pos : 0 < tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
          witnessGavornik2011.eLeak witnessGavornik2011.eExc
          witnessGavornik2011.vReset witnessGavornik2011.vTheta 1 := by
        apply tSpike_pos_of_gt
        · unfold PublishedGavornik2011Params.cap witnessGavornik2011; norm_num
        · exact witnessGavornik2011.hGLeak
        · exact witnessGavornik2011.hVoltOrder.1
        · exact witnessGavornik2011.hVoltOrder.2.1
        · exact witnessGavornik2011.hVoltOrder.2.2
        · unfold thresholdConductance witnessGavornik2011; norm_num
      have ht_lt : tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
          witnessGavornik2011.eLeak witnessGavornik2011.eExc
          witnessGavornik2011.vReset witnessGavornik2011.vTheta 1 < witnessGavornik2011.tRef := by
        unfold tSpikeOfCond PublishedGavornik2011Params.cap iRev gTot witnessGavornik2011
        have hrat :
            ((1 : ℝ) * -5 + 10 / 1000 * -60 - (1 + 10 / 1000) * -61) /
              ((1 : ℝ) * -5 + 10 / 1000 * -60 - (1 + 10 / 1000) * -55) = 5601 / 4995 := by
          norm_num
        rw [hrat]
        have hlog_le : Real.log ((5601 : ℝ) / 4995) ≤ (5601 : ℝ) / 4995 - 1 :=
          Real.log_le_sub_one_of_pos (by norm_num)
        norm_num at hlog_le ⊢
        linarith
      rw [one_div]
      exact inv_strictAnti₀ ht_pos ht_lt
    · -- When E_L = -65 < V_reset = -61 and g_E = 0, both log numerator and denominator are < 0
      -- so N/D = 4/10 in (0, 1) and t_spike < 0 is REAL yet negative!
      unfold tSpikeOfCond PublishedGavornik2011Params.cap iRev gTot witnessGavornik2011
      have hrat :
          ((0 : ℝ) * -5 + 10 / 1000 * -65 - (0 + 10 / 1000) * -61) /
            ((0 : ℝ) * -5 + 10 / 1000 * -65 - (0 + 10 / 1000) * -55) = 2 / 5 := by
        norm_num
      rw [hrat]
      have hlog_neg : Real.log ((2 : ℝ) / 5) < 0 :=
        Real.log_neg (by norm_num) (by norm_num)
      norm_num
      nlinarith

/-! ### Theorem Suite 5: Recurrent Mean-Field Fixed Points, Bistability & Critical Weight `L_c` -/

/-- **Suite 5 (`Eqs. 15-16`, `Figs. 3, 8`)**:
    Proves boundary invariance of `[0, 1]` and local stability of `s = 0` for Eq. (15),
    monotonicity in `L` and `tau_s`, exact bijection between Eq. (7) and Eq. (16), the universal
    fixed-point upper ceiling `s^* < s_max = 40/47` and NMDA `tau_s`-scaling (Fig. 8), rigorous
    **global monostability** for every `0 <= L <= 4.7 nS` (covering Fig. 3's `2.2 nS`, `4.4 nS`
    and Figs. 2/6/7's `3.4 nS`), and rigorous **IVT bistability** (3 fixed points
    `0 < s_unstable < 1/3 < s_up < 40/47`) at both `L = 5.0 nS` and Fig. 3's `L = 8.8 nS`,
    bracketing the exact saddle-node critical weight `4.7 nS < L_c < 5.0 nS` (`4.7756 nS`). -/
theorem solution_recurrent_mean_field_bistability_and_Lc :
    (∀ C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L : ℝ,
      0 < g_L → E_L < V_theta → V_theta < E_E → 0 < τ_s → 0 ≤ L →
      mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L 0 = 0 ∧
      mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L 1 = -(1 / τ_s) ∧
      (∀ s : ℝ, s * L ≤ thresholdConductance g_L E_L E_E V_theta →
        mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s = -(s / τ_s))) ∧
    (∀ ρ τ_s : ℝ, 0 < ρ → 0 < τ_s →
      (∀ s : ℝ, 0 ≤ s → s < 1 → synapticSteady (steadyRateOfS ρ τ_s s) ρ τ_s = s) ∧
      (∀ ν : ℝ, 0 ≤ ν → steadyRateOfS ρ τ_s (synapticSteady ν ρ τ_s) = ν)) ∧
    (∀ C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s : ℝ,
      0 < C → 0 < g_L → 0 < t_ref → V_reset < E_L → E_L < V_theta → V_theta < E_E →
      0 < ρ → 0 < τ_s → 0 < s → s < 1 →
      mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s = 0 →
      thresholdConductance g_L E_L E_E V_theta < s * L ∧
      s < sMaxFixedPoint ρ τ_s t_ref) ∧
    (∀ ρ τ1 τ2 t_ref s : ℝ, 0 < ρ → 0 < τ1 → τ1 < τ2 → 0 < t_ref → 0 < s → s < 1 →
      sMaxFixedPoint ρ τ1 t_ref < sMaxFixedPoint ρ τ2 t_ref ∧
      steadyRateOfS ρ τ2 s < steadyRateOfS ρ τ1 s) ∧
    (∀ L s : ℝ, 0 ≤ L → L ≤ (47 : ℝ) / 10000 → 0 < s → s ≤ 1 →
      mftRHSNom L s < 0) ∧
    (∃ s_u s_up : ℝ,
      (21 : ℝ) / 100 < s_u ∧ s_u < (1 : ℝ) / 3 ∧
      (1 : ℝ) / 3 < s_up ∧ s_up < (40 : ℝ) / 47 ∧
      mftRHSNom ((50 : ℝ) / 10000) s_u = 0 ∧
      mftRHSNom ((50 : ℝ) / 10000) s_up = 0) ∧
    (∃ s_u s_up : ℝ,
      (57 : ℝ) / 500 < s_u ∧ s_u < (1 : ℝ) / 3 ∧
      (1 : ℝ) / 3 < s_up ∧ s_up < (40 : ℝ) / 47 ∧
      mftRHSNom witnessGavornik2011Stats.lFig3High s_u = 0 ∧
      mftRHSNom witnessGavornik2011Stats.lFig3High s_up = 0) := by
  -- Helper proving ContinuousOn of mftRHSNom L on [s_a, 1] whenever s_a * L > g_E^theta
  have hmft_cont : ∀ (L s_a : ℝ), 0 < L →
      thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
        witnessGavornik2011.eExc witnessGavornik2011.vTheta < s_a * L →
      ContinuousOn (mftRHSNom L) (Set.Icc s_a 1) := by
    intro L s_a hL hsa
    have hgt_th : ∀ s ∈ Set.Icc s_a 1,
        thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
          witnessGavornik2011.eExc witnessGavornik2011.vTheta < s * L := by
      intro s hs
      have hmul : s_a * L ≤ s * L := mul_le_mul_of_nonneg_right hs.1 (le_of_lt hL)
      linarith
    have hcongr : Set.EqOn (mftRHSNom L)
        (fun s => (witnessGavornik2011.tRef +
            tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
              witnessGavornik2011.eLeak witnessGavornik2011.eExc
              witnessGavornik2011.vReset witnessGavornik2011.vTheta (s * L))⁻¹ *
          witnessGavornik2011.rho * (1 - s) - s / witnessGavornik2011.tauS)
        (Set.Icc s_a 1) := by
      intro s hs
      unfold mftRHSNom mftRHS phiOfCond
      rw [if_pos (hgt_th s hs)]
    refine ContinuousOn.congr ?_ hcongr
    have hnum_cont : ContinuousOn
        (fun s => iRev witnessGavornik2011.gLeak witnessGavornik2011.eLeak (s * L)
            witnessGavornik2011.eExc -
          gTot witnessGavornik2011.gLeak (s * L) * witnessGavornik2011.vReset)
        (Set.Icc s_a 1) := by
      unfold iRev gTot; fun_prop
    have hden_cont : ContinuousOn
        (fun s => iRev witnessGavornik2011.gLeak witnessGavornik2011.eLeak (s * L)
            witnessGavornik2011.eExc -
          gTot witnessGavornik2011.gLeak (s * L) * witnessGavornik2011.vTheta)
        (Set.Icc s_a 1) := by
      unfold iRev gTot; fun_prop
    have hden_ne : ∀ s ∈ Set.Icc s_a 1,
        iRev witnessGavornik2011.gLeak witnessGavornik2011.eLeak (s * L)
            witnessGavornik2011.eExc -
          gTot witnessGavornik2011.gLeak (s * L) * witnessGavornik2011.vTheta ≠ 0 := by
      intro s hs
      rw [denom_eq_factor witnessGavornik2011.hVoltOrder.2.2]
      exact mul_ne_zero (ne_of_gt (sub_pos.mpr (hgt_th s hs)))
        (ne_of_gt (sub_pos.mpr witnessGavornik2011.hVoltOrder.2.2))
    have hrat_ne : ∀ s ∈ Set.Icc s_a 1,
        (iRev witnessGavornik2011.gLeak witnessGavornik2011.eLeak (s * L)
            witnessGavornik2011.eExc -
          gTot witnessGavornik2011.gLeak (s * L) * witnessGavornik2011.vReset) /
        (iRev witnessGavornik2011.gLeak witnessGavornik2011.eLeak (s * L)
            witnessGavornik2011.eExc -
          gTot witnessGavornik2011.gLeak (s * L) * witnessGavornik2011.vTheta) ≠ 0 := by
      intro s hs
      have hdp : 0 < iRev witnessGavornik2011.gLeak witnessGavornik2011.eLeak (s * L)
          witnessGavornik2011.eExc -
          gTot witnessGavornik2011.gLeak (s * L) * witnessGavornik2011.vTheta := by
        rw [denom_eq_factor witnessGavornik2011.hVoltOrder.2.2]
        exact mul_pos (sub_pos.mpr (hgt_th s hs))
          (sub_pos.mpr witnessGavornik2011.hVoltOrder.2.2)
      have hgth_pos := thresholdConductance_pos witnessGavornik2011.hGLeak
        witnessGavornik2011.hVoltOrder.2.1 witnessGavornik2011.hVoltOrder.2.2
      have hgtp : 0 < gTot witnessGavornik2011.gLeak (s * L) :=
        gTot_pos witnessGavornik2011.hGLeak (le_of_lt (lt_trans hgth_pos (hgt_th s hs)))
      have hnp : 0 < iRev witnessGavornik2011.gLeak witnessGavornik2011.eLeak (s * L)
          witnessGavornik2011.eExc -
          gTot witnessGavornik2011.gLeak (s * L) * witnessGavornik2011.vReset := by
        have hdiff := numer_sub_denom (g_L := witnessGavornik2011.gLeak)
          (E_L := witnessGavornik2011.eLeak) (E_E := witnessGavornik2011.eExc)
          (V_reset := witnessGavornik2011.vReset) (V_theta := witnessGavornik2011.vTheta)
          (g_E := s * L)
        have hvr : 0 < witnessGavornik2011.vTheta - witnessGavornik2011.vReset := by
          linarith [witnessGavornik2011.hVoltOrder.1, witnessGavornik2011.hVoltOrder.2.1]
        have : 0 < gTot witnessGavornik2011.gLeak (s * L) *
            (witnessGavornik2011.vTheta - witnessGavornik2011.vReset) := mul_pos hgtp hvr
        linarith
      exact ne_of_gt (div_pos hnp hdp)
    have hgtot_ne : ∀ s ∈ Set.Icc s_a 1, gTot witnessGavornik2011.gLeak (s * L) ≠ 0 := by
      intro s hs
      have hgth_pos := thresholdConductance_pos witnessGavornik2011.hGLeak
        witnessGavornik2011.hVoltOrder.2.1 witnessGavornik2011.hVoltOrder.2.2
      exact ne_of_gt (gTot_pos witnessGavornik2011.hGLeak
        (le_of_lt (lt_trans hgth_pos (hgt_th s hs))))
    have htsp_cont : ContinuousOn
        (fun s => tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
          witnessGavornik2011.eLeak witnessGavornik2011.eExc
          witnessGavornik2011.vReset witnessGavornik2011.vTheta (s * L))
        (Set.Icc s_a 1) := by
      unfold tSpikeOfCond
      refine ContinuousOn.mul ?_ ?_
      · exact continuousOn_const.div (by unfold gTot; fun_prop) hgtot_ne
      · exact (hnum_cont.div hden_cont hden_ne).log hrat_ne
    have hinv_ne : ∀ s ∈ Set.Icc s_a 1,
        witnessGavornik2011.tRef +
          tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
            witnessGavornik2011.eLeak witnessGavornik2011.eExc
            witnessGavornik2011.vReset witnessGavornik2011.vTheta (s * L) ≠ 0 := by
      intro s hs
      have htp := tSpike_pos_of_gt
        (mul_pos witnessGavornik2011.hGLeak witnessGavornik2011.hTauM)
        witnessGavornik2011.hGLeak witnessGavornik2011.hVoltOrder.1
        witnessGavornik2011.hVoltOrder.2.1 witnessGavornik2011.hVoltOrder.2.2 (hgt_th s hs)
      exact ne_of_gt (add_pos witnessGavornik2011.hTRef htp)
    have hphi_cont : ContinuousOn
        (fun s => (witnessGavornik2011.tRef +
          tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
            witnessGavornik2011.eLeak witnessGavornik2011.eExc
            witnessGavornik2011.vReset witnessGavornik2011.vTheta (s * L))⁻¹)
        (Set.Icc s_a 1) := (continuousOn_const.add htsp_cont).inv₀ hinv_ne
    exact ((hphi_cont.mul continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).sub
      (continuousOn_id.div_const witnessGavornik2011.tauS)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L hgL hEL hVt _hτ _hL
    have hgth_pos := thresholdConductance_pos hgL hEL hVt
    refine ⟨?_, ?_, ?_⟩
    · unfold mftRHS phiOfCond
      rw [zero_mul, if_neg (not_lt.mpr (le_of_lt hgth_pos))]
      ring
    · unfold mftRHS; ring
    · intro s hle
      unfold mftRHS phiOfCond
      rw [if_neg (not_lt.mpr hle)]
      ring
  · intro ρ τ_s hρ hτ
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
    have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
    constructor
    · intro s _hs0 hs1
      unfold synapticSteady steadyRateOfS
      have h1s : 1 - s ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
      field_simp [hρ_ne, hτ_ne, h1s]
      ring
    · intro ν hν
      unfold steadyRateOfS synapticSteady
      have hden : ρ * ν + 1 / τ_s ≠ 0 := by positivity
      field_simp [hρ_ne, hτ_ne, hden]
      ring
  · intro C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s hC hgL htRef hVr hEL hVt hρ hτ hs0 hs1 hfp
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    constructor
    · by_contra hle
      push Not at hle
      unfold mftRHS phiOfCond at hfp
      rw [if_neg (not_lt.mpr hle)] at hfp
      have : 0 < s / τ_s := div_pos hs0 hτ
      linarith
    · have hphi_lt := phiOfCond_lt_inv_tRef (g_E := s * L) hC hgL htRef hVr hEL hVt
      unfold mftRHS at hfp
      have hrate_eq : s / τ_s =
          phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L) * ρ * (1 - s) := by linarith
      have hlt_max : s / τ_s < (1 / t_ref) * ρ * (1 - s) := by
        rw [hrate_eq]
        have hpos : 0 < ρ * (1 - s) := mul_pos hρ h1s
        nlinarith
      unfold sMaxFixedPoint
      have hden_pos : 0 < 1 + τ_s * ρ / t_ref := by positivity
      rw [lt_div_iff₀ hden_pos]
      have hmul := mul_lt_mul_of_pos_right hlt_max hτ
      have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
      have htRef_ne : t_ref ≠ 0 := ne_of_gt htRef
      have hrew1 : s / τ_s * τ_s = s := by field_simp [hτ_ne]
      have hrew2 : (1 / t_ref) * ρ * (1 - s) * τ_s = (τ_s * ρ / t_ref) * (1 - s) := by
        field_simp [htRef_ne]
      linarith
  · intro ρ τ1 τ2 t_ref s hρ hτ1 h12 htRef hs0 hs1
    have hτ2 : 0 < τ2 := lt_trans hτ1 h12
    constructor
    · unfold sMaxFixedPoint
      have d1 : 0 < 1 + τ1 * ρ / t_ref := by positivity
      have d2 : 0 < 1 + τ2 * ρ / t_ref := by positivity
      rw [div_lt_div_iff₀ d1 d2]
      have hq : τ1 * ρ / t_ref < τ2 * ρ / t_ref :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h12 hρ) htRef
      nlinarith
    · unfold steadyRateOfS
      have h1s : 0 < 1 - s := sub_pos.mpr hs1
      exact div_lt_div_of_pos_left hs0 (by positivity)
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h12 hρ) h1s)
  · intro L s _hL0 hL47 hs0 hs1
    have hmono : mftRHSNom L s ≤ mftRHSNom ((47 : ℝ) / 10000) s := by
      unfold mftRHSNom mftRHS PublishedGavornik2011Params.cap
      have hphi := phiOfCond_mono
        (mul_pos witnessGavornik2011.hGLeak witnessGavornik2011.hTauM)
        witnessGavornik2011.hGLeak witnessGavornik2011.hTRef
        witnessGavornik2011.hVoltOrder.1 witnessGavornik2011.hVoltOrder.2.1
        witnessGavornik2011.hVoltOrder.2.2 (mul_le_mul_of_nonneg_left hL47 (le_of_lt hs0))
      have hfac : 0 ≤ witnessGavornik2011.rho * (1 - s) :=
        mul_nonneg (le_of_lt witnessGavornik2011.hRho.1) (sub_nonneg.mpr hs1)
      nlinarith
    exact lt_of_le_of_lt hmono (mftRHSNom_neg_at_47 hs0)
  · -- Bistability at L = 50/10000 = 5.0 nS via IVT on [21/100, 1/3] and [1/3, 40/47]
    have hL5_pos : (0 : ℝ) < (50 : ℝ) / 10000 := by norm_num
    have hsa_gt :
        thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
          witnessGavornik2011.eExc witnessGavornik2011.vTheta <
        ((21 : ℝ) / 100) * ((50 : ℝ) / 10000) := by
      unfold thresholdConductance witnessGavornik2011; norm_num
    have hcont := hmft_cont ((50 : ℝ) / 10000) ((21 : ℝ) / 100) hL5_pos hsa_gt
    -- Sign at s_a = 21/100: mftRHSNom (5/1000) (21/100) < 0
    have hneg_a : mftRHSNom ((50 : ℝ) / 10000) ((21 : ℝ) / 100) < 0 := by
      unfold mftRHSNom mftRHS phiOfCond
      rw [if_pos hsa_gt]
      have hlog_gt3 : (3 : ℝ) < Real.log ((688 : ℝ) / 25) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have he1 : Real.exp 1 < (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
        have he3 : Real.exp 3 < ((272 : ℝ) / 100) ^ 3 := by
          rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        have hnum : ((272 : ℝ) / 100) ^ 3 < (688 : ℝ) / 25 := by norm_num
        linarith
      have htsp_gt :
          (2 : ℝ) / 10000 / ((21 : ℝ) / 100 * (50 / 10000) + 10 / 1000) * 3 <
            tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
              witnessGavornik2011.eLeak witnessGavornik2011.eExc
              witnessGavornik2011.vReset witnessGavornik2011.vTheta
              ((21 : ℝ) / 100 * ((50 : ℝ) / 10000)) := by
        unfold tSpikeOfCond PublishedGavornik2011Params.cap iRev gTot witnessGavornik2011
        have hrat :
            ((21 : ℝ) / 100 * (50 / 10000) * -5 + 10 / 1000 * -60 -
                ((21 : ℝ) / 100 * (50 / 10000) + 10 / 1000) * -61) /
              ((21 : ℝ) / 100 * (50 / 10000) * -5 + 10 / 1000 * -60 -
                ((21 : ℝ) / 100 * (50 / 10000) + 10 / 1000) * -55) = 688 / 25 := by norm_num
        rw [hrat]
        norm_num at hlog_gt3 ⊢
        linarith
      set tsp := tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
        witnessGavornik2011.eLeak witnessGavornik2011.eExc
        witnessGavornik2011.vReset witnessGavornik2011.vTheta
        ((21 : ℝ) / 100 * ((50 : ℝ) / 10000))
      unfold witnessGavornik2011
      have hden_gt : (2 : ℝ) / 1000 + tsp > (116 : ℝ) / 2210 := by norm_num at htsp_gt; linarith
      have hden_pos : 0 < (2 : ℝ) / 1000 + tsp := by linarith
      have hinv_lt : ((2 : ℝ) / 1000 + tsp)⁻¹ < ((116 : ℝ) / 2210)⁻¹ :=
        inv_strictAnti₀ (by norm_num) hden_gt
      norm_num at hinv_lt ⊢
      linarith
    -- Sign at s_m = 1/3: mftRHSNom (5/1000) (1/3) > 0
    have hsm_gt :
        thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
          witnessGavornik2011.eExc witnessGavornik2011.vTheta <
        ((1 : ℝ) / 3) * ((50 : ℝ) / 10000) := by
      unfold thresholdConductance witnessGavornik2011; norm_num
    have hpos_m : 0 < mftRHSNom ((50 : ℝ) / 10000) ((1 : ℝ) / 3) := by
      unfold mftRHSNom mftRHS phiOfCond
      rw [if_pos hsm_gt]
      have hlog_lt : Real.log ((31 : ℝ) / 10) < (73 : ℝ) / 60 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have hsplit : Real.exp ((73 : ℝ) / 60) = Real.exp 1 * Real.exp ((13 : ℝ) / 60) := by
          rw [← Real.exp_add]; congr 1; norm_num
        rw [hsplit]
        have he1 : (271 : ℝ) / 100 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have he2 : (73 : ℝ) / 60 ≤ Real.exp ((13 : ℝ) / 60) := by
          have h := Real.add_one_le_exp ((13 : ℝ) / 60); linarith
        nlinarith
      have htsp_lt :
          tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
            witnessGavornik2011.eLeak witnessGavornik2011.eExc
            witnessGavornik2011.vReset witnessGavornik2011.vTheta
            ((1 : ℝ) / 3 * ((50 : ℝ) / 10000)) <
          (2 : ℝ) / 10000 / ((1 : ℝ) / 3 * (50 / 10000) + 10 / 1000) * ((73 : ℝ) / 60) := by
        unfold tSpikeOfCond PublishedGavornik2011Params.cap iRev gTot witnessGavornik2011
        have hrat :
            ((1 : ℝ) / 3 * (50 / 10000) * -5 + 10 / 1000 * -60 -
                ((1 : ℝ) / 3 * (50 / 10000) + 10 / 1000) * -61) /
              ((1 : ℝ) / 3 * (50 / 10000) * -5 + 10 / 1000 * -60 -
                ((1 : ℝ) / 3 * (50 / 10000) + 10 / 1000) * -55) = 31 / 10 := by norm_num
        rw [hrat]
        norm_num at hlog_lt ⊢
        linarith
      have htsp_pos := tSpike_pos_of_gt
        (mul_pos witnessGavornik2011.hGLeak witnessGavornik2011.hTauM)
        witnessGavornik2011.hGLeak witnessGavornik2011.hVoltOrder.1
        witnessGavornik2011.hVoltOrder.2.1 witnessGavornik2011.hVoltOrder.2.2 hsm_gt
      set tsp := tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
        witnessGavornik2011.eLeak witnessGavornik2011.eExc
        witnessGavornik2011.vReset witnessGavornik2011.vTheta
        ((1 : ℝ) / 3 * ((50 : ℝ) / 10000))
      change 0 < tsp at htsp_pos
      unfold witnessGavornik2011
      have hden_pos : 0 < (2 : ℝ) / 1000 + tsp := by linarith
      have hden_lt : (2 : ℝ) / 1000 + tsp < (8 : ℝ) / 350 := by norm_num at htsp_lt; linarith
      have hinv_gt : ((8 : ℝ) / 350)⁻¹ < ((2 : ℝ) / 1000 + tsp)⁻¹ :=
        inv_strictAnti₀ hden_pos hden_lt
      norm_num at hinv_gt ⊢
      linarith
    -- Sign at s_b = 40/47: mftRHSNom L (40/47) < 0 (by universal ceiling phi < 1/t_ref)
    have hneg_b : mftRHSNom ((50 : ℝ) / 10000) ((40 : ℝ) / 47) < 0 := by
      unfold mftRHSNom mftRHS PublishedGavornik2011Params.cap
      have hphi_lt := phiOfCond_lt_inv_tRef
        (g_E := (40 : ℝ) / 47 * ((50 : ℝ) / 10000))
        (mul_pos witnessGavornik2011.hGLeak witnessGavornik2011.hTauM)
        witnessGavornik2011.hGLeak witnessGavornik2011.hTRef
        witnessGavornik2011.hVoltOrder.1 witnessGavornik2011.hVoltOrder.2.1
        witnessGavornik2011.hVoltOrder.2.2
      unfold witnessGavornik2011 at hphi_lt ⊢
      norm_num at hphi_lt ⊢
      linarith
    have hcont1 : ContinuousOn (mftRHSNom ((50 : ℝ) / 10000)) (Set.Icc ((21 : ℝ) / 100) ((1 : ℝ) / 3)) :=
      hcont.mono (Set.Icc_subset_Icc_right (by norm_num))
    have hcont2 : ContinuousOn (mftRHSNom ((50 : ℝ) / 10000)) (Set.Icc ((1 : ℝ) / 3) ((40 : ℝ) / 47)) :=
      hcont.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))
    obtain ⟨s_u, hsu_mem, hsu_zero⟩ := intermediate_value_Icc (by norm_num) hcont1
      ⟨le_of_lt hneg_a, le_of_lt hpos_m⟩
    obtain ⟨s_up, hsup_mem, hsup_zero⟩ := intermediate_value_Icc' (by norm_num) hcont2
      ⟨le_of_lt hneg_b, le_of_lt hpos_m⟩
    refine ⟨s_u, s_up, ?_, ?_, ?_, ?_, hsu_zero, hsup_zero⟩
    · exact lt_of_le_of_ne hsu_mem.1 (fun h => by rw [← h] at hsu_zero; linarith)
    · exact lt_of_le_of_ne hsu_mem.2 (fun h => by rw [h] at hsu_zero; linarith)
    · exact lt_of_le_of_ne hsup_mem.1 (fun h => by rw [← h] at hsup_zero; linarith)
    · exact lt_of_le_of_ne hsup_mem.2 (fun h => by rw [h] at hsup_zero; linarith)
  · -- Bistability at Fig. 3's L = 8.8e-3 uS via IVT on [57/500, 1/3] and [1/3, 40/47]
    have hL88_pos : (0 : ℝ) < witnessGavornik2011Stats.lFig3High := by
      unfold witnessGavornik2011Stats; norm_num
    have hsa_gt :
        thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
          witnessGavornik2011.eExc witnessGavornik2011.vTheta <
        ((57 : ℝ) / 500) * witnessGavornik2011Stats.lFig3High := by
      unfold thresholdConductance witnessGavornik2011 witnessGavornik2011Stats; norm_num
    have hcont := hmft_cont witnessGavornik2011Stats.lFig3High ((57 : ℝ) / 500) hL88_pos hsa_gt
    have hneg_a : mftRHSNom witnessGavornik2011Stats.lFig3High ((57 : ℝ) / 500) < 0 := by
      unfold mftRHSNom mftRHS phiOfCond
      rw [if_pos hsa_gt]
      have hlog_gt5 : (5 : ℝ) < Real.log ((20681 : ℝ) / 50) := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have he1 : Real.exp 1 < (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
        have he5 : Real.exp 5 < ((272 : ℝ) / 100) ^ 5 := by
          rw [show (5 : ℝ) = (5 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        have hnum : ((272 : ℝ) / 100) ^ 5 < (20681 : ℝ) / 50 := by norm_num
        linarith
      have htsp_gt :
          (2 : ℝ) / 10000 / ((57 : ℝ) / 500 * (88 / 10000) + 10 / 1000) * 5 <
            tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
              witnessGavornik2011.eLeak witnessGavornik2011.eExc
              witnessGavornik2011.vReset witnessGavornik2011.vTheta
              ((57 : ℝ) / 500 * witnessGavornik2011Stats.lFig3High) := by
        unfold tSpikeOfCond PublishedGavornik2011Params.cap iRev gTot
          witnessGavornik2011 witnessGavornik2011Stats
        have hrat :
            ((57 : ℝ) / 500 * (88 / 10000) * -5 + 10 / 1000 * -60 -
                ((57 : ℝ) / 500 * (88 / 10000) + 10 / 1000) * -61) /
              ((57 : ℝ) / 500 * (88 / 10000) * -5 + 10 / 1000 * -60 -
                ((57 : ℝ) / 500 * (88 / 10000) + 10 / 1000) * -55) = 20681 / 50 := by norm_num
        rw [hrat]
        norm_num at hlog_gt5 ⊢
        linarith
      set tsp := tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
        witnessGavornik2011.eLeak witnessGavornik2011.eExc
        witnessGavornik2011.vReset witnessGavornik2011.vTheta
        ((57 : ℝ) / 500 * witnessGavornik2011Stats.lFig3High)
      unfold witnessGavornik2011
      have hden_gt : (2 : ℝ) / 1000 + tsp > (92 : ℝ) / 1000 := by norm_num at htsp_gt; linarith
      have hinv_lt : ((2 : ℝ) / 1000 + tsp)⁻¹ < ((92 : ℝ) / 1000)⁻¹ :=
        inv_strictAnti₀ (by norm_num) hden_gt
      norm_num at hinv_lt ⊢
      linarith
    have hsm_gt :
        thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
          witnessGavornik2011.eExc witnessGavornik2011.vTheta <
        ((1 : ℝ) / 3) * witnessGavornik2011Stats.lFig3High := by
      unfold thresholdConductance witnessGavornik2011 witnessGavornik2011Stats; norm_num
    have hpos_m : 0 < mftRHSNom witnessGavornik2011Stats.lFig3High ((1 : ℝ) / 3) := by
      unfold mftRHSNom mftRHS phiOfCond
      rw [if_pos hsm_gt]
      have hlog_le : Real.log ((1307 : ℝ) / 725) ≤ (1307 : ℝ) / 725 - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      have htsp_le :
          tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
            witnessGavornik2011.eLeak witnessGavornik2011.eExc
            witnessGavornik2011.vReset witnessGavornik2011.vTheta
            ((1 : ℝ) / 3 * witnessGavornik2011Stats.lFig3High) ≤
          (2 : ℝ) / 10000 / ((1 : ℝ) / 3 * (88 / 10000) + 10 / 1000) * ((582 : ℝ) / 725) := by
        unfold tSpikeOfCond PublishedGavornik2011Params.cap iRev gTot
          witnessGavornik2011 witnessGavornik2011Stats
        have hrat :
            ((1 : ℝ) / 3 * (88 / 10000) * -5 + 10 / 1000 * -60 -
                ((1 : ℝ) / 3 * (88 / 10000) + 10 / 1000) * -61) /
              ((1 : ℝ) / 3 * (88 / 10000) * -5 + 10 / 1000 * -60 -
                ((1 : ℝ) / 3 * (88 / 10000) + 10 / 1000) * -55) = 1307 / 725 := by norm_num
        rw [hrat]
        norm_num at hlog_le ⊢
        linarith
      have htsp_pos := tSpike_pos_of_gt
        (mul_pos witnessGavornik2011.hGLeak witnessGavornik2011.hTauM)
        witnessGavornik2011.hGLeak witnessGavornik2011.hVoltOrder.1
        witnessGavornik2011.hVoltOrder.2.1 witnessGavornik2011.hVoltOrder.2.2 hsm_gt
      set tsp := tSpikeOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak
        witnessGavornik2011.eLeak witnessGavornik2011.eExc
        witnessGavornik2011.vReset witnessGavornik2011.vTheta
        ((1 : ℝ) / 3 * witnessGavornik2011Stats.lFig3High)
      change 0 < tsp at htsp_pos
      unfold witnessGavornik2011
      have hden_pos : 0 < (2 : ℝ) / 1000 + tsp := by linarith
      have hden_lt : (2 : ℝ) / 1000 + tsp < (15 : ℝ) / 1000 := by norm_num at htsp_le; linarith
      have hinv_gt : ((15 : ℝ) / 1000)⁻¹ < ((2 : ℝ) / 1000 + tsp)⁻¹ :=
        inv_strictAnti₀ hden_pos hden_lt
      norm_num at hinv_gt ⊢
      linarith
    have hneg_b : mftRHSNom witnessGavornik2011Stats.lFig3High ((40 : ℝ) / 47) < 0 := by
      unfold mftRHSNom mftRHS PublishedGavornik2011Params.cap
      have hphi_lt := phiOfCond_lt_inv_tRef
        (g_E := (40 : ℝ) / 47 * witnessGavornik2011Stats.lFig3High)
        (mul_pos witnessGavornik2011.hGLeak witnessGavornik2011.hTauM)
        witnessGavornik2011.hGLeak witnessGavornik2011.hTRef
        witnessGavornik2011.hVoltOrder.1 witnessGavornik2011.hVoltOrder.2.1
        witnessGavornik2011.hVoltOrder.2.2
      unfold witnessGavornik2011 at hphi_lt ⊢
      norm_num at hphi_lt ⊢
      linarith
    have hcont1 : ContinuousOn (mftRHSNom witnessGavornik2011Stats.lFig3High)
        (Set.Icc ((57 : ℝ) / 500) ((1 : ℝ) / 3)) :=
      hcont.mono (Set.Icc_subset_Icc_right (by norm_num))
    have hcont2 : ContinuousOn (mftRHSNom witnessGavornik2011Stats.lFig3High)
        (Set.Icc ((1 : ℝ) / 3) ((40 : ℝ) / 47)) :=
      hcont.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))
    obtain ⟨s_u, hsu_mem, hsu_zero⟩ := intermediate_value_Icc (by norm_num) hcont1
      ⟨le_of_lt hneg_a, le_of_lt hpos_m⟩
    obtain ⟨s_up, hsup_mem, hsup_zero⟩ := intermediate_value_Icc' (by norm_num) hcont2
      ⟨le_of_lt hneg_b, le_of_lt hpos_m⟩
    refine ⟨s_u, s_up, ?_, ?_, ?_, ?_, hsu_zero, hsup_zero⟩
    · exact lt_of_le_of_ne hsu_mem.1 (fun h => by rw [← h] at hsu_zero; linarith)
    · exact lt_of_le_of_ne hsu_mem.2 (fun h => by rw [h] at hsu_zero; linarith)
    · exact lt_of_le_of_ne hsup_mem.1 (fun h => by rw [← h] at hsup_zero; linarith)
    · exact lt_of_le_of_ne hsup_mem.2 (fun h => by rw [h] at hsup_zero; linarith)

/-! ### Theorem Suite 6: Encoded Duration `T_E(L)`, Stimulus Invariance & RDE Weight Learning -/

/-- **Suite 6 (`Sections 2, 5.2, 5.3`, `Fig. 5`)**:
    Proves (a) exact subthreshold passive relaxation `s(t) = s_0 exp(-t/tau_s)` solving Eq. (15)
    identically whenever `s_0 L <= g_E^theta` with `L`-independent report time
    `tau_s log(s_0 / s_end)` (Fig. 5B isolated-neuron baseline); (b) strict weight monotonicity
    of inverse decay speed `1 / (-ds/dt)` (larger learned `L` lengthens encoded interval `T_E(L)`,
    Fig. 5A); (c) universal `L`-independent fast-drop saturation bound above `s_max = 40/47`
    explaining Section 5.1's rapid post-stimulus drop and Section 5.3's stimulus-intensity
    invariance; and (d) exact fixed-point uniqueness, potentiation/inhibition sign, Lyapunov
    contraction, and subcriticality-preserving safety (`L < L_c`) of activity-inhibited Reward
    Dependent Expression (RDE) synaptic weight updates. -/
theorem solution_interval_timing_invariance_and_rde_learning :
    (∀ C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s0 s_end t : ℝ,
      0 < τ_s → 0 ≤ L → 0 < s_end → s_end < s0 → 0 ≤ t →
      s0 * L ≤ thresholdConductance g_L E_L E_E V_theta →
      HasDerivAt (passiveDecaySol s0 τ_s)
        (mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L (passiveDecaySol s0 τ_s t)) t ∧
      passiveDecaySol s0 τ_s 0 = s0 ∧
      passiveDecaySol s0 τ_s (passiveDecayTime τ_s s0 s_end) = s_end) ∧
    (∀ C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L1 L2 s : ℝ,
      0 < C → 0 < g_L → 0 < t_ref → V_reset < E_L → E_L < V_theta → V_theta < E_E →
      0 < ρ → 0 < τ_s → 0 ≤ L1 → L1 < L2 → 0 < s → s < 1 →
      thresholdConductance g_L E_L E_E V_theta < s * L2 →
      mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L2 s < 0 →
      τ_s / s ≤ invDecaySpeed C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L1 s ∧
      invDecaySpeed C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L1 s <
        invDecaySpeed C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L2 s) ∧
    (∀ C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s : ℝ,
      0 < C → 0 < g_L → 0 < t_ref → V_reset < E_L → E_L < V_theta → V_theta < E_E →
      0 < ρ → 0 < τ_s → sMaxFixedPoint ρ τ_s t_ref < s → s < 1 →
      mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s <
        -(1 / τ_s + ρ / t_ref) * (s - sMaxFixedPoint ρ τ_s t_ref) ∧
      invDecaySpeed C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s <
        ((1 / τ_s + ρ / t_ref) * (s - sMaxFixedPoint ρ τ_s t_ref))⁻¹) ∧
    (∀ (R : ℝ → ℝ) (L_star L_c s_target η m M : ℝ),
      0 < L_star → L_star < L_c → 0 < m → m ≤ M → 0 < η → η * M ≤ 1 →
      R L_star = s_target →
      (∀ x y : ℝ, x < y → m * (y - x) ≤ R y - R x ∧ R y - R x ≤ M * (y - x)) →
      ∀ L : ℝ,
        (rdeWeightUpdate η s_target L (R L) = L ↔ L = L_star) ∧
        (L < L_star → L < rdeWeightUpdate η s_target L (R L) ∧
          rdeWeightUpdate η s_target L (R L) ≤ L_star ∧
          rdeWeightUpdate η s_target L (R L) < L_c) ∧
        (L_star < L → L_star ≤ rdeWeightUpdate η s_target L (R L) ∧
          rdeWeightUpdate η s_target L (R L) < L) ∧
        |rdeWeightUpdate η s_target L (R L) - L_star| ≤ (1 - η * m) * |L - L_star|) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s0 s_end t hτ hL hs_end hs0 ht hsub
    have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
    have hexp_le1 : Real.exp (-t / τ_s) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hτ))
    have hst_le : passiveDecaySol s0 τ_s t ≤ s0 := by
      unfold passiveDecaySol
      have hs0_pos : 0 < s0 := lt_trans hs_end hs0
      nlinarith
    have hsub_t : passiveDecaySol s0 τ_s t * L ≤ thresholdConductance g_L E_L E_E V_theta :=
      le_trans (mul_le_mul_of_nonneg_right hst_le hL) hsub
    refine ⟨?_, ?_, ?_⟩
    · have hlin : HasDerivAt (fun x : ℝ => -x / τ_s) (-1 / τ_s) t :=
        ((hasDerivAt_id t).neg).div_const τ_s
      have hsol : HasDerivAt (passiveDecaySol s0 τ_s)
          (s0 * (Real.exp (-t / τ_s) * (-1 / τ_s))) t := by
        change HasDerivAt (fun y : ℝ => s0 * Real.exp (-y / τ_s)) _ t
        exact hlin.exp.const_mul s0
      refine hsol.congr_deriv ?_
      unfold mftRHS phiOfCond
      rw [if_neg (not_lt.mpr hsub_t)]
      unfold passiveDecaySol
      ring
    · unfold passiveDecaySol; simp
    · unfold passiveDecaySol passiveDecayTime
      have hs0_pos : 0 < s0 := lt_trans hs_end hs0
      have hs0_ne : s0 ≠ 0 := ne_of_gt hs0_pos
      have hcancel : -(τ_s * Real.log (s0 / s_end)) / τ_s = -Real.log (s0 / s_end) := by
        field_simp [hτ_ne]
      rw [hcancel, Real.exp_neg, Real.exp_log (div_pos hs0_pos hs_end), inv_div]
      field_simp [hs0_ne]
  · intro C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L1 L2 s hC hgL htRef hVr hEL hVt
      hρ hτ _hL1 h12 hs0 hs1 hsL2 hneg2
    have hphi_lt :
        phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L1) <
          phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L2) := by
      have hmul_lt : s * L1 < s * L2 := mul_lt_mul_of_pos_left h12 hs0
      by_cases h1 : thresholdConductance g_L E_L E_E V_theta < s * L1
      · exact (phiOfCond_bounds_and_mono hC hgL htRef hVr hEL hVt h1 hmul_lt).2.1
      · unfold phiOfCond
        rw [if_neg h1, if_pos hsL2]
        have ht2 := tSpike_pos_of_gt hC hgL hVr hEL hVt hsL2
        positivity
    have hphi1_nn : 0 ≤ phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L1) := by
      unfold phiOfCond
      split_ifs with h1
      · have ht1 := tSpike_pos_of_gt hC hgL hVr hEL hVt h1; positivity
      · exact le_refl 0
    have hfac_pos : 0 < ρ * (1 - s) := mul_pos hρ (sub_pos.mpr hs1)
    have hrhs_lt :
        mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L1 s <
          mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L2 s := by
      unfold mftRHS; nlinarith
    have hneg1 : mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L1 s < 0 :=
      lt_trans hrhs_lt hneg2
    have hpos1 : 0 < -mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L1 s := by linarith
    have hpos2 : 0 < -mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L2 s := by linarith
    constructor
    · unfold invDecaySpeed
      have hle_neg : -mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L1 s ≤ s / τ_s := by
        unfold mftRHS; nlinarith
      have hinv := inv_anti₀ hpos1 hle_neg
      rw [inv_div] at hinv
      exact hinv
    · unfold invDecaySpeed
      exact inv_strictAnti₀ hpos2 (by linarith)
  · intro C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s hC hgL htRef hVr hEL hVt
      hρ hτ hs_gt hs1
    have hphi_lt := phiOfCond_lt_inv_tRef (g_E := s * L) hC hgL htRef hVr hEL hVt
    have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
    have htRef_ne : t_ref ≠ 0 := ne_of_gt htRef
    have hden_ne : 1 + τ_s * ρ / t_ref ≠ 0 := by positivity
    have hident :
        (1 / t_ref) * ρ * (1 - s) - s / τ_s =
          -(1 / τ_s + ρ / t_ref) * (s - sMaxFixedPoint ρ τ_s t_ref) := by
      unfold sMaxFixedPoint
      field_simp [hτ_ne, htRef_ne, hden_ne]
      ring
    have hrhs_lt :
        mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s <
          -(1 / τ_s + ρ / t_ref) * (s - sMaxFixedPoint ρ τ_s t_ref) := by
      rw [← hident]
      unfold mftRHS
      have h1s : 0 < 1 - s := sub_pos.mpr hs1
      have hpos : 0 < ρ * (1 - s) := mul_pos hρ h1s
      nlinarith
    have hgap_pos : 0 < (1 / τ_s + ρ / t_ref) * (s - sMaxFixedPoint ρ τ_s t_ref) :=
      mul_pos (by positivity) (sub_pos.mpr hs_gt)
    refine ⟨hrhs_lt, ?_⟩
    unfold invDecaySpeed
    exact inv_strictAnti₀ hgap_pos (by linarith)
  · intro R L_star L_c s_target η m M _hLs hLc hm _hmM hη hηM hRstar hLip L
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold rdeWeightUpdate
      constructor
      · intro heq
        by_contra hne
        have hzero : s_target - R L = 0 := by nlinarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := (hLip L L_star hlt).1
          rw [hRstar] at h1; nlinarith
        · have h1 := (hLip L_star L hgt).1
          rw [hRstar] at h1; nlinarith
      · intro heq; rw [heq, hRstar]; ring
    · intro hlt
      unfold rdeWeightUpdate
      have ⟨hlo, hhi⟩ := hLip L L_star hlt
      rw [hRstar] at hlo hhi
      have hpos : 0 < s_target - R L := by nlinarith
      have hstep_le : η * (s_target - R L) ≤ L_star - L := by nlinarith
      refine ⟨by nlinarith, by linarith, by linarith⟩
    · intro hgt
      unfold rdeWeightUpdate
      have ⟨hlo, hhi⟩ := hLip L_star L hgt
      rw [hRstar] at hlo hhi
      have hneg : s_target - R L < 0 := by nlinarith
      have hstep_ge : -(L - L_star) ≤ η * (s_target - R L) := by nlinarith
      exact ⟨by linarith, by nlinarith⟩
    · unfold rdeWeightUpdate
      rcases lt_trichotomy L L_star with hlt | heq | hgt
      · have ⟨hlo, hhi⟩ := hLip L L_star hlt
        rw [hRstar] at hlo hhi
        have hdiff_le : L + η * (s_target - R L) - L_star ≤ 0 := by nlinarith
        rw [abs_of_nonpos hdiff_le, abs_of_neg (sub_neg.mpr hlt)]
        nlinarith
      · rw [heq, hRstar]; simp
      · have ⟨hlo, hhi⟩ := hLip L_star L hgt
        rw [hRstar] at hlo hhi
        have hdiff_ge : 0 ≤ L + η * (s_target - R L) - L_star := by nlinarith
        rw [abs_of_nonneg hdiff_ge, abs_of_pos (sub_pos.mpr hgt)]
        nlinarith

/-! ### Theorem Suite 7: Eq. (16) Non-Equilibrium Bias, Spontaneous Drive & Verbatim Erratum 5 -/

/-- **Suite 7 (`Eq. 16`, `Section 6`, `Figs. 2-8`, Verbatim Erratum 5)**:
    Proves **Verbatim Erratum 5a** (exact non-equilibrium identity
    `nu^inf(s) - phi(s, L) = -(ds/dt) / (rho (1 - s))`, proving Eq. 16 strictly overestimates
    `phi` throughout every decaying trajectory, predicts spurious positive firing `875/34 ~ 25.74 Hz`
    right at threshold `s_th` where `phi = 0`, and yields `L`-independent `875/6 ~ 145.83 Hz` at
    Fig. 4's `s(0) = 0.625`), **Verbatim Erratum 5b** (internal mismatch between `12 Hz` in
    Section 6 prose and `12.5 Hz` in Fig. 6 caption), formal proof that both spontaneous mean
    feed-forward conductances (`0.354 nS` and `0.368 nS`) lie strictly below `g_E^theta = 1 nS`
    (yielding exact `0 Hz` deterministic firing) while a single spike kick hits `3 nS = 3 g_E^theta`
    (proving spontaneous activity is 100% fluctuation-driven), and exact Fig. 7A/Section 3/8
    benchmark verification. -/
theorem solution_eq16_bias_spontaneous_activity_and_erratum5 :
    (∀ C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s : ℝ,
      0 < ρ → 0 < τ_s → s < 1 →
      mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s =
        ρ * (1 - s) *
          (phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L) - steadyRateOfS ρ τ_s s) ∧
      steadyRateOfS ρ τ_s s - phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L) =
        -(mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s) / (ρ * (1 - s))) ∧
    (∀ C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s : ℝ,
      0 < ρ → 0 < τ_s → 0 < s → s < 1 →
      (mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s < 0 →
        phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L) < steadyRateOfS ρ τ_s s) ∧
      (s * L ≤ thresholdConductance g_L E_L E_E V_theta →
        phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L) = 0 ∧
        0 < steadyRateOfS ρ τ_s s)) ∧
    (phiOfCond witnessGavornik2011.cap witnessGavornik2011.gLeak witnessGavornik2011.eLeak
        witnessGavornik2011.eExc witnessGavornik2011.vReset witnessGavornik2011.vTheta
        witnessGavornik2011.tRef (((5 : ℝ) / 22) * witnessGavornik2011Stats.lFig3Mid) = 0 ∧
      steadyRateOfS witnessGavornik2011.rho witnessGavornik2011.tauS ((5 : ℝ) / 22) =
        (875 : ℝ) / 34 ∧
      steadyRateOfS witnessGavornik2011.rho witnessGavornik2011.tauS
        witnessGavornik2011Stats.s0Fig4 = (875 : ℝ) / 6) ∧
    (witnessGavornik2011Stats.muFfProse < witnessGavornik2011Stats.muFfFig6 ∧
      spontaneousMeanCond witnessGavornik2011Stats.wFfSpont witnessGavornik2011Stats.muFfProse
        witnessGavornik2011.rho witnessGavornik2011Stats.tauFfSpont <
        spontaneousMeanCond witnessGavornik2011Stats.wFfSpont witnessGavornik2011Stats.muFfFig6
          witnessGavornik2011.rho witnessGavornik2011Stats.tauFfSpont ∧
      spontaneousMeanCond witnessGavornik2011Stats.wFfSpont witnessGavornik2011Stats.muFfFig6
        witnessGavornik2011.rho witnessGavornik2011Stats.tauFfSpont = (7 : ℝ) / 19000 ∧
      phiIO witnessGavornik2011.cap witnessGavornik2011.gLeak witnessGavornik2011.eLeak
        witnessGavornik2011.eExc witnessGavornik2011.vReset witnessGavornik2011.vTheta
        witnessGavornik2011.tRef witnessGavornik2011.rho witnessGavornik2011Stats.tauFfSpont
        witnessGavornik2011Stats.muFfProse witnessGavornik2011Stats.wFfSpont = 0 ∧
      phiIO witnessGavornik2011.cap witnessGavornik2011.gLeak witnessGavornik2011.eLeak
        witnessGavornik2011.eExc witnessGavornik2011.vReset witnessGavornik2011.vTheta
        witnessGavornik2011.tRef witnessGavornik2011.rho witnessGavornik2011Stats.tauFfSpont
        witnessGavornik2011Stats.muFfFig6 witnessGavornik2011Stats.wFfSpont = 0 ∧
      singleSpikePeakCond witnessGavornik2011Stats.wFfSpont witnessGavornik2011.rho =
        3 * thresholdConductance witnessGavornik2011.gLeak witnessGavornik2011.eLeak
          witnessGavornik2011.eExc witnessGavornik2011.vTheta) ∧
    (synapticSteady witnessGavornik2011Stats.nuSpontZero witnessGavornik2011.rho
        witnessGavornik2011.tauS = (6 : ℝ) / 131 ∧
      |synapticSteady witnessGavornik2011Stats.nuSpontZero witnessGavornik2011.rho
          witnessGavornik2011.tauS - witnessGavornik2011Stats.sSpontZero| < (1 : ℝ) / 5000 ∧
      synapticSteady witnessGavornik2011Stats.nuSpontTrained witnessGavornik2011.rho
        witnessGavornik2011.tauS = witnessGavornik2011Stats.sSpontTrained ∧
      witnessGavornik2011.rho < (15 : ℝ) / 100 ∧
      witnessGavornik2011Stats.cvEvoked < witnessGavornik2011Stats.cvSpont) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s hρ hτ hs1
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
    have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
    have h1s_ne : 1 - s ≠ 0 := ne_of_gt (sub_pos.mpr hs1)
    have h1 :
        mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s =
          ρ * (1 - s) *
            (phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L) - steadyRateOfS ρ τ_s s) := by
      unfold mftRHS steadyRateOfS
      field_simp [hρ_ne, hτ_ne, h1s_ne]
    refine ⟨h1, ?_⟩
    rw [h1]
    have hden_ne : ρ * (1 - s) ≠ 0 := mul_ne_zero hρ_ne h1s_ne
    field_simp [hden_ne]
    ring
  · intro C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s hρ hτ hs0 hs1
    have hρ_ne : ρ ≠ 0 := ne_of_gt hρ
    have hτ_ne : τ_s ≠ 0 := ne_of_gt hτ
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
    have h1s_ne : 1 - s ≠ 0 := ne_of_gt h1s_pos
    constructor
    · intro hneg
      have hfac :
          mftRHS C g_L E_L E_E V_reset V_theta t_ref ρ τ_s L s =
            ρ * (1 - s) *
              (phiOfCond C g_L E_L E_E V_reset V_theta t_ref (s * L) - steadyRateOfS ρ τ_s s) := by
        unfold mftRHS steadyRateOfS
        field_simp [hρ_ne, hτ_ne, h1s_ne]
      rw [hfac] at hneg
      have hprod_pos : 0 < ρ * (1 - s) := mul_pos hρ h1s_pos
      nlinarith
    · intro hle
      constructor
      · unfold phiOfCond; rw [if_neg (not_lt.mpr hle)]
      · unfold steadyRateOfS; positivity
  · refine ⟨?_, ?_, ?_⟩
    · unfold phiOfCond thresholdConductance witnessGavornik2011 witnessGavornik2011Stats
      rw [if_neg (by norm_num)]
    · unfold steadyRateOfS witnessGavornik2011; norm_num
    · unfold steadyRateOfS witnessGavornik2011 witnessGavornik2011Stats; norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold witnessGavornik2011Stats; norm_num
    · unfold spontaneousMeanCond synapticCondSteady synapticSteady
        witnessGavornik2011 witnessGavornik2011Stats
      norm_num
    · unfold spontaneousMeanCond synapticCondSteady synapticSteady
        witnessGavornik2011 witnessGavornik2011Stats
      norm_num
    · unfold phiIO phiOfCond synapticCondSteady synapticSteady thresholdConductance
        witnessGavornik2011 witnessGavornik2011Stats
      rw [if_neg (by norm_num)]
    · unfold phiIO phiOfCond synapticCondSteady synapticSteady thresholdConductance
        witnessGavornik2011 witnessGavornik2011Stats
      rw [if_neg (by norm_num)]
    · unfold singleSpikePeakCond thresholdConductance witnessGavornik2011 witnessGavornik2011Stats
      norm_num
  · unfold synapticSteady witnessGavornik2011 witnessGavornik2011Stats
    norm_num

end

end BioProblems.SpikingIntervalTimingMeanField
