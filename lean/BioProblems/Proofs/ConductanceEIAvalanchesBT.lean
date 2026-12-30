import BioProblems.Statements.ConductanceEIAvalanchesBT

/-!
# Proofs for Scale-Free Avalanches in Conductance-Based Excitatory-Inhibitory Spiking Networks

Complete machine-checked Lean 4 proofs for Masud Ehsani and Jürgen Jost (2023),
*Journal of Computational Neuroscience* 51:149-172 (DOI:10.1007/s10827-022-00838-4,
PMID:36280652, PMC9840601), including formal refutations and corrections of 5 verified
published errata across `Eqs. 8, 30, 32, 42 (inline lambda_1, lambda_2) & 53`, and `46, 47, 50`.
-/

namespace BioProblems.ConductanceEIAvalanchesBT

private lemma tendsto_atBot_of_linear_pos {c d : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun x : ℝ => c * x + d) Filter.atBot Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  rw [Filter.eventually_atBot]
  refine ⟨(M - d) / c, fun x hx => ?_⟩
  have h1 : c * x ≤ M - d := (le_div_iff₀' hc).mp hx
  linarith

private lemma tendsto_atBot_of_mul_neg {c : ℝ} (hc : c < 0) :
    Filter.Tendsto (fun t : ℝ => c * t) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atBot]
  intro M
  rw [Filter.eventually_atTop]
  refine ⟨M / c, fun t ht => ?_⟩
  have h1 : c * t ≤ c * (M / c) := mul_le_mul_of_nonpos_left ht (le_of_lt hc)
  have h2 : c * (M / c) = M := mul_div_cancel₀ M (ne_of_lt hc)
  linarith

theorem solution_conductance_lif_mean_field_and_linear_poisson :
    StatementConductanceLIFMeanFieldAndLinearPoisson := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro gL gE0 gI0 wE wI rE rI tau VL VRe VRi Vth
      hgL hgE0 hgI0 hwE hwI htau hrE hrI hVRiVL hVLVth hVthVRe
    have hgE_nn : 0 ≤ gE0 * wE * rE * tau := by positivity
    have hgI_nn : 0 ≤ gI0 * wI * rI * tau := by positivity
    have hgTot_pos : 0 < totalConductance gL gE0 gI0 wE wI rE rI tau := by
      unfold totalConductance
      linarith
    have hVReVRi : VRi < VRe := lt_trans (lt_trans hVRiVL hVLVth) hVthVRe
    have hVRiVth : VRi < Vth := lt_trans hVRiVL hVLVth
    refine ⟨hgTot_pos, ?_, ?_, ?_, ?_⟩
    · unfold stationaryPotential
      rw [lt_div_iff₀ hgTot_pos]
      unfold totalConductance
      have h1 : 0 < gL * (VL - VRi) := mul_pos hgL (by linarith)
      have h2 : 0 ≤ gE0 * wE * rE * tau * (VRe - VRi) := mul_nonneg hgE_nn (by linarith)
      linarith
    · unfold stationaryPotential
      rw [div_lt_iff₀ hgTot_pos]
      unfold totalConductance
      have h1 : 0 < gL * (VRe - VL) := mul_pos hgL (by linarith)
      have h2 : 0 ≤ gI0 * wI * rI * tau * (VRe - VRi) := mul_nonneg hgI_nn (by linarith)
      linarith
    · unfold stationaryPotential periodicInhCutoff
      rw [lt_div_iff₀ hgTot_pos]
      unfold totalConductance
      have hden_neg : gI0 * wI * tau * (VRi - Vth) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) (by linarith)
      rw [lt_div_iff_of_neg hden_neg]
      constructor <;> intro h <;> linarith
    · intro _
      unfold periodicInhCutoff
      ring
  · intro g0 w r tau t htau
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    have hint : ∀ a : ℝ,
        (∫ s in a..t, g0 * w * r * Real.exp (-(t - s) / tau)) =
          g0 * w * r * tau - g0 * w * r * tau * Real.exp (-(t - a) / tau) := by
      intro a
      let F : ℝ → ℝ := fun s => g0 * w * r * tau * Real.exp (-(t - s) / tau)
      have hderiv : ∀ s ∈ Set.uIcc a t,
          HasDerivAt F (g0 * w * r * Real.exp (-(t - s) / tau)) s := by
        intro s _
        have hlin : HasDerivAt (fun x : ℝ => -(t - x) / tau) (1 / tau) s := by
          have h1 : HasDerivAt (fun x : ℝ => -(t - x)) (-(0 - 1)) s :=
            ((hasDerivAt_const s t).sub (hasDerivAt_id s)).neg
          have h2 : HasDerivAt (fun x : ℝ => -(t - x) / tau) (-(0 - 1) / tau) s :=
            h1.div_const tau
          rwa [show -(0 - 1 : ℝ) / tau = 1 / tau by ring] at h2
        have hexp : HasDerivAt (fun x : ℝ => Real.exp (-(t - x) / tau))
            (Real.exp (-(t - s) / tau) * (1 / tau)) s := hlin.exp
        have hF : HasDerivAt F (g0 * w * r * tau * (Real.exp (-(t - s) / tau) * (1 / tau))) s :=
          hexp.const_mul (g0 * w * r * tau)
        rwa [show g0 * w * r * tau * (Real.exp (-(t - s) / tau) * (1 / tau)) =
            g0 * w * r * Real.exp (-(t - s) / tau) by field_simp [htau_ne]] at hF
      have hcont : Continuous (fun s : ℝ => g0 * w * r * Real.exp (-(t - s) / tau)) := by
        fun_prop
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable a t)
      rw [heq]
      dsimp only [F]
      simp [sub_self]
    simp_rw [hint]
    have harg : Filter.Tendsto (fun a : ℝ => -(t - a) / tau) Filter.atBot Filter.atBot := by
      have hrew : (fun a : ℝ => -(t - a) / tau) = (fun a : ℝ => tau⁻¹ * a + (-(t / tau))) := by
        ext a
        field_simp [htau_ne]
        ring
      rw [hrew]
      exact tendsto_atBot_of_linear_pos (inv_pos.mpr htau)
    have hexp0 : Filter.Tendsto (fun a : ℝ => Real.exp (-(t - a) / tau))
        Filter.atBot (nhds 0) :=
      Real.tendsto_exp_atBot.comp harg
    have hsub := tendsto_const_nhds (x := g0 * w * r * tau) |>.sub
      (hexp0.const_mul (g0 * w * r * tau))
    simpa [mul_zero, sub_zero] using hsub
  · intro C gTot Vrest Vth Vst hC hgTot hVrestVth hVthVst
    have hC_ne : C ≠ 0 := ne_of_gt hC
    have hgTot_ne : gTot ≠ 0 := ne_of_gt hgTot
    have hnum_pos : 0 < Vst - Vrest := by linarith
    have hden_pos : 0 < Vst - Vth := by linarith
    have hrat_eq : (Vrest - Vst) / (Vth - Vst) = (Vst - Vrest) / (Vst - Vth) := by
      have h1 : Vth - Vst ≠ 0 := by linarith
      have h2 : Vst - Vth ≠ 0 := ne_of_gt hden_pos
      field_simp [h1, h2]
      ring
    have hrat_gt1 : 1 < (Vrest - Vst) / (Vth - Vst) := by
      rw [hrat_eq, one_lt_div hden_pos]
      linarith
    have hrat_pos : 0 < (Vrest - Vst) / (Vth - Vst) := lt_trans zero_lt_one hrat_gt1
    have hlog_pos : 0 < Real.log ((Vrest - Vst) / (Vth - Vst)) := Real.log_pos hrat_gt1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      unfold lifMembraneTraj
      have h1 : HasDerivAt (fun s : ℝ => -(gTot / C) * s) (-(gTot / C) * 1) t :=
        (hasDerivAt_id t).const_mul (-(gTot / C))
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(gTot / C) * s))
          (Real.exp (-(gTot / C) * t) * (-(gTot / C) * 1)) t := h1.exp
      have h3 : HasDerivAt (fun s : ℝ => Vst + (Vrest - Vst) * Real.exp (-(gTot / C) * s))
          ((Vrest - Vst) * (Real.exp (-(gTot / C) * t) * (-(gTot / C) * 1))) t :=
        (h2.const_mul (Vrest - Vst)).const_add Vst
      rwa [show (Vrest - Vst) * (Real.exp (-(gTot / C) * t) * (-(gTot / C) * 1)) =
          (gTot / C) * (Vst - (Vst + (Vrest - Vst) * Real.exp (-(gTot / C) * t))) by ring] at h3
    · unfold lifMembraneTraj
      simp
    · unfold lifExactISI
      positivity
    · unfold lifMembraneTraj lifExactISI
      have hexp_arg : -(gTot / C) * (C / gTot * Real.log ((Vrest - Vst) / (Vth - Vst))) =
          -Real.log ((Vrest - Vst) / (Vth - Vst)) := by
        field_simp [hC_ne, hgTot_ne]
      rw [hexp_arg, Real.exp_neg, Real.exp_log hrat_pos, inv_div]
      have hvr_ne : Vrest - Vst ≠ 0 := by linarith
      field_simp [hvr_ne]
      ring
    · unfold lifRateExact lifExactISI
      rw [mul_inv, inv_div]
    · unfold lifRatePrintedEq8 lifRateExact
      field_simp [hC_ne]
    · intro hCne1 heq
      have hmul : C * lifRateExact C gTot Vrest Vth Vst = lifRateExact C gTot Vrest Vth Vst := by
        have h1 : lifRatePrintedEq8 gTot Vrest Vth Vst = C * lifRateExact C gTot Vrest Vth Vst := by
          unfold lifRatePrintedEq8 lifRateExact
          field_simp [hC_ne]
        linarith
      have hr_pos : 0 < lifRateExact C gTot Vrest Vth Vst := by
        unfold lifRateExact
        positivity
      have h0 : (C - 1) * lifRateExact C gTot Vrest Vth Vst = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hc0 | hr0
      · exact hCne1 (by linarith)
      · exact (ne_of_gt hr_pos) hr0
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
    have harg : ((-65 : ℝ) - (-35)) / ((-50 : ℝ) - (-35)) = 2 := by norm_num
    have hex : lifRateExact 200 10 (-65) (-50) (-35) = (20 * Real.log 2)⁻¹ := by
      unfold lifRateExact
      rw [harg]
      field_simp [hlog2_ne]
      norm_num
    have hpr : lifRatePrintedEq8 10 (-65) (-50) (-35) =
        200 * lifRateExact 200 10 (-65) (-50) (-35) := by
      unfold lifRatePrintedEq8 lifRateExact
      ring
    refine ⟨hex, hpr, ?_⟩
    rw [hpr, hex]
    intro heq
    have hpos : 0 < (20 * Real.log 2)⁻¹ := by positivity
    linarith
  · intro rO0 rE0 rI0 k alphaOI betaOE C0 rE rI
    refine ⟨?_, ?_, ?_⟩
    · intro hline
      unfold linearPoissonPlane
      rw [hline]
      ring
    · unfold linearPoissonPlane
      ring
    · intro hC0 hbeta
      refine ⟨?_, ?_⟩
      · unfold linearPoissonPlane
        constructor
        · intro heq
          have h1 : (1 - betaOE) * rE =
              -betaOE * (k * rI + C0) + alphaOI * (rI - rI0) + rO0 := by
            linear_combination -heq - betaOE * hC0
          have h2 : (1 / betaOE - 1) * rE = ((1 - betaOE) * rE) / betaOE := by
            field_simp [hbeta]
          rw [h2, h1]
          field_simp [hbeta]
          ring
        · intro heq
          have h1 : (1 - betaOE) * rE =
              -betaOE * (k * rI + C0) + alphaOI * (rI - rI0) + rO0 := by
            have hm := congrArg (fun x => betaOE * x) heq
            have hl : betaOE * ((1 / betaOE - 1) * rE) = (1 - betaOE) * rE := by
              field_simp [hbeta]
            have hr : betaOE * (-k * rI - C0 + alphaOI / betaOE * (rI - rI0) + 1 / betaOE * rO0) =
                -betaOE * (k * rI + C0) + alphaOI * (rI - rI0) + rO0 := by
              field_simp [hbeta]
              ring
            linarith
          linear_combination -h1 - betaOE * hC0
      · intro heq
        unfold linearPoissonPlane at heq
        have h1 : betaOE * (rE - (k * rI + C0)) = rE - rO0 - alphaOI * (rI - rI0) := by
          linear_combination heq + betaOE * hC0
        field_simp [hbeta]
        linarith

theorem solution_linearized_nullclines_and_logistic_bt_audit :
    StatementLinearizedNullclinesAndLogisticBTAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tau g0 gL VRe VL VP cEE cEI cIE cII rExt lamIE htau hdet
    dsimp only
    unfold nullclineEInter nullclineIInter
    set D := tau * (cIE * cEI - cEE * cII)
    have hD : D ≠ 0 := mul_ne_zero htau hdet
    constructor
    · apply (mul_left_inj' hD).mp
      have hrew :
          (tau * cEE * ((tau * g0 * (VRe - VP) * (cII * rExt - cEI * lamIE) +
              gL * (VL - VP) * (cII - cEI)) / D) +
            tau * cEI * ((tau * g0 * (VRe - VP) * (cEE * lamIE - cIE * rExt) -
              gL * (VL - VP) * (cIE - cEE)) / D) +
            tau * g0 * (VRe - VP) * rExt + gL * (VL - VP)) * D =
          tau * cEE * (((tau * g0 * (VRe - VP) * (cII * rExt - cEI * lamIE) +
              gL * (VL - VP) * (cII - cEI)) / D) * D) +
            tau * cEI * (((tau * g0 * (VRe - VP) * (cEE * lamIE - cIE * rExt) -
              gL * (VL - VP) * (cIE - cEE)) / D) * D) +
            (tau * g0 * (VRe - VP) * rExt + gL * (VL - VP)) * D := by ring
      rw [hrew, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD]
      dsimp only [D]
      ring
    · apply (mul_left_inj' hD).mp
      have hrew :
          (tau * cIE * ((tau * g0 * (VRe - VP) * (cII * rExt - cEI * lamIE) +
              gL * (VL - VP) * (cII - cEI)) / D) +
            tau * cII * ((tau * g0 * (VRe - VP) * (cEE * lamIE - cIE * rExt) -
              gL * (VL - VP) * (cIE - cEE)) / D) +
            tau * g0 * (VRe - VP) * lamIE + gL * (VL - VP)) * D =
          tau * cIE * (((tau * g0 * (VRe - VP) * (cII * rExt - cEI * lamIE) +
              gL * (VL - VP) * (cII - cEI)) / D) * D) +
            tau * cII * (((tau * g0 * (VRe - VP) * (cEE * lamIE - cIE * rExt) -
              gL * (VL - VP) * (cIE - cEE)) / D) * D) +
            (tau * g0 * (VRe - VP) * lamIE + gL * (VL - VP)) * D := by ring
      rw [hrew, div_mul_cancel₀ _ hD, div_mul_cancel₀ _ hD]
      dsimp only [D]
      ring
  · intro cEE cEI cIE cII d rExtE rExtI hcIE hcII hcEE
    refine ⟨?_, ?_⟩
    · constructor
      · intro h
        have h1 : cEI * cIE = cII * cEE := by
          have := (div_eq_div_iff hcEE hcIE).mp h
          linarith
        field_simp [hcII]
        linarith
      · intro h
        rw [div_eq_div_iff hcEE hcIE]
        have h1 : cEE * cII = cIE * cEI := by
          have := congrArg (fun x => x * cII) h
          rwa [div_mul_cancel₀ _ hcII] at this
        linarith
    · constructor
      · intro h
        have h1 : (d - rExtE) * cIE = (d - rExtI) * cEE := (div_eq_div_iff hcEE hcIE).mp h
        field_simp [hcIE]
        linarith
      · intro h
        rw [div_eq_div_iff hcEE hcIE]
        have h1 : rExtE * cIE = cEE * (rExtI - d) + d * cIE := by
          have := congrArg (fun x => x * cIE) h
          field_simp [hcIE] at this
          linarith
        linarith
  · intro rmax k alpha y hrmax halpha
    dsimp only
    have hden_pos : 0 < 1 + alpha * Real.exp (-k * y) := by positivity
    have hden_ne : 1 + alpha * Real.exp (-k * y) ≠ 0 := ne_of_gt hden_pos
    have hrmax_ne : rmax ≠ 0 := ne_of_gt hrmax
    have halpha_ne : alpha ≠ 0 := ne_of_gt halpha
    constructor
    · unfold logisticGainRaw
      have h1 : HasDerivAt (fun s : ℝ => -k * s) (-k * 1) y :=
        (hasDerivAt_id y).const_mul (-k)
      have h2 : HasDerivAt (fun s : ℝ => 1 + alpha * Real.exp (-k * s))
          (alpha * (Real.exp (-k * y) * (-k * 1))) y :=
        (h1.exp.const_mul alpha).const_add 1
      have h3 := (hasDerivAt_const y rmax).div h2 hden_ne
      rwa [show (0 * (1 + alpha * Real.exp (-k * y)) -
          rmax * (alpha * (Real.exp (-k * y) * (-k * 1)))) /
            (1 + alpha * Real.exp (-k * y)) ^ 2 =
          k * (rmax / (1 + alpha * Real.exp (-k * y))) *
            (1 - rmax / (1 + alpha * Real.exp (-k * y)) / rmax) by
          field_simp [hden_ne, hrmax_ne]; ring] at h3
    · unfold logisticGainRaw
      have h1 : HasDerivAt (fun a : ℝ => 1 + a * Real.exp (-k * y))
          (1 * Real.exp (-k * y)) alpha :=
        ((hasDerivAt_id alpha).mul_const (Real.exp (-k * y))).const_add 1
      have h2 := (hasDerivAt_const alpha rmax).div h1 hden_ne
      rwa [show (0 * (1 + alpha * Real.exp (-k * y)) - rmax * (1 * Real.exp (-k * y))) /
            (1 + alpha * Real.exp (-k * y)) ^ 2 =
          -(1 / alpha) * (rmax / (1 + alpha * Real.exp (-k * y))) *
            (1 - rmax / (1 + alpha * Real.exp (-k * y)) / rmax) by
          field_simp [hden_ne, hrmax_ne, halpha_ne]; ring] at h2
  · intro cIE cII k d gL VL Vth rmax z0 alpha rExtI rExtE rI hcIE hk halpha hrz0 hrzmax
    dsimp only
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have halpha_ne : alpha ≠ 0 := ne_of_gt halpha
    have hrem_pos : 0 < rmax - (rI + z0) := by linarith
    have hratio_pos : 0 < (rI + z0) / (rmax - (rI + z0)) := div_pos hrz0 hrem_pos
    constructor
    · unfold logisticGainRaw logisticInhNullclineExact
      have harg :
          cIE * ((1 / cIE) * ((1 / k) * (Real.log ((rI + z0) / (rmax - (rI + z0))) + Real.log alpha) -
            cII * rI - d * rExtI - gL * (VL - Vth))) + cII * rI + d * rExtI + gL * (VL - Vth) =
          (1 / k) * (Real.log ((rI + z0) / (rmax - (rI + z0))) + Real.log alpha) := by
        field_simp [hcIE]
        ring
      rw [harg]
      have hkarg : -k * ((1 / k) * (Real.log ((rI + z0) / (rmax - (rI + z0))) + Real.log alpha)) =
          -(Real.log ((rI + z0) / (rmax - (rI + z0))) + Real.log alpha) := by
        field_simp [hk_ne]
      rw [hkarg, Real.exp_neg, Real.exp_add, Real.exp_log hratio_pos, Real.exp_log halpha]
      have hrmax_ne : rmax ≠ 0 := ne_of_gt (lt_trans hrz0 hrzmax)
      field_simp [ne_of_gt hrz0, ne_of_gt hrem_pos, halpha_ne, hrmax_ne]
      ring
    · unfold logisticInhNullclinePrintedEq30 logisticInhNullclineExact
      field_simp [hcIE]
      ring
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold logisticInhNullclinePrintedEq30 logisticInhNullclineExact
      ring_nf
    · unfold logisticJacExact
      norm_num
    · unfold logisticJacPrintedEq32
      norm_num
    · unfold logisticJacExact
      norm_num
    · unfold logisticJacPrintedEq32
      norm_num
  · intro cEE cEI cIE cII pE pI hcEE hcIE hcEI hcII hpE hpI
    dsimp only
    set u := -cII * pI
    have hu_pos : 0 < u := mul_pos (by linarith) hpI
    have h1u_pos : 0 < 1 + u := by linarith
    have h1u_ne : 1 + u ≠ 0 := ne_of_gt h1u_pos
    have hcII_ne : cII ≠ 0 := ne_of_lt hcII
    have hcEI_ne : cEI ≠ 0 := ne_of_lt hcEI
    have hcIE_ne : cIE ≠ 0 := ne_of_gt hcIE
    have hpI_ne : pI ≠ 0 := ne_of_gt hpI
    have htr : (logisticReducedJac cEE cEI cIE cII pE pI).trace = cEE * pE - (2 + u) := by
      simp [logisticReducedJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two, u]
      ring
    have hdet : (logisticReducedJac cEE cEI cIE cII pE pI).det =
        (-1 + cEE * pE) * (-1 - u) - cEI * pE * (cIE * pI) := by
      simp [logisticReducedJac, Matrix.det_fin_two, u]
    have hrat_pos : 0 < cIE * cEI / cII :=
      div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcIE hcEI) hcII
    have hfac_pos : 0 < 1 - 1 / (1 + u) ^ 2 := by
      have hsq : 1 < (1 + u) ^ 2 := by nlinarith
      rw [sub_pos, div_lt_one (by positivity)]
      exact hsq
    have hfac_lt1 : 1 - 1 / (1 + u) ^ 2 < 1 := by
      have : 0 < 1 / (1 + u) ^ 2 := by positivity
      linarith
    have hbt_iff :
        (logisticReducedJac cEE cEI cIE cII pE pI).trace = 0 ∧
          (logisticReducedJac cEE cEI cIE cII pE pI).det = 0 ↔
        cEE = cIE * cEI / cII * (1 - 1 / (1 + u) ^ 2) ∧
          pE = (1 + u) ^ 2 / (cIE * -cEI * pI) := by
      rw [htr, hdet]
      constructor
      · rintro ⟨ht, hd⟩
        have hcp : cEE * pE = 2 + u := by linarith
        rw [hcp] at hd
        have hprod : cIE * -cEI * pI * pE = (1 + u) ^ 2 := by linarith
        have hpE_eq : pE = (1 + u) ^ 2 / (cIE * -cEI * pI) := by
          field_simp [hcIE_ne, hcEI_ne, hpI_ne]
          linarith
        refine ⟨?_, hpE_eq⟩
        rw [hpE_eq] at hcp
        have hcEE_eq : cEE = (2 + u) * (cIE * -cEI * pI) / (1 + u) ^ 2 := by
          field_simp [h1u_ne, hcIE_ne, hcEI_ne, hpI_ne] at hcp ⊢
          linarith
        rw [hcEE_eq]
        have hu_def : u = -cII * pI := rfl
        field_simp [hcII_ne, h1u_ne]
        rw [hu_def]
        ring
      · rintro ⟨hcEE_eq, hpE_eq⟩
        have hu_def : u = -cII * pI := rfl
        have hcp : cEE * pE = 2 + u := by
          rw [hcEE_eq, hpE_eq]
          field_simp [hcII_ne, h1u_ne, hcIE_ne, hcEI_ne, hpI_ne]
          rw [hu_def]
          ring
        refine ⟨by linarith, ?_⟩
        rw [hcp, hpE_eq]
        field_simp [hcIE_ne, hcEI_ne, hpI_ne]
        ring
    refine ⟨hbt_iff, mul_pos hrat_pos hfac_pos, ?_, ?_⟩
    · calc cIE * cEI / cII * (1 - 1 / (1 + u) ^ 2)
          < cIE * cEI / cII * 1 := mul_lt_mul_of_pos_left hfac_lt1 hrat_pos
        _ = cIE * cEI / cII := mul_one _
    · intro hbt
      have ⟨_, hpE_eq⟩ := hbt_iff.mp hbt
      have hcp : cEE * pE = 2 + u := by
        have ht := hbt.1
        rw [htr] at ht
        linarith
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [logisticReducedJac, btJacobian]
      · linarith
      · rw [hpE_eq]
        field_simp [hcIE_ne, hcEI_ne, hpI_ne]
      · dsimp only [u]; ring
  · intro alpha beta halpha hbeta
    have ha : alpha ≠ 0 := ne_of_gt halpha
    have hb : beta ≠ 0 := ne_of_gt hbeta
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [btJacobian, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    · simp [btJacobian, Matrix.det_fin_two]
      field_simp [hb]
      ring
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [btJacobian, Matrix.mul_apply, Fin.sum_univ_two] <;>
        (field_simp [hb]; ring)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [btTransform, btTransformInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | (field_simp [ha, hb]; ring) | field_simp [ha, hb]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [btJacobian, btTransform, btTransformInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
        (try field_simp [ha, hb]) <;> (try simp)

theorem solution_linear_regime_decoupling_and_oscillatory_flow :
    StatementLinearRegimeDecouplingAndOscillatoryFlow := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b mu ha
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [slopeMatchedJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      ring
    · simp [slopeMatchedJac, Matrix.det_fin_two]
      field_simp [ha]
      ring
    · ext i
      fin_cases i <;>
        simp [slopeMatchedJac, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        (field_simp [ha]; ring)
    · ext i
      fin_cases i <;>
        simp [slopeMatchedJac, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        (field_simp [ha]; ring)
  · intro a b E I ha hab
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [decouplingMat, decouplingMatInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
        (field_simp [ha, hab_ne]; ring)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [decouplingMat, decouplingMatInv, slopeMatchedJac, Matrix.mul_apply, Fin.sum_univ_two] <;>
        (field_simp [ha, hab_ne]; ring)
    · ext i
      fin_cases i <;>
        simp [decouplingMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        (field_simp [ha, hab_ne]; ring)
  · intro a b E0 I0 ha hab
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold linearSolE
      simp
      field_simp [ha, hab_ne]
      ring
    · unfold linearSolI
      simp
      field_simp [ha, hab_ne]
      ring
    · intro t
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold linearSolE linearSolI
        have h1 : HasDerivAt (fun s : ℝ => (a - b) * s) ((a - b) * 1) t :=
          (hasDerivAt_id t).const_mul (a - b)
        have h2 := (h1.exp.const_mul (a / (a - b) * (E0 - b / a * I0))).const_add
          (a / (a - b) * (I0 - E0) * (b / a))
        rwa [show a / (a - b) * (E0 - b / a * I0) * (Real.exp ((a - b) * t) * ((a - b) * 1)) =
            a * (a / (a - b) * (I0 - E0) * (b / a) +
              a / (a - b) * (E0 - b / a * I0) * Real.exp ((a - b) * t)) -
            b * (a / (a - b) * (I0 - E0) +
              a / (a - b) * (E0 - b / a * I0) * Real.exp ((a - b) * t)) by
          field_simp [ha, hab_ne]; ring] at h2
      · unfold linearSolE linearSolI
        have h1 : HasDerivAt (fun s : ℝ => (a - b) * s) ((a - b) * 1) t :=
          (hasDerivAt_id t).const_mul (a - b)
        have h2 := (h1.exp.const_mul (a / (a - b) * (E0 - b / a * I0))).const_add
          (a / (a - b) * (I0 - E0))
        rwa [show a / (a - b) * (E0 - b / a * I0) * (Real.exp ((a - b) * t) * ((a - b) * 1)) =
            a * (a / (a - b) * (I0 - E0) * (b / a) +
              a / (a - b) * (E0 - b / a * I0) * Real.exp ((a - b) * t)) -
            b * (a / (a - b) * (I0 - E0) +
              a / (a - b) * (E0 - b / a * I0) * Real.exp ((a - b) * t)) by
          field_simp [ha, hab_ne]; ring] at h2
      · unfold linearSolE linearSolI
        field_simp [ha, hab_ne]
        ring
      · unfold linearSolE linearSolI
        field_simp [ha, hab_ne]
        ring
    · intro hlt
      have hneg : a - b < 0 := sub_neg.mpr hlt
      have hexp0 : Filter.Tendsto (fun t : ℝ => Real.exp ((a - b) * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_atBot_of_mul_neg hneg)
      constructor
      · unfold linearSolE
        have hlim := tendsto_const_nhds (x := a / (a - b) * (I0 - E0) * (b / a)) |>.add
          (hexp0.const_mul (a / (a - b) * (E0 - b / a * I0)))
        have hval : a / (a - b) * (I0 - E0) * (b / a) +
            a / (a - b) * (E0 - b / a * I0) * 0 = b / (a - b) * (I0 - E0) := by
          field_simp [ha, hab_ne]
          ring
        rwa [hval] at hlim
      · unfold linearSolI
        have hlim := tendsto_const_nhds (x := a / (a - b) * (I0 - E0)) |>.add
          (hexp0.const_mul (a / (a - b) * (E0 - b / a * I0)))
        simpa [mul_zero, add_zero] using hlim
  · intro sigma omega t u0
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [rotFlowMat]
    · simp only [rotFlowMat, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have htrig := Real.cos_sq_add_sin_sq (omega * t)
      have hexp : Real.exp (2 * sigma * t) = Real.exp (sigma * t) * Real.exp (sigma * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      linear_combination Real.exp (sigma * t) ^ 2 * htrig
    · intro i j
      have hexp : HasDerivAt (fun s : ℝ => Real.exp (sigma * s))
          (Real.exp (sigma * t) * (sigma * 1)) t :=
        ((hasDerivAt_id t).const_mul sigma).exp
      have hcos : HasDerivAt (fun s : ℝ => Real.cos (omega * s))
          (-Real.sin (omega * t) * (omega * 1)) t :=
        ((hasDerivAt_id t).const_mul omega).cos
      have hsin : HasDerivAt (fun s : ℝ => Real.sin (omega * s))
          (Real.cos (omega * t) * (omega * 1)) t :=
        ((hasDerivAt_id t).const_mul omega).sin
      fin_cases i <;> fin_cases j
      · exact (hexp.mul hcos).congr_deriv
          (by simp [rotFlowMat, rotGenMat, Matrix.mul_apply, Fin.sum_univ_two]; ring)
      · exact (hexp.mul hsin).congr_deriv
          (by simp [rotFlowMat, rotGenMat, Matrix.mul_apply, Fin.sum_univ_two]; ring)
      · exact (hexp.neg.mul hsin).congr_deriv
          (by simp [rotFlowMat, rotGenMat, Matrix.mul_apply, Fin.sum_univ_two]; ring)
      · exact (hexp.mul hcos).congr_deriv
          (by simp [rotFlowMat, rotGenMat, Matrix.mul_apply, Fin.sum_univ_two]; ring)
    · simp only [rotFlowMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have htrig := Real.cos_sq_add_sin_sq (omega * t)
      have hexp : Real.exp (2 * sigma * t) = Real.exp (sigma * t) * Real.exp (sigma * t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      linear_combination Real.exp (sigma * t) ^ 2 * (u0 0 ^ 2 + u0 1 ^ 2) * htrig
    · intro homega
      have hw : omega ≠ 0 := ne_of_gt homega
      have harg : omega * (t + 2 * Real.pi / omega) = omega * t + 2 * Real.pi := by
        field_simp [hw]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotFlowMat, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem solution_perturbed_jacobian_stability_and_eigen_errata_audit :
    StatementPerturbedJacobianStabilityAndEigenErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b mu eps
    have htr : (perturbedJac a b mu eps).trace = (a - b) - mu := by
      simp [perturbedJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      ring
    have hdet : (perturbedJac a b mu eps).det = a * eps + b * mu := by
      simp [perturbedJac, Matrix.det_fin_two]
      ring
    refine ⟨htr, hdet, ?_, ?_, ?_, ?_⟩
    · intro ha0
      rw [htr, hdet]
      constructor
      · rintro ⟨ht, hd⟩
        refine ⟨by linarith, ?_⟩
        have h1 : -(b * mu) < a * eps := by linarith
        have h2 : -(b / a) * mu = -(b * mu) / a := by field_simp [ne_of_gt ha0]
        rw [h2, div_lt_iff₀ ha0]
        linarith
      · rintro ⟨h1, h2⟩
        refine ⟨by linarith, ?_⟩
        have h3 : -(b / a) * mu = -(b * mu) / a := by field_simp [ne_of_gt ha0]
        rw [h3, div_lt_iff₀ ha0] at h2
        linarith
    · intro hdisc
      have hsum : perturbedLamSlow a b mu eps + perturbedLamFast a b mu eps = (a - b) - mu := by
        unfold perturbedLamSlow perturbedLamFast
        ring
      have hprod : perturbedLamSlow a b mu eps * perturbedLamFast a b mu eps = a * eps + b * mu := by
        unfold perturbedLamSlow perturbedLamFast
        have hsq : Real.sqrt (perturbedDisc a b mu eps) ^ 2 = perturbedDisc a b mu eps :=
          Real.sq_sqrt hdisc
        unfold perturbedDisc at hsq ⊢
        nlinarith
      refine ⟨hsum, hprod, ?_⟩
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by nlinarith⟩
      · rintro ⟨ht, hd⟩
        have hsq_nn : 0 ≤ Real.sqrt (perturbedDisc a b mu eps) := Real.sqrt_nonneg _
        have hsq_lt : Real.sqrt (perturbedDisc a b mu eps) < -((a - b) - mu) := by
          rw [Real.sqrt_lt' (by linarith)]
          unfold perturbedDisc
          nlinarith
        unfold perturbedLamSlow perturbedLamFast
        exact ⟨by linarith, by linarith⟩
    · intro ha
      rw [htr, hdet]
      constructor
      · rintro ⟨ht, hd⟩
        have hmu : mu = a - b := by linarith
        refine ⟨hmu, ?_⟩
        rw [hmu] at hd
        field_simp [ha]
        linarith
      · rintro ⟨hmu, heps⟩
        refine ⟨by linarith, ?_⟩
        rw [hmu, heps]
        field_simp [ha]
        ring
    · intro ha
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [perturbedJac, Matrix.mul_apply, Fin.sum_univ_two] <;>
        (field_simp [ha]; ring)
  · intro a b mu eps hab
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hba_ne : b - a ≠ 0 := ne_of_gt hba_pos
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr (ne_of_lt hab)
    have htr_d : HasDerivAt (fun s : ℝ => (a - b) - s * mu) (0 - 1 * mu) 0 :=
      (hasDerivAt_const 0 (a - b)).sub ((hasDerivAt_id 0).mul_const mu)
    have hdisc_d : HasDerivAt (fun s : ℝ => perturbedDisc a b (s * mu) (s * eps))
        (2 * (a - b) * (-mu) - 4 * (a * eps + b * mu)) 0 := by
      unfold perturbedDisc
      have h1 : HasDerivAt (fun s : ℝ => ((a - b) - s * mu) ^ 2)
          (2 * ((a - b) - 0 * mu) ^ (2 - 1) * (0 - 1 * mu)) 0 := htr_d.pow 2
      have h2 : HasDerivAt (fun s : ℝ => a * (s * eps) + b * (s * mu))
          (a * (1 * eps) + b * (1 * mu)) 0 :=
        (((hasDerivAt_id 0).mul_const eps).const_mul a).add
          (((hasDerivAt_id 0).mul_const mu).const_mul b)
      have h3 := h1.sub (h2.const_mul 4)
      rwa [show 2 * ((a - b) - 0 * mu) ^ (2 - 1) * (0 - 1 * mu) -
          4 * (a * (1 * eps) + b * (1 * mu)) =
          2 * (a - b) * -mu - 4 * (a * eps + b * mu) by ring] at h3
    have hdisc0 : perturbedDisc a b (0 * mu) (0 * eps) = (b - a) ^ 2 := by
      unfold perturbedDisc
      ring
    have hdisc0_ne : perturbedDisc a b (0 * mu) (0 * eps) ≠ 0 := by
      rw [hdisc0]
      positivity
    have hsqrt0 : Real.sqrt (perturbedDisc a b (0 * mu) (0 * eps)) = b - a := by
      rw [hdisc0, Real.sqrt_sq (le_of_lt hba_pos)]
    have hsqrt_d : HasDerivAt (fun s : ℝ => Real.sqrt (perturbedDisc a b (s * mu) (s * eps)))
        ((2 * (a - b) * (-mu) - 4 * (a * eps + b * mu)) / (2 * (b - a))) 0 := by
      have h := hdisc_d.sqrt hdisc0_ne
      rwa [hsqrt0] at h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold perturbedLamSlow lam1FirstOrderExact
      have h := (htr_d.add hsqrt_d).div_const 2
      rwa [show (0 - 1 * mu + (2 * (a - b) * -mu - 4 * (a * eps + b * mu)) / (2 * (b - a))) / 2 =
          -(a * eps + b * mu) / (b - a) by field_simp [hba_ne]; ring] at h
    · unfold perturbedLamFast
      have h := (htr_d.sub hsqrt_d).div_const 2
      rwa [show (0 - 1 * mu - (2 * (a - b) * -mu - 4 * (a * eps + b * mu)) / (2 * (b - a))) / 2 =
          a * (eps + mu) / (b - a) by field_simp [hba_ne]; ring] at h
    · unfold lam1FirstOrderExact lam2FirstOrderExact
      field_simp [hba_ne]
      ring
    · unfold lam1FirstOrderExact lam2FirstOrderExact
      field_simp [hba_ne]
      ring
    · unfold lam1PrintedAfterEq42 lam1FirstOrderExact
      field_simp [hba_ne]
      ring
    · unfold lam1PrintedAfterEq42 lam2PrintedAfterEq42
      field_simp [hba_ne, hab_ne]
      ring
  · have hdisc_ce : perturbedDisc 1 2 (1 / 10) 0 = 41 / 100 := by
      unfold perturbedDisc; norm_num
    have hsqrt_lt : Real.sqrt (41 / 100 : ℝ) < 11 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsqrt_nn : 0 ≤ Real.sqrt (41 / 100 : ℝ) := Real.sqrt_nonneg _
    have hdisc_sn : perturbedDisc 1 2 (1 / 10) (-(1 / 5)) = (11 / 10) ^ 2 := by
      unfold perturbedDisc; norm_num
    refine ⟨by rw [hdisc_ce]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold perturbedLamSlow; rw [hdisc_ce]; linarith
    · unfold perturbedLamFast; rw [hdisc_ce]; linarith
    · unfold lam1FirstOrderExact; norm_num
    · unfold lam1PrintedAfterEq42; norm_num
    · unfold lam1PrintedAfterEq42 lam2PrintedAfterEq42; norm_num
    · simp [perturbedJac, Matrix.det_fin_two]; norm_num
    · unfold perturbedLamSlow
      rw [hdisc_sn, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 10)]
      norm_num
    · unfold lam1FirstOrderExact; norm_num
    · unfold lam1PrintedAfterEq42; norm_num
  · intro a b mu eps lam ha
    refine ⟨?_, ?_, ?_⟩
    · intro hchar
      ext i
      fin_cases i <;>
        simp [perturbedJac, eigVecExact, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · field_simp [ha]
        linarith
      · field_simp [ha]
        ring
    · simp [perturbedJac, eigVec1PrintedEq53, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      field_simp [ha]
      ring
    · simp [perturbedJac, eigVec2PrintedEq53, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
  · have hdisc23 : perturbedDisc 2 3 (1 / 10) 0 = 1 / 100 := by
      unfold perturbedDisc; norm_num
    have hlam23 : perturbedLamSlow 2 3 (1 / 10) 0 = -(1 / 2 : ℝ) := by
      unfold perturbedLamSlow
      rw [hdisc23, show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
      norm_num
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        simp [perturbedJac, eigVecExact, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
        norm_num
    · simp [perturbedJac, eigVec2PrintedEq53, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    · rw [hlam23]; norm_num
    · rw [hlam23]
      simp [perturbedJac, eigVec1PrintedEq53, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num

theorem solution_avalanche_scaling_mle_and_branching_ratio_audit :
    StatementAvalancheScalingMLEAndBranchingRatioAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F gamma T hT
    unfold avalancheProfile
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div F (ne_of_gt hT)]
    simp only [zero_div, div_self (ne_of_gt hT), smul_eq_mul]
    rw [← mul_assoc]
    congr 1
    calc T ^ (gamma - 1) * T
        = T ^ (gamma - 1) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = T ^ (gamma - 1 + 1) := (Real.rpow_add hT (gamma - 1) 1).symm
      _ = T ^ gamma := by ring_nf
  · intro tau alpha gamma htau _ _
    have htau_ne : tau - 1 ≠ 0 := by linarith
    constructor
    · intro h
      rw [h]
      field_simp [htau_ne]
    · intro h
      field_simp [htau_ne]
      linarith
  · norm_num
  · intro N sMin sumLog hN _ hsumLog
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have haStar_gt : 1 < paretoMLE N sumLog := by
      unfold paretoMLE
      have : 0 < (N : ℝ) / sumLog := div_pos hN_pos hsumLog
      linarith
    refine ⟨haStar_gt, ?_⟩
    intro alpha halpha hne
    set aStar := paretoMLE N sumLog
    have ha1_pos : 0 < alpha - 1 := by linarith
    have has1_pos : 0 < aStar - 1 := by linarith
    have hx_pos : 0 < (alpha - 1) / (aStar - 1) := div_pos ha1_pos has1_pos
    have hx_ne1 : (alpha - 1) / (aStar - 1) ≠ 1 := by
      intro hx1
      have h1 : alpha - 1 = aStar - 1 := (div_eq_one_iff_eq (ne_of_gt has1_pos)).mp hx1
      exact hne (by linarith)
    have hlog_lt := Real.log_lt_sub_one_of_pos hx_pos hx_ne1
    rw [Real.log_div (ne_of_gt ha1_pos) (ne_of_gt has1_pos)] at hlog_lt
    have hmul := mul_lt_mul_of_pos_left hlog_lt hN_pos
    have hrhs : (N : ℝ) * ((alpha - 1) / (aStar - 1) - 1) = (alpha - aStar) * sumLog := by
      dsimp only [aStar]
      unfold paretoMLE
      field_simp [ne_of_gt hN_pos, ne_of_gt hsumLog]
      ring
    rw [hrhs] at hmul
    unfold paretoLogLik
    linarith
  · intro C g0 tau kEE nE wEE kEI nI wEI wE VRe VRi VE
      hC hg0 htau hkEE hnE hwEE hkEI hnI hwEI hwE hVRiVE hVEVRe
    have hC_ne : C ≠ 0 := ne_of_gt hC
    have hE_pos : 0 < kEE * nE * wEE := by positivity
    have hE_ne : kEE * nE * wEE ≠ 0 := ne_of_gt hE_pos
    have hdiffI_pos : 0 < VE - VRi := by linarith
    have hdiffI_ne : VE - VRi ≠ 0 := ne_of_gt hdiffI_pos
    constructor
    · unfold meanDeltaVExact
      constructor
      · intro h0
        have hfac : (g0 * tau / C) * (kEE * nE * wEE * (VRe - VE) - kEI * nI * wEI * (VE - VRi)) = 0 := by
          have hrew :
              (kEE * nE) * (1 / C) * g0 * wEE * tau * (VRe - VE) +
                (kEI * nI) * (1 / C) * g0 * wEI * tau * (VRi - VE) =
              (g0 * tau / C) * (kEE * nE * wEE * (VRe - VE) - kEI * nI * wEI * (VE - VRi)) := by
            field_simp [hC_ne]
            ring
          linarith
        have hpref : g0 * tau / C ≠ 0 := ne_of_gt (by positivity)
        have hbal : kEE * nE * wEE * (VRe - VE) - kEI * nI * wEI * (VE - VRi) = 0 :=
          (mul_eq_zero.mp hfac).resolve_left hpref
        rw [div_eq_div_iff hE_ne hdiffI_ne]
        linarith
      · intro hrat
        have hbal : kEI * nI * wEI * (VE - VRi) = (VRe - VE) * (kEE * nE * wEE) :=
          (div_eq_div_iff hE_ne hdiffI_ne).mp hrat
        field_simp [hC_ne]
        linear_combination -(g0 * tau) * hbal
    · unfold meanDeltaVPrintedEq46
      have hV_pos : 0 < VRe - VE := by linarith
      positivity
  · unfold meanDeltaVExact meanDeltaVPrintedEq46
    norm_num
  · intro Vth dV pSlope
    let F : ℝ → ℝ := fun v => pSlope * (v - Vth) ^ 2 / 2
    have hderiv : ∀ v ∈ Set.uIcc (Vth - dV) Vth, HasDerivAt F (pSlope * (v - Vth)) v := by
      intro v _
      have h1 : HasDerivAt (fun x : ℝ => x - Vth) 1 v := (hasDerivAt_id v).sub_const Vth
      have h2 := ((h1.pow 2).const_mul pSlope).div_const 2
      exact h2.congr_deriv (by norm_num; ring)
    have hcont : Continuous (fun v : ℝ => pSlope * (v - Vth)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    ring
  · intro C g0 tau kEE kEI NE NI wEE wEI rE rI VRe VRi Vth
      hC hg0 htau hkEE hkEI hNE hNI hwEE hwEI hrE hrI hVRe hVRi
    dsimp only
    set A := tau ^ 2 * g0 ^ 2 * wEE ^ 2 * rE * (VRe - Vth) ^ 2
    set B := tau ^ 2 * g0 ^ 2 * wEI ^ 2 * rI * (VRi - Vth) ^ 2
    have hA_pos : 0 < A := by
      have hsq : 0 < (VRe - Vth) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hVRe)
      positivity
    have hB_pos : 0 < B := by
      have hsq : 0 < (VRi - Vth) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hVRi)
      positivity
    have hden_pos : 0 < kEE * A + kEI * B := by positivity
    have hden_eq :
        tau ^ 2 * g0 ^ 2 * kEE * wEE ^ 2 * rE * (VRe - Vth) ^ 2 +
          tau ^ 2 * g0 ^ 2 * kEI * wEI ^ 2 * rI * (VRi - Vth) ^ 2 =
        kEE * A + kEI * B := by
      dsimp only [A, B]; ring
    have hnum_eq :
        tau ^ 2 * g0 ^ 2 * (wEE ^ 2 * rE * (VRe - Vth) ^ 2 + wEI ^ 2 * rI * (VRi - Vth) ^ 2) =
        A + B := by
      dsimp only [A, B]; ring
    have h50_eq :
        branchingRatioPrintedEq50 tau g0 wEE wEI rE rI
          (tau ^ 2 * g0 ^ 2 * kEE * wEE ^ 2 * rE)
          (tau ^ 2 * g0 ^ 2 * kEI * wEI ^ 2 * rI) VRe VRi Vth =
        (A + B) / (kEE * A + kEI * B) := by
      unfold branchingRatioPrintedEq50
      rw [hnum_eq, hden_eq]
    have hC_ne : C ≠ 0 := ne_of_gt hC
    have hNE_ne : NE ≠ 0 := ne_of_gt hNE
    have hNI_ne : NI ≠ 0 := ne_of_gt hNI
    have hrE_ne : rE ≠ 0 := ne_of_gt hrE
    have hden_ne :
        tau ^ 2 * g0 ^ 2 * kEE * wEE ^ 2 * rE * (VRe - Vth) ^ 2 +
          tau ^ 2 * g0 ^ 2 * kEI * wEI ^ 2 * rI * (VRi - Vth) ^ 2 ≠ 0 := by
      rw [hden_eq]; exact ne_of_gt hden_pos
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold varDeltaVPrintedEq47 varDeltaVExact
      field_simp [hC_ne]
    · unfold varDeltaVExact fpThresholdSlope branchingRatioExact
      field_simp [hC_ne, hNE_ne, hNI_ne, hrE_ne, hden_ne]
    · unfold branchingRatioExact
      rw [div_eq_one_iff_eq hden_ne]
      ring
    · rw [h50_eq, le_div_iff₀ hden_pos]
      have h1 : min kEE⁻¹ kEI⁻¹ * (kEE * A) ≤ A := by
        calc min kEE⁻¹ kEI⁻¹ * (kEE * A)
            ≤ kEE⁻¹ * (kEE * A) := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = A := by field_simp [ne_of_gt hkEE]
      have h2 : min kEE⁻¹ kEI⁻¹ * (kEI * B) ≤ B := by
        calc min kEE⁻¹ kEI⁻¹ * (kEI * B)
            ≤ kEI⁻¹ * (kEI * B) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = B := by field_simp [ne_of_gt hkEI]
      linarith
    · rw [h50_eq, div_le_iff₀ hden_pos]
      have h1 : A ≤ max kEE⁻¹ kEI⁻¹ * (kEE * A) := by
        calc A = kEE⁻¹ * (kEE * A) := by field_simp [ne_of_gt hkEE]
          _ ≤ max kEE⁻¹ kEI⁻¹ * (kEE * A) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : B ≤ max kEE⁻¹ kEI⁻¹ * (kEI * B) := by
        calc B = kEI⁻¹ * (kEI * B) := by field_simp [ne_of_gt hkEI]
          _ ≤ max kEE⁻¹ kEI⁻¹ * (kEI * B) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      linarith
    · intro hkEE200 hkEI50
      rw [h50_eq, div_le_iff₀ hden_pos]
      nlinarith

end BioProblems.ConductanceEIAvalanchesBT
