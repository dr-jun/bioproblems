import BioProblems.Statements.StochasticHHCriticalIntermittency

/-!
# Proofs for Single-Neuron Critical Intermittency in a Stochastic Hodgkin-Huxley Model

Complete machine-checked Lean 4 proofs for Konstantinos Varvaras, Fotios K. Diakonos,
and Efstratios K. Kosmidis (2025), *European Journal of Neuroscience* 62(12): e70355
(DOI:10.1111/ejn.70355, PMC12710146, PMID:41404905).
-/

namespace BioProblems.StochasticHHCriticalIntermittency

/-! ## Theorem 1: MCF critical map, power-law derivation, mean divergence & Sec. 3.1 / Fig. 6c-d audits -/

private lemma mcfSurvival_eq_normalized {u z phiR L : ℝ} (hu : 0 < u) (hz : 1 < z) (hphiR : 0 < phiR)
    (hL : 0 ≤ L) :
    mcfSurvival u z phiR L =
      (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-(1 / (z - 1))) := by
  unfold mcfSurvival mcfReinject
  have hzm1 : 0 < z - 1 := sub_pos.mpr hz
  have hzm1_ne : z - 1 ≠ 0 := ne_of_gt hzm1
  have hfac : phiR ^ (1 - z) * phiR ^ (z - 1) = 1 := by
    rw [← Real.rpow_add hphiR]
    have h0 : 1 - z + (z - 1) = 0 := by ring
    rw [h0, Real.rpow_zero]
  have harg : phiR ^ (1 - z) + u * (z - 1) * L =
      phiR ^ (1 - z) * (1 + u * (z - 1) * phiR ^ (z - 1) * L) := by
    calc phiR ^ (1 - z) + u * (z - 1) * L
        = phiR ^ (1 - z) * 1 + (phiR ^ (1 - z) * phiR ^ (z - 1)) * (u * (z - 1) * L) := by
          rw [hfac, mul_one, one_mul]
      _ = phiR ^ (1 - z) * (1 + u * (z - 1) * phiR ^ (z - 1) * L) := by ring
  have ha_pos : 0 < phiR ^ (1 - z) := Real.rpow_pos_of_pos hphiR _
  have hb_nonneg : 0 ≤ 1 + u * (z - 1) * phiR ^ (z - 1) * L := by
    have : 0 ≤ u * (z - 1) * phiR ^ (z - 1) * L := by positivity
    linarith
  have hpow_phiR : (phiR ^ (1 - z)) ^ (-(1 / (z - 1))) = phiR := by
    rw [← Real.rpow_mul (le_of_lt hphiR)]
    have hexp : (1 - z) * -(1 / (z - 1)) = 1 := by field_simp [hzm1_ne]; ring
    rw [hexp, Real.rpow_one]
  rw [harg, Real.mul_rpow (le_of_lt ha_pos) hb_nonneg, hpow_phiR,
      mul_div_cancel_left₀ _ (ne_of_gt hphiR)]

theorem solution_mcf_critical_map_power_law_and_spiking_rate_audit :
    StatementMCFCriticalMapPowerLawAndSpikingRateAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hzm1 : 0 < z - 1 := sub_pos.mpr hz
    have hzm1_ne : z - 1 ≠ 0 := ne_of_gt hzm1
    have hgt1 : 1 < mcfExponent z := by
      unfold mcfExponent
      rw [one_lt_div hzm1]; linarith
    have hsub1 : mcfExponent z - 1 = 1 / (z - 1) := by
      unfold mcfExponent
      field_simp [hzm1_ne]; ring
    refine ⟨hgt1, hsub1, ?_⟩
    unfold mcfExponent
    have hden_ne : z / (z - 1) - 1 ≠ 0 := by
      rw [show z / (z - 1) - 1 = 1 / (z - 1) from hsub1]
      exact div_ne_zero one_ne_zero hzm1_ne
    field_simp [hzm1_ne, hden_ne]
    ring
  · intro z1 z2 hz1 hlt
    unfold mcfExponent
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro u z phiR hu hz hphiR
    have hzm1 : 0 < z - 1 := sub_pos.mpr hz
    have hzm1_ne : z - 1 ≠ 0 := ne_of_gt hzm1
    have ha_pos : 0 < phiR ^ (1 - z) := Real.rpow_pos_of_pos hphiR _
    have hb_pos : 0 < u * (z - 1) := mul_pos hu hzm1
    have hpow_phiR : (phiR ^ (1 - z)) ^ (-(1 / (z - 1))) = phiR := by
      rw [← Real.rpow_mul (le_of_lt hphiR)]
      have hexp : (1 - z) * -(1 / (z - 1)) = 1 := by field_simp [hzm1_ne]; ring
      rw [hexp, Real.rpow_one]
    have hsurv0 : mcfSurvival u z phiR 0 = 1 := by
      unfold mcfSurvival mcfReinject
      rw [mul_zero, add_zero, hpow_phiR, div_self (ne_of_gt hphiR)]
    refine ⟨?_, ?_, hsurv0, ?_, ?_, ?_, ?_⟩
    · intro l hl
      have harg_pos : 0 < phiR ^ (1 - z) + u * (z - 1) * l := by nlinarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold mcfWaitTime mcfReinject
        rw [← Real.rpow_mul (le_of_lt harg_pos)]
        have hexp : -(1 / (z - 1)) * (1 - z) = 1 := by field_simp [hzm1_ne]; ring
        rw [hexp, Real.rpow_one, add_sub_cancel_left, mul_div_cancel_left₀ _ (ne_of_gt hb_pos)]
      · unfold mcfSurvival mcfReinject
        exact div_pos (Real.rpow_pos_of_pos harg_pos _) hphiR
      · unfold mcfSurvival mcfReinject
        rw [div_le_one hphiR]
        calc (phiR ^ (1 - z) + u * (z - 1) * l) ^ (-(1 / (z - 1)))
            ≤ (phiR ^ (1 - z)) ^ (-(1 / (z - 1))) := by
              have hle : phiR ^ (1 - z) ≤ phiR ^ (1 - z) + u * (z - 1) * l := by nlinarith
              exact Real.rpow_le_rpow_of_nonpos ha_pos hle (neg_nonpos.mpr (by positivity))
          _ = phiR := hpow_phiR
      · unfold mcfSurvival mcfReinject mcfDensity
        have haff : HasDerivAt (fun t => phiR ^ (1 - z) + u * (z - 1) * t) (u * (z - 1)) l := by
          have h1 := ((hasDerivAt_id l).const_mul (u * (z - 1))).const_add (phiR ^ (1 - z))
          simpa [mul_one] using h1
        have hrpow := haff.rpow_const (p := -(1 / (z - 1))) (Or.inl (ne_of_gt harg_pos))
        have hdiv := hrpow.div_const phiR
        refine hdiv.congr_deriv ?_
        have hexp_eq : -(1 / (z - 1)) - 1 = -(z / (z - 1)) := by field_simp [hzm1_ne]; ring
        rw [hexp_eq]
        field_simp [hzm1_ne, ne_of_gt hphiR]
    · intro phi hphi _
      unfold mcfReinject mcfWaitTime
      rw [mul_div_cancel₀ _ (ne_of_gt hb_pos), add_sub_cancel, ← Real.rpow_mul (le_of_lt hphi)]
      have hexp : (1 - z) * -(1 / (z - 1)) = 1 := by field_simp [hzm1_ne]; ring
      rw [hexp, Real.rpow_one]
    · unfold mcfSurvival mcfReinject
      have hlin : Filter.Tendsto (fun l => phiR ^ (1 - z) + u * (z - 1) * l)
          Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atTop (phiR ^ (1 - z))
          (Filter.tendsto_id.const_mul_atTop hb_pos)
      have hpow0 : Filter.Tendsto (fun l => (phiR ^ (1 - z) + u * (z - 1) * l) ^ (-(1 / (z - 1))))
          Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (div_pos one_pos hzm1)).comp hlin
      simpa [zero_div] using hpow0.div_const phiR
    · intro hz2
      have h2mz : 0 < 2 - z := sub_pos.mpr hz2
      have hk_pos : 0 < u * (z - 1) * phiR ^ (z - 1) := by positivity
      refine ⟨?_, ?_, ?_⟩
      · unfold mcfTruncMeanLt
        simp
      · intro L hL
        rw [mcfSurvival_eq_normalized hu hz hphiR hL]
        unfold mcfTruncMeanLt
        have hbase_pos : 0 < 1 + u * (z - 1) * phiR ^ (z - 1) * L := by nlinarith
        have haff : HasDerivAt (fun t => 1 + u * (z - 1) * phiR ^ (z - 1) * t)
            (u * (z - 1) * phiR ^ (z - 1)) L := by
          simpa [mul_one] using ((hasDerivAt_id L).const_mul (u * (z - 1) * phiR ^ (z - 1))).const_add 1
        have hrpow := haff.rpow_const (p := -((2 - z) / (z - 1))) (Or.inl (ne_of_gt hbase_pos))
        have hsub := hrpow.const_sub 1
        have hmul := hsub.const_mul (phiR ^ (1 - z) / (u * (2 - z)))
        refine hmul.congr_deriv ?_
        have hexp_eq : -((2 - z) / (z - 1)) - 1 = -(1 / (z - 1)) := by field_simp [hzm1_ne]; ring
        have hfac : phiR ^ (1 - z) * phiR ^ (z - 1) = 1 := by
          rw [← Real.rpow_add hphiR]
          have h0 : 1 - z + (z - 1) = 0 := by ring
          rw [h0, Real.rpow_zero]
        rw [hexp_eq]
        have hcancel : (phiR ^ (1 - z) / (u * (2 - z))) *
            (-(-((2 - z) / (z - 1)) * (u * (z - 1) * phiR ^ (z - 1)))) = 1 := by
          field_simp [ne_of_gt hu, ne_of_gt h2mz, hzm1_ne]
          exact hfac
        calc phiR ^ (1 - z) / (u * (2 - z)) *
              -(u * (z - 1) * phiR ^ (z - 1) * -((2 - z) / (z - 1)) *
                (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-(1 / (z - 1))))
            = ((phiR ^ (1 - z) / (u * (2 - z))) *
                (-(-((2 - z) / (z - 1)) * (u * (z - 1) * phiR ^ (z - 1))))) *
              (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-(1 / (z - 1))) := by ring
          _ = 1 * (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-(1 / (z - 1))) := by rw [hcancel]
          _ = (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-(1 / (z - 1))) := one_mul _
      · unfold mcfTruncMeanLt
        have hlin : Filter.Tendsto (fun L => 1 + u * (z - 1) * phiR ^ (z - 1) * L)
            Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_left Filter.atTop 1
            (Filter.tendsto_id.const_mul_atTop hk_pos)
        have hpow0 : Filter.Tendsto
            (fun L => (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-((2 - z) / (z - 1))))
            Filter.atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop (div_pos h2mz hzm1)).comp hlin
        have hsub1 : Filter.Tendsto
            (fun L => 1 - (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-((2 - z) / (z - 1))))
            Filter.atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub hpow0
        simpa using hsub1.const_mul (phiR ^ (1 - z) / (u * (2 - z)))
    · intro hz2
      subst hz2
      have hup_pos : 0 < u * phiR := mul_pos hu hphiR
      refine ⟨?_, ?_, ?_⟩
      · unfold mcfTruncMeanEq; simp
      · intro L hL
        rw [mcfSurvival_eq_normalized hu (by norm_num) hphiR hL]
        unfold mcfTruncMeanEq
        have hbase_pos : 0 < 1 + u * phiR * L := by nlinarith
        have haff : HasDerivAt (fun t => 1 + u * phiR * t) (u * phiR) L := by
          simpa [mul_one] using ((hasDerivAt_id L).const_mul (u * phiR)).const_add 1
        have hlog := haff.log (ne_of_gt hbase_pos)
        have hdiv := hlog.div_const (u * phiR)
        refine hdiv.congr_deriv ?_
        have hr1 : (2 : ℝ) - 1 = 1 := by norm_num
        rw [hr1, Real.rpow_one, mul_one, div_one, Real.rpow_neg_one]
        field_simp [ne_of_gt hup_pos, ne_of_gt hbase_pos]
      · unfold mcfTruncMeanEq
        have hlin : Filter.Tendsto (fun L => 1 + u * phiR * L) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_left Filter.atTop 1
            (Filter.tendsto_id.const_mul_atTop hup_pos)
        have hlog_top : Filter.Tendsto (fun L => Real.log (1 + u * phiR * L))
            Filter.atTop Filter.atTop :=
          Real.tendsto_log_atTop.comp hlin
        exact Filter.Tendsto.atTop_div_const hup_pos hlog_top
    · intro hz2
      have hzm2 : 0 < z - 2 := sub_pos.mpr hz2
      have hk_pos : 0 < u * (z - 1) * phiR ^ (z - 1) := by positivity
      refine ⟨?_, ?_, ?_⟩
      · unfold mcfTruncMeanGt; simp
      · intro L hL
        rw [mcfSurvival_eq_normalized hu hz hphiR hL]
        unfold mcfTruncMeanGt
        have hbase_pos : 0 < 1 + u * (z - 1) * phiR ^ (z - 1) * L := by nlinarith
        have haff : HasDerivAt (fun t => 1 + u * (z - 1) * phiR ^ (z - 1) * t)
            (u * (z - 1) * phiR ^ (z - 1)) L := by
          simpa [mul_one] using ((hasDerivAt_id L).const_mul (u * (z - 1) * phiR ^ (z - 1))).const_add 1
        have hrpow := haff.rpow_const (p := (z - 2) / (z - 1)) (Or.inl (ne_of_gt hbase_pos))
        have hsub := hrpow.sub_const 1
        have hmul := hsub.const_mul (phiR ^ (1 - z) / (u * (z - 2)))
        refine hmul.congr_deriv ?_
        have hexp_eq : (z - 2) / (z - 1) - 1 = -(1 / (z - 1)) := by field_simp [hzm1_ne]; ring
        have hfac : phiR ^ (1 - z) * phiR ^ (z - 1) = 1 := by
          rw [← Real.rpow_add hphiR]
          have h0 : 1 - z + (z - 1) = 0 := by ring
          rw [h0, Real.rpow_zero]
        rw [hexp_eq]
        have hcancel : (phiR ^ (1 - z) / (u * (z - 2))) *
            (((z - 2) / (z - 1)) * (u * (z - 1) * phiR ^ (z - 1))) = 1 := by
          field_simp [ne_of_gt hu, ne_of_gt hzm2, hzm1_ne]
          exact hfac
        calc phiR ^ (1 - z) / (u * (z - 2)) *
              (u * (z - 1) * phiR ^ (z - 1) * ((z - 2) / (z - 1)) *
                (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-(1 / (z - 1))))
            = ((phiR ^ (1 - z) / (u * (z - 2))) *
                (((z - 2) / (z - 1)) * (u * (z - 1) * phiR ^ (z - 1)))) *
              (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-(1 / (z - 1))) := by ring
          _ = 1 * (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-(1 / (z - 1))) := by rw [hcancel]
          _ = (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ (-(1 / (z - 1))) := one_mul _
      · unfold mcfTruncMeanGt
        have hlin : Filter.Tendsto (fun L => 1 + u * (z - 1) * phiR ^ (z - 1) * L)
            Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_left Filter.atTop 1
            (Filter.tendsto_id.const_mul_atTop hk_pos)
        have hpow_top : Filter.Tendsto
            (fun L => (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ ((z - 2) / (z - 1)))
            Filter.atTop Filter.atTop :=
          (tendsto_rpow_atTop (div_pos hzm2 hzm1)).comp hlin
        have hsub_top : Filter.Tendsto
            (fun L => (1 + u * (z - 1) * phiR ^ (z - 1) * L) ^ ((z - 2) / (z - 1)) - 1)
            Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (-1) hpow_top
        exact hsub_top.const_mul_atTop (by positivity)
  · intro p1 p2 p3 l hp1 hl
    have hfit_pos : 0 < mcfFit p1 p2 p3 l := by
      unfold mcfFit; positivity
    refine ⟨hfit_pos, by unfold mcfFit; simp, ?_, ?_⟩
    · unfold mcfFit
      have h1 : HasDerivAt (fun t => p1 * t ^ (-p2)) (p1 * (-p2 * l ^ (-p2 - 1))) l := by
        simpa [mul_one] using ((hasDerivAt_id l).rpow_const (p := -p2) (Or.inl (ne_of_gt hl))).const_mul p1
      have h2 : HasDerivAt (fun t => Real.exp (-t * p3)) (Real.exp (-l * p3) * (-p3)) l := by
        have hlin : HasDerivAt (fun t => -t * p3) (-p3) l := by
          simpa using ((hasDerivAt_id l).neg.mul_const p3)
        exact hlin.exp
      have hmul := h1.mul h2
      refine hmul.congr_deriv ?_
      have hrsub : l ^ (-p2 - 1) = l ^ (-p2) / l := Real.rpow_sub_one (ne_of_gt hl) (-p2)
      rw [hrsub]
      field_simp [ne_of_gt hl]
      ring
    · field_simp [ne_of_gt hfit_pos, ne_of_gt hl]
  · intro u z phiBar hu hz hphiBar
    dsimp only
    have hzm1 : 0 < z - 1 := sub_pos.mpr hz
    have hzm1_ne : z - 1 ≠ 0 := ne_of_gt hzm1
    have hp2_sub : mcfExponent z - 1 = 1 / (z - 1) := by
      unfold mcfExponent; field_simp [hzm1_ne]; ring
    have hp2_gt1 : 1 < mcfExponent z := by
      unfold mcfExponent; rw [one_lt_div hzm1]; linarith
    have heq_log : phiBar = u * phiBar ^ z ↔
        Real.log phiBar = (mcfExponent z - 1) * Real.log (1 / u) := by
      rw [hp2_sub, Real.log_div one_ne_zero (ne_of_gt hu), Real.log_one, zero_sub]
      constructor
      · intro h
        have hlog := congrArg Real.log h
        rw [Real.log_mul (ne_of_gt hu) (ne_of_gt (Real.rpow_pos_of_pos hphiBar z)),
            Real.log_rpow hphiBar] at hlog
        have h2 : (z - 1) * Real.log phiBar = -Real.log u := by linarith
        calc Real.log phiBar = ((z - 1) * Real.log phiBar) / (z - 1) := by field_simp [hzm1_ne]
          _ = (-Real.log u) / (z - 1) := by rw [h2]
          _ = 1 / (z - 1) * -Real.log u := by ring
      · intro h
        have h2 : (z - 1) * Real.log phiBar = -Real.log u := by
          calc (z - 1) * Real.log phiBar = (z - 1) * (1 / (z - 1) * -Real.log u) := by rw [h]
            _ = -Real.log u := by field_simp [hzm1_ne]
        have hlog : Real.log phiBar = Real.log (u * phiBar ^ z) := by
          rw [Real.log_mul (ne_of_gt hu) (ne_of_gt (Real.rpow_pos_of_pos hphiBar z)),
              Real.log_rpow hphiBar]
          linarith
        have hexp := congrArg Real.exp hlog
        rwa [Real.exp_log hphiBar,
             Real.exp_log (mul_pos hu (Real.rpow_pos_of_pos hphiBar z))] at hexp
    have hlog_cross : Real.log (mcfCrossover u (mcfExponent z)) =
        (mcfExponent z - 1) * Real.log (1 / u) := by
      unfold mcfCrossover
      rw [Real.log_rpow hu, Real.log_div one_ne_zero (ne_of_gt hu), Real.log_one]
      ring
    refine ⟨heq_log, ?_, ?_, ?_, ?_⟩
    · rw [heq_log, ← hlog_cross]
      constructor
      · intro h
        have hexp := congrArg Real.exp h
        unfold mcfCrossover at hexp ⊢
        rwa [Real.exp_log hphiBar,
             Real.exp_log (Real.rpow_pos_of_pos hu _)] at hexp
      · intro h; rw [h]
    · unfold mcfCrossover
      constructor
      · intro hlt
        by_contra hle
        push Not at hle
        have hge : 1 ≤ u ^ (-(mcfExponent z - 1)) := by
          rw [Real.rpow_def_of_pos hu, Real.one_le_exp_iff]
          have hlogle : Real.log u ≤ 0 := Real.log_nonpos (le_of_lt hu) hle
          nlinarith
        linarith
      · intro hu1
        rw [Real.rpow_def_of_pos hu, Real.exp_lt_one_iff]
        have hlogpos : 0 < Real.log u := Real.log_pos hu1
        nlinarith
    · intro hu1
      have hlogpos : 0 < Real.log u := Real.log_pos hu1
      refine ⟨?_, ?_, ?_⟩
      · unfold mcfCrossover
        rw [Real.log_rpow hu]
        nlinarith
      · intro p2a p2b _ hlt
        unfold mcfCrossover
        have hlog_lt : -(p2b - 1) * Real.log u < -(p2a - 1) * Real.log u := by nlinarith
        have hcross_lt : u ^ (-(p2b - 1)) < u ^ (-(p2a - 1)) := by
          rw [Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hu]
          exact Real.exp_lt_exp.mpr (by linarith)
        have hpos_b : 0 < u ^ (-(p2b - 1)) := Real.rpow_pos_of_pos hu _
        refine ⟨hcross_lt, Real.log_lt_log hpos_b hcross_lt, one_div_lt_one_div_of_lt hpos_b hcross_lt⟩
      · intro R0 hR0
        unfold mcfCrossover
        have hrew : R0 / u ^ (-(mcfExponent z - 1)) =
            R0 * Real.exp ((mcfExponent z - 1) * Real.log u) := by
          rw [Real.rpow_def_of_pos hu, div_eq_mul_inv, ← Real.exp_neg]
          congr 2; ring
        refine ⟨hrew, ?_⟩
        rw [hrew, mul_div_cancel_left₀ _ (ne_of_gt hR0), Real.log_exp, Real.log_rpow hu]
        ring
    · intro hu1
      unfold mcfCrossover
      rw [Real.rpow_def_of_pos hu, Real.one_lt_exp_iff]
      have hlogneg : Real.log u < 0 := Real.log_neg hu hu1
      nlinarith
  · intro V ⟨h1, h2⟩; linarith

/-! ## Theorem 2: 13-state, 28-transition ion-channel Markov chain & mean-field reduction -/

theorem solution_markov_chain_detailed_balance_and_mean_field_reduction :
    StatementMarkovChainDetailedBalanceAndMeanFieldReduction := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hhRhoNa hhRhoK hhArea; norm_num
  · intro an bn p
    simp [Fin.sum_univ_five, kMasterRHS]
    ring
  · intro am bm ah bh q
    simp [Fin.sum_univ_four, Fin.sum_univ_two, naMasterRHS]
    ring
  · intro an bn han hbn
    dsimp only
    have hsum_pos : 0 < an + bn := by linarith
    have hni_pos : 0 < gateInf an bn := div_pos han hsum_pos
    have hni_lt1 : gateInf an bn < 1 := by
      unfold gateInf; rw [div_lt_one hsum_pos]; linarith
    refine ⟨⟨hni_pos, hni_lt1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have h1mp : 0 < 1 - gateInf an bn := sub_pos.mpr hni_lt1
      fin_cases k <;> simp [binom4, Nat.choose] <;> positivity
    · simp [Fin.sum_univ_five, binom4, Nat.choose]
      ring
    · simp [binom4, Nat.choose]
    · refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [binom4, Nat.choose, gateInf] <;>
        field_simp [ne_of_gt hsum_pos] <;> ring
    · intro k
      fin_cases k <;>
        simp [kMasterRHS, binom4, Nat.choose, gateInf] <;>
        field_simp [ne_of_gt hsum_pos] <;> ring
  · intro am bm ah bh ham hbm hah hbh
    dsimp only
    have hm_sum : 0 < am + bm := by linarith
    have hh_sum : 0 < ah + bh := by linarith
    have hmi_pos : 0 < gateInf am bm := div_pos ham hm_sum
    have hmi_lt1 : gateInf am bm < 1 := by unfold gateInf; rw [div_lt_one hm_sum]; linarith
    have hhi_pos : 0 < gateInf ah bh := div_pos hah hh_sum
    have hhi_lt1 : gateInf ah bh < 1 := by unfold gateInf; rw [div_lt_one hh_sum]; linarith
    refine ⟨⟨hmi_pos, hmi_lt1, hhi_pos, hhi_lt1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨i, j⟩
      have h1mmp : 0 < 1 - gateInf am bm := sub_pos.mpr hmi_lt1
      have h1mhp : 0 < 1 - gateInf ah bh := sub_pos.mpr hhi_lt1
      fin_cases i <;> fin_cases j <;> simp [binom31, Nat.choose] <;> positivity
    · simp [Fin.sum_univ_four, Fin.sum_univ_two, binom31, Nat.choose]
      ring
    · simp [binom31, Nat.choose]
    · intro j
      fin_cases j <;> refine ⟨?_, ?_, ?_⟩ <;>
        simp [binom31, Nat.choose, gateInf] <;>
        field_simp [ne_of_gt hm_sum, ne_of_gt hh_sum] <;> ring
    · intro i
      fin_cases i <;>
        simp [binom31, Nat.choose, gateInf] <;>
        field_simp [ne_of_gt hm_sum, ne_of_gt hh_sum] <;> ring
    · intro c; ring
    · rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        simp [naMasterRHS, binom31, Nat.choose, gateInf] <;>
        field_simp [ne_of_gt hm_sum, ne_of_gt hh_sum] <;> ring
  · intro an bn n k
    fin_cases k <;> simp [kMasterRHS, binom4, binom4Deriv, gateODE, Nat.choose] <;> ring
  · intro am bm ah bh m h ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [naMasterRHS, binom31, binom31DerivM, binom31DerivH, gateODE, Nat.choose] <;> ring
  · intro an bn p hsum
    simp [Fin.sum_univ_five] at hsum
    simp [kMasterRHS, gateODE, kMeanOpen, Fin.sum_univ_five]
    linear_combination an * hsum
  · intro am bm ah bh q hsum
    simp [Fin.sum_univ_four, Fin.sum_univ_two] at hsum
    refine ⟨?_, ?_⟩
    · simp [naMasterRHS, gateODE, naMeanM, Fin.sum_univ_four, Fin.sum_univ_two]
      linear_combination am * hsum
    · simp [naMasterRHS, gateODE, naMeanH, Fin.sum_univ_four]
      linear_combination ah * hsum
  · intro gbar rho A1 A2 po hgbar hrho hA1 hA12 hpo0 hpo1
    unfold channelConductanceVar
    have hnum : 0 < gbar ^ 2 * po * (1 - po) := by
      have : 0 < 1 - po := sub_pos.mpr hpo1; positivity
    refine ⟨div_pos hnum (mul_pos hrho hA1), ?_, ?_⟩
    · exact div_lt_div_of_pos_left hnum (mul_pos hrho hA1) (mul_lt_mul_of_pos_left hA12 hrho)
    · field_simp [ne_of_gt hrho, ne_of_gt hA1]

/-! ## Theorem 3: Chow-White / Gillespie propensities, waiting times & Sec. 2.3 errata -/

private lemma cumPropensity_zero {M : ℕ} (psi : Fin M → ℝ) : cumPropensity psi 0 = 0 := by
  unfold cumPropensity
  simp

private lemma cumPropensity_succ {M : ℕ} (psi : Fin M → ℝ) (k : ℕ) (hk : k < M) :
    cumPropensity psi (k + 1) = cumPropensity psi k + psi ⟨k, hk⟩ := by
  unfold cumPropensity
  have hsplit : ∀ z : Fin M,
      (if z.val < k + 1 then psi z else 0) =
        (if z.val < k then psi z else 0) + (if z = ⟨k, hk⟩ then psi z else 0) := by
    intro z
    by_cases hlt : z.val < k
    · have hne : z ≠ ⟨k, hk⟩ := by intro heq; subst heq; exact lt_irrefl _ hlt
      have hlt1 : z.val < k + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1, hne]
    · by_cases heq : z.val = k
      · have hz : z = ⟨k, hk⟩ := Fin.ext heq
        simp [hz]
      · have hne : z ≠ ⟨k, hk⟩ := by intro h; exact heq (congrArg Fin.val h)
        have hnot1 : ¬ z.val < k + 1 := by omega
        simp [hlt, hnot1, hne]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma cumPropensity_eq_sum {M : ℕ} (psi : Fin M → ℝ) :
    cumPropensity psi M = ∑ z : Fin M, psi z := by
  unfold cumPropensity
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [z.isLt]

private lemma cumPropensity_mono {M : ℕ} (psi : Fin M → ℝ) (hnonneg : ∀ z, 0 ≤ psi z)
    {j k : ℕ} (hjk : j ≤ k) : cumPropensity psi j ≤ cumPropensity psi k := by
  unfold cumPropensity
  refine Finset.sum_le_sum fun z _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · exact hnonneg z
  · exact le_rfl

theorem solution_gillespie_algorithm_propensity_and_timestep_errata :
    StatementGillespieAlgorithmPropensityAndTimeStepErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro am bm ah bh an bn Nna Nk
    unfold totalEscapeLambda
    rw [Fin.sum_univ_four, Fin.sum_univ_five]
    simp only [Fin.sum_univ_two, naEscapeRate, kEscapeRate]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, transitionPropensities,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    simp
    ring
  · intro am bm ah bh an bn ham hbm hah hbh han hbn
    dsimp only
    have hm_sum : 0 < am + bm := by linarith
    have hh_sum : 0 < ah + bh := by linarith
    have hn_sum : 0 < an + bn := by linarith
    refine ⟨?_, ?_⟩
    · simp only [Fin.sum_univ_four, Fin.sum_univ_two, binom31, naEscapeRate, gateInf,
        Nat.choose, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      field_simp [ne_of_gt hm_sum, ne_of_gt hh_sum]
      ring
    · simp only [Fin.sum_univ_five, binom4, kEscapeRate, gateInf,
        Nat.choose, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      field_simp [ne_of_gt hn_sum]
      ring
  · intro M psi dt _ hlam hdt
    dsimp only
    refine ⟨?_, ?_⟩
    · intro mu
      rw [← Finset.sum_mul, mul_div_mul_right _ _ (ne_of_gt hdt)]
    · rw [← Finset.sum_div, div_self (ne_of_gt hlam)]
  · intro lam t0 r1 hlam hr1_pos hr1_le1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      unfold expLifetimePDF
      have hlin : HasDerivAt (fun s => -lam * (s - t0)) (-lam) t := by
        simpa [mul_one] using ((hasDerivAt_id t).sub_const t0).const_mul (-lam)
      have hneg := hlin.exp.neg
      refine hneg.congr_deriv ?_
      ring
    · have hlin : Filter.Tendsto (fun T => -lam * (T - t0)) Filter.atTop Filter.atBot := by
        have hsub : Filter.Tendsto (fun T => T - t0) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (-t0) Filter.tendsto_id
        exact Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) hsub
      have hexp0 : Filter.Tendsto (fun T => Real.exp (-lam * (T - t0))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp hlin
      simpa using tendsto_const_nhds.sub hexp0
    · unfold gillespieWaitTime
      have h1le : 1 ≤ r1⁻¹ := one_le_inv₀ hr1_pos |>.mpr hr1_le1
      exact div_nonneg (Real.log_nonneg h1le) (le_of_lt hlam)
    · unfold gillespieWaitTime
      have hrew : -lam * (t0 + Real.log r1⁻¹ / lam - t0) = Real.log r1 := by
        rw [add_sub_cancel_left, Real.log_inv]
        field_simp [ne_of_gt hlam]
      rw [hrew, Real.exp_log hr1_pos]
    · unfold gillespieDtPrinted; ring
    · unfold gillespieDtPrinted gillespieWaitTime
      rw [sub_lt_zero, div_lt_iff₀ hlam, Real.log_inv, neg_lt]
      constructor
      · intro h
        have h' : -lam * t0 < Real.log r1 := by linarith
        have := Real.exp_lt_exp.mpr h'
        rwa [Real.exp_log hr1_pos] at this
      · intro h
        have := Real.log_lt_log (Real.exp_pos _) h
        rw [Real.log_exp] at this
        linarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold gillespieWaitTime
      rw [← Real.exp_neg, neg_neg, Real.log_exp]
    · unfold gillespieDtPrinted gillespieWaitTime
      rw [← Real.exp_neg, neg_neg, Real.log_exp]; norm_num
    · unfold gillespieDtPrinted gillespieWaitTime
      rw [← Real.exp_neg, neg_neg, Real.log_exp]; norm_num
    · intro lam B hlam
      set c := max B 0 + 1
      have hc_pos : 0 < c := by positivity
      refine ⟨Real.exp (-(lam * c)), Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith), ?_⟩
      unfold gillespieWaitTime
      rw [← Real.exp_neg, neg_neg, Real.log_exp, mul_div_cancel_left₀ _ (ne_of_gt hlam)]
      dsimp only [c]
      linarith [le_max_left B 0]
  · intro M psi r2 hnonneg hr2_pos hr2_le
    have hM_pos : 0 < M := by
      by_contra h0
      have hMeq : M = 0 := by omega
      subst hMeq
      simp at hr2_le
      linarith
    set S := Finset.univ.filter (fun k : Fin M => r2 ≤ cumPropensity psi (k.val + 1))
    have hne : S.Nonempty := by
      refine ⟨⟨M - 1, Nat.sub_lt hM_pos one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
      rw [hM1, cumPropensity_eq_sum]
      exact hr2_le
    set mu := S.min' hne
    have hmu_mem : mu ∈ S := Finset.min'_mem S hne
    have hmu_le : r2 ≤ cumPropensity psi (mu.val + 1) := (Finset.mem_filter.mp hmu_mem).2
    have hmu_lt : cumPropensity psi mu.val < r2 := by
      cases hval : mu.val with
      | zero => rw [cumPropensity_zero]; exact hr2_pos
      | succ k =>
        have hk_lt : k < M := by omega
        have hlt_mu : (⟨k, hk_lt⟩ : Fin M) < mu := by
          show k < mu.val; omega
        have hnot_mem : (⟨k, hk_lt⟩ : Fin M) ∉ S := fun hm =>
          not_le_of_gt hlt_mu (Finset.min'_le S _ hm)
        have hnot_le : ¬ r2 ≤ cumPropensity psi (k + 1) := fun hle =>
          hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        exact lt_of_not_ge hnot_le
    have hmu_pos : 0 < psi mu := by
      have hstep := cumPropensity_succ psi mu.val mu.isLt
      have hfin : (⟨mu.val, mu.isLt⟩ : Fin M) = mu := Fin.eta mu _
      rw [hfin] at hstep
      linarith
    refine ⟨mu, ⟨hmu_lt, hmu_le, hmu_pos⟩, ?_⟩
    intro nu ⟨hnu_lt, hnu_le, _⟩
    by_contra hne_mu
    rcases lt_or_gt_of_ne (fun h => hne_mu (Fin.ext h)) with hlt | hgt
    · have hle_cum : cumPropensity psi (nu.val + 1) ≤ cumPropensity psi mu.val :=
        cumPropensity_mono psi hnonneg hlt
      linarith
    · have hle_cum : cumPropensity psi (mu.val + 1) ≤ cumPropensity psi nu.val :=
        cumPropensity_mono psi hnonneg hgt
      linarith
  · dsimp only
    refine ⟨by norm_num, rfl, ?_⟩
    intro r2 hr2_pos hr2_le
    simp only [cumPropensity, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hr2_le ⊢
    norm_num at hr2_le ⊢
    exact ⟨hr2_pos, hr2_le⟩
  · intro Cm gtot Vinf V0 t0 t hCm hgtot ht0
    refine ⟨?_, ?_, ?_⟩
    · unfold affineVoltageSol
      have hlin : HasDerivAt (fun s => -(gtot / Cm) * (s - t0)) (-(gtot / Cm)) t := by
        simpa [mul_one] using ((hasDerivAt_id t).sub_const t0).const_mul (-(gtot / Cm))
      have hsol := (hlin.exp.const_mul (V0 - Vinf)).const_add Vinf
      refine hsol.congr_deriv ?_
      ring
    · unfold affineVoltageSol
      have he_pos : 0 < Real.exp (-(gtot / Cm) * (t - t0)) := Real.exp_pos _
      have he_le1 : Real.exp (-(gtot / Cm) * (t - t0)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (gtot / Cm) * (t - t0) := mul_nonneg (le_of_lt (div_pos hgtot hCm)) (sub_nonneg.mpr ht0)
        linarith
      nlinarith [min_le_left V0 Vinf, min_le_right V0 Vinf]
    · unfold affineVoltageSol
      have he_pos : 0 < Real.exp (-(gtot / Cm) * (t - t0)) := Real.exp_pos _
      have he_le1 : Real.exp (-(gtot / Cm) * (t - t0)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ (gtot / Cm) * (t - t0) := mul_nonneg (le_of_lt (div_pos hgtot hCm)) (sub_nonneg.mpr ht0)
        linarith
      nlinarith [le_max_left V0 Vinf, le_max_right V0 Vinf]
  · norm_num

/-! ## Theorem 4: Type-I HH rate positivity, bifurcation & blocked-`K+` subthreshold analysis -/

private lemma phiGate_pos (x : ℝ) : 0 < phiGate x := by
  unfold phiGate
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have h1 : 1 < Real.exp (-x) := Real.one_lt_exp_iff.mpr (by linarith)
      exact div_pos_of_neg_of_neg hlt (by linarith)
    · have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact div_pos hgt (by linarith)

private lemma phiGate_hasDerivAt_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt phiGate ((1 - (1 + x) * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2) x := by
  have hden_ne : 1 - Real.exp (-x) ≠ 0 := by
    intro h0
    have heq : Real.exp (-x) = Real.exp 0 := by rw [Real.exp_zero]; linarith
    have : -x = 0 := Real.exp_injective heq
    exact hx (by linarith)
  have hg : HasDerivAt (fun t => t / (1 - Real.exp (-t)))
      ((1 - (1 + x) * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2) x := by
    have hnum : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hden : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have h1 := (hasDerivAt_id x).neg.exp.const_sub 1
      simpa using h1
    have hq := hnum.div hden hden_ne
    refine hq.congr_deriv ?_
    ring
  have hev : (fun t => t / (1 - Real.exp (-t))) =ᶠ[nhds x] phiGate := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    simp [phiGate, ht]
  exact hg.congr_of_eventuallyEq hev.symm

private lemma phiGate_tendsto_zero : Filter.Tendsto phiGate (nhds 0) (nhds 1) := by
  have hd : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hinv : Filter.Tendsto (fun t : ℝ => t / (1 - Real.exp (-t)))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h1 := hsl.inv₀ one_ne_zero
    simp only [inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp only [zero_add, neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul]
    rw [mul_inv, inv_inv, div_eq_mul_inv]
  have hphi_within : Filter.Tendsto phiGate (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    simp [phiGate, ht0]
  have hphi0 : phiGate 0 = 1 := by simp [phiGate]
  have hcw : ContinuousWithinAt phiGate {(0 : ℝ)}ᶜ 0 := by
    rw [ContinuousWithinAt, hphi0]
    exact hphi_within
  have hca : ContinuousAt phiGate 0 := continuousWithinAt_compl_self.mp hcw
  simpa [hphi0] using hca.tendsto

private lemma phiGate_deriv_pos {x : ℝ} (hx : x ≠ 0) :
    0 < (1 - (1 + x) * Real.exp (-x)) / (1 - Real.exp (-x)) ^ 2 := by
  have hden_ne : 1 - Real.exp (-x) ≠ 0 := by
    intro h0
    have : -x = 0 := Real.exp_injective (by rw [Real.exp_zero]; linarith)
    exact hx (by linarith)
  have hnum : 0 < 1 - (1 + x) * Real.exp (-x) := by
    have hlt := Real.add_one_lt_exp hx
    have hepos : 0 < Real.exp (-x) := Real.exp_pos (-x)
    have hprod : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  exact div_pos hnum (sq_pos_of_ne_zero hden_ne)

private lemma phiGate_strictMono : StrictMono phiGate := by
  have hpos_mono : StrictMonoOn phiGate (Set.Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
    · intro x hx
      exact (phiGate_hasDerivAt_ne_zero (ne_of_gt hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : 0 < x := by simpa [interior_Ioi] using hx
      rw [(phiGate_hasDerivAt_ne_zero (ne_of_gt hx')).deriv]
      exact phiGate_deriv_pos (ne_of_gt hx')
  have hneg_mono : StrictMonoOn phiGate (Set.Iio 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iio 0) ?_ ?_
    · intro x hx
      exact (phiGate_hasDerivAt_ne_zero (ne_of_lt hx)).continuousAt.continuousWithinAt
    · intro x hx
      have hx' : x < 0 := by simpa [interior_Iio] using hx
      rw [(phiGate_hasDerivAt_ne_zero (ne_of_lt hx')).deriv]
      exact phiGate_deriv_pos (ne_of_lt hx')
  have hgt0 : ∀ x : ℝ, 0 < x → 1 < phiGate x := by
    intro x hx
    simp only [phiGate, ne_of_gt hx, ↓reduceIte]
    have hden_pos : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    have hlt := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_gt hx))
    rw [one_lt_div hden_pos]
    linarith
  have hlt0 : ∀ x : ℝ, x < 0 → phiGate x < 1 := by
    intro x hx
    simp only [phiGate, ne_of_lt hx, ↓reduceIte]
    have hden_neg : 1 - Real.exp (-x) < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr (by linarith))
    have hlt := Real.add_one_lt_exp (neg_ne_zero.mpr (ne_of_lt hx))
    rw [div_lt_one_of_neg hden_neg]
    linarith
  have h0 : phiGate 0 = 1 := by simp [phiGate]
  intro a b hab
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · exact hneg_mono ha hb hab
    · rw [hb, h0]; exact hlt0 a ha
    · exact lt_trans (hlt0 a ha) (hgt0 b hb)
  · rw [ha, h0]; exact hgt0 b (by linarith)
  · exact hpos_mono ha (lt_trans ha hab) hab

private lemma gateInf_strictMono {f g : ℝ → ℝ}
    (hfpos : ∀ x, 0 < f x) (hgpos : ∀ x, 0 < g x)
    (hf : StrictMono f) (hg : StrictAnti g) :
    StrictMono (fun x => gateInf (f x) (g x)) := by
  intro a b hab
  unfold gateInf
  rw [div_lt_div_iff₀ (add_pos (hfpos a) (hgpos a)) (add_pos (hfpos b) (hgpos b))]
  have h1 : f a < f b := hf hab
  have h2 : g b < g a := hg hab
  nlinarith [hfpos a, hgpos b]

private lemma gateInf_strictAnti {f g : ℝ → ℝ}
    (hfpos : ∀ x, 0 < f x) (hgpos : ∀ x, 0 < g x)
    (hf : StrictAnti f) (hg : StrictMono g) :
    StrictAnti (fun x => gateInf (f x) (g x)) := by
  intro a b hab
  unfold gateInf
  rw [div_lt_div_iff₀ (add_pos (hfpos b) (hgpos b)) (add_pos (hfpos a) (hgpos a))]
  have h1 : f b < f a := hf hab
  have h2 : g a < g b := hg hab
  nlinarith [hfpos b, hgpos a]

private lemma exp_gt_of_pow {x a : ℝ} (q : ℕ)
    (h : a ^ q < Real.exp ((q : ℝ) * x)) : a < Real.exp x := by
  by_contra hle
  push Not at hle
  have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos x)) hle q
  rw [← Real.exp_nat_mul] at hpow
  linarith

private lemma exp_lt_of_pow {x b : ℝ} (q : ℕ) (hb : 0 ≤ b)
    (h : Real.exp ((q : ℝ) * x) < b ^ q) : Real.exp x < b := by
  by_contra hle
  push Not at hle
  have hpow := pow_le_pow_left₀ hb hle q
  rw [← Real.exp_nat_mul] at hpow
  linarith

private lemma exp_nat_gt (k : ℕ) : (271828 / 100000 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have he : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (271828 / 100000 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) he k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma exp_nat_lt (k : ℕ) : Real.exp (k : ℝ) ≤ (271829 / 100000 : ℝ) ^ k := by
  have he : Real.exp 1 ≤ (271829 / 100000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (271829 / 100000 : ℝ) ^ k := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he k

private lemma alphaN_pos (V : ℝ) : 0 < alphaN V := mul_pos (by norm_num) (phiGate_pos _)
private lemma betaN_pos (V : ℝ) : 0 < betaN V := mul_pos (by norm_num) (Real.exp_pos _)
private lemma alphaM_pos (V : ℝ) : 0 < alphaM V := mul_pos (by norm_num) (phiGate_pos _)
private lemma betaM_pos (V : ℝ) : 0 < betaM V := mul_pos (by norm_num) (phiGate_pos _)
private lemma alphaH_pos (V : ℝ) : 0 < alphaH V := mul_pos (by norm_num) (Real.exp_pos _)
private lemma betaH_pos (V : ℝ) : 0 < betaH V := div_pos (by norm_num) (by linarith [Real.exp_pos (-((V + 25) / 5))])

private lemma nInf_bounds (V : ℝ) : 0 < nInf V ∧ nInf V < 1 := by
  unfold nInf gateInf
  have ha := alphaN_pos V; have hb := betaN_pos V
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

private lemma mInf_bounds (V : ℝ) : 0 < mInf V ∧ mInf V < 1 := by
  unfold mInf gateInf
  have ha := alphaM_pos V; have hb := betaM_pos V
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

private lemma hInf_bounds (V : ℝ) : 0 < hInf V ∧ hInf V < 1 := by
  unfold hInf gateInf
  have ha := alphaH_pos V; have hb := betaH_pos V
  exact ⟨div_pos ha (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr (by linarith)⟩

private lemma nInf_strictMono : StrictMono nInf := by
  refine gateInf_strictMono alphaN_pos betaN_pos ?_ ?_
  · intro a b hab
    unfold alphaN
    exact mul_lt_mul_of_pos_left (phiGate_strictMono (by linarith)) (by norm_num)
  · intro a b hab
    unfold betaN
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)

private lemma mInf_strictMono : StrictMono mInf := by
  refine gateInf_strictMono alphaM_pos betaM_pos ?_ ?_
  · intro a b hab
    unfold alphaM
    exact mul_lt_mul_of_pos_left (phiGate_strictMono (by linarith)) (by norm_num)
  · intro a b hab
    unfold betaM
    exact mul_lt_mul_of_pos_left (phiGate_strictMono (by linarith)) (by norm_num)

private lemma hInf_strictAnti : StrictAnti hInf := by
  refine gateInf_strictAnti alphaH_pos betaH_pos ?_ ?_
  · intro a b hab
    unfold alphaH
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
  · intro a b hab
    unfold betaH
    have hpos : 0 < Real.exp (-((b + 25) / 5)) + 1 := by linarith [Real.exp_pos (-((b + 25) / 5))]
    have hlt : Real.exp (-((b + 25) / 5)) + 1 < Real.exp (-((a + 25) / 5)) + 1 := by
      linarith [Real.exp_lt_exp.mpr (show -((b + 25) / 5) < -((a + 25) / 5) by linarith)]
    exact div_lt_div_of_pos_left (by norm_num) hpos hlt

private lemma nInf_minus59_lt : nInf (-59) < 95 / 1000 := by
  have hexp1 : (604 / 100 : ℝ) < Real.exp (9 / 5 : ℝ) := by
    refine exp_gt_of_pow 5 ?_
    have h9 : ((5 : ℕ) : ℝ) * (9 / 5 : ℝ) = ((9 : ℕ) : ℝ) := by norm_num
    rw [h9]
    have hge := exp_nat_gt 9
    norm_num at hge ⊢; linarith
  have han : alphaN (-59) < 575 / 10000 := by
    unfold alphaN phiGate
    have hne : ((-59 : ℝ) + 50) / 5 ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(((-59 : ℝ) + 50) / 5) = 9 / 5 := by norm_num
    rw [hrew]
    have hden_neg : 1 - Real.exp (9 / 5 : ℝ) < 0 := by linarith
    have hpos : 0 < Real.exp (9 / 5 : ℝ) - 1 := by linarith
    have hsimp : (4 / 25 : ℝ) * (((-59 : ℝ) + 50) / 5 / (1 - Real.exp (9 / 5 : ℝ))) =
        (36 / 125 : ℝ) / (Real.exp (9 / 5 : ℝ) - 1) := by
      field_simp [ne_of_lt hden_neg, ne_of_gt hpos]; ring
    rw [hsimp, div_lt_iff₀ hpos]
    linarith
  have hbn : (55 / 100 : ℝ) < betaN (-59) := by
    unfold betaN
    have hrew : -(((-59 : ℝ) + 55) / 40) = 1 / 10 := by norm_num
    rw [hrew]
    have h1 : (11 / 10 : ℝ) < Real.exp (1 / 10 : ℝ) := by
      have := Real.add_one_lt_exp (show (1 / 10 : ℝ) ≠ 0 by norm_num)
      linarith
    linarith
  unfold nInf gateInf
  have hden : 0 < alphaN (-59) + betaN (-59) := add_pos (alphaN_pos _) (betaN_pos _)
  rw [div_lt_iff₀ hden]
  linarith

private lemma steadyOutwardFull_minus64_neg : steadyOutwardFull (-64) < 0 := by
  unfold steadyOutwardFull currNa currK currL hhGNa hhGK hhGL hhENa hhEK hhEL
  have hna : 0 < 50 * mInf (-64) ^ 3 * hInf (-64) * (50 - (-64)) := by
    have hm := (mInf_bounds (-64)).1; have hh := (hInf_bounds (-64)).1; positivity
  have hn_lt : nInf (-64) < 95 / 1000 :=
    lt_trans (nInf_strictMono (by norm_num : (-64 : ℝ) < -59)) nInf_minus59_lt
  have hn_pos : 0 < nInf (-64) := (nInf_bounds (-64)).1
  have hn4 : nInf (-64) ^ 4 < (95 / 1000 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hn_lt (le_of_lt hn_pos) (by norm_num)
  nlinarith

private lemma steadyOutwardFull_minus63_pos : 0 < steadyOutwardFull (-63) := by
  have hexp1 : (15 : ℝ) < Real.exp (11 / 4 : ℝ) := by
    refine exp_gt_of_pow 4 ?_
    have h11 : ((4 : ℕ) : ℝ) * (11 / 4 : ℝ) = ((11 : ℕ) : ℝ) := by norm_num
    rw [h11]
    have hge := exp_nat_gt 11
    norm_num at hge ⊢; linarith
  have ham : alphaM (-63) < 26 / 100 := by
    unfold alphaM phiGate
    have hne : ((-63 : ℝ) + 52) / 4 ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(((-63 : ℝ) + 52) / 4) = 11 / 4 := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp (11 / 4 : ℝ) - 1 := by linarith
    have hsimp : (32 / 25 : ℝ) * (((-63 : ℝ) + 52) / 4 / (1 - Real.exp (11 / 4 : ℝ))) =
        (88 / 25 : ℝ) / (Real.exp (11 / 4 : ℝ) - 1) := by
      field_simp [ne_of_gt hpos, show (1 - Real.exp (11 / 4 : ℝ)) ≠ 0 by linarith]; ring
    rw [hsimp, div_lt_iff₀ hpos]; linarith
  have hbm : (106 / 10 : ℝ) < betaM (-63) := by
    unfold betaM phiGate
    have hne : -(((-63 : ℝ) + 25) / 5) ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(-(((-63 : ℝ) + 25) / 5)) = -(38 / 5 : ℝ) := by norm_num
    rw [hrew]
    have hden_pos : 0 < 1 - Real.exp (-(38 / 5 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hden_lt1 : 1 - Real.exp (-(38 / 5 : ℝ)) < 1 := sub_lt_self 1 (Real.exp_pos _)
    have hsimp : (7 / 5 : ℝ) * (-(((-63 : ℝ) + 25) / 5) / (1 - Real.exp (-(38 / 5 : ℝ)))) =
        (266 / 25 : ℝ) / (1 - Real.exp (-(38 / 5 : ℝ))) := by
      field_simp [ne_of_gt hden_pos]; ring
    rw [hsimp, lt_div_iff₀ hden_pos]; linarith
  have hm_lt : mInf (-63) < 25 / 1000 := by
    unfold mInf gateInf
    have hden : 0 < alphaM (-63) + betaM (-63) := add_pos (alphaM_pos _) (betaM_pos _)
    rw [div_lt_iff₀ hden]; linarith
  unfold steadyOutwardFull currNa currK currL hhGNa hhGK hhGL hhENa hhEK hhEL
  have hm_pos : 0 < mInf (-63) := (mInf_bounds (-63)).1
  have hm3 : mInf (-63) ^ 3 < (25 / 1000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hm_lt (le_of_lt hm_pos) (by norm_num)
  have hh_lt1 : hInf (-63) < 1 := (hInf_bounds (-63)).2
  have hh_pos : 0 < hInf (-63) := (hInf_bounds (-63)).1
  have hk_neg : 10 * nInf (-63) ^ 4 * (-95 - -63) < 0 := by
    have hn := (nInf_bounds (-63)).1; nlinarith [pow_pos hn 4]
  have hna_lt : 50 * mInf (-63) ^ 3 * hInf (-63) * (50 - -63) < 1 / 10 := by
    have h1 : 50 * mInf (-63) ^ 3 * hInf (-63) * 113 < 50 * (25 / 1000 : ℝ) ^ 3 * 1 * 113 := by
      nlinarith [pow_pos hm_pos 3]
    norm_num at h1 ⊢; linarith
  linarith

private lemma steadyOutwardFull_minus60_gt : (35 / 100 : ℝ) < steadyOutwardFull (-60) := by
  have he2_gt : (7389 / 1000 : ℝ) < Real.exp (2 : ℝ) := by
    have hge := exp_nat_gt 2; norm_num at hge ⊢; linarith
  have he2_lt : Real.exp (2 : ℝ) < 7390 / 1000 := by
    have hle := exp_nat_lt 2; norm_num at hle ⊢; linarith
  have he7_gt : (1096 : ℝ) < Real.exp (7 : ℝ) := by
    have hge := exp_nat_gt 7; norm_num at hge ⊢; linarith
  have he7_lt : Real.exp (7 : ℝ) < 1097 := by
    have hle := exp_nat_lt 7; norm_num at hle ⊢; linarith
  have he_m7_gt : (1 / 1097 : ℝ) < Real.exp (-7 : ℝ) := by
    rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 7)).mpr he7_lt
  have he_m7_lt : Real.exp (-7 : ℝ) < 1 / 1096 := by
    rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (Real.exp_pos 7) (by norm_num)).mpr he7_gt
  have he23_lt : Real.exp (2 / 3 : ℝ) < 195 / 100 := by
    refine exp_lt_of_pow 3 (by norm_num) ?_
    have h2 : ((3 : ℕ) : ℝ) * (2 / 3 : ℝ) = (2 : ℝ) := by norm_num
    rw [h2]; linarith
  have he18_lt : Real.exp (1 / 8 : ℝ) < 114 / 100 := by
    refine exp_lt_of_pow 8 (by norm_num) ?_
    have h1 : ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
    rw [h1]; have hle := exp_nat_lt 1; norm_num at hle ⊢; linarith
  have ham : alphaM (-60) < 4007 / 10000 := by
    unfold alphaM phiGate
    have hne : ((-60 : ℝ) + 52) / 4 ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(((-60 : ℝ) + 52) / 4) = 2 := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp 2 - 1 := by linarith
    have hsimp : (32 / 25 : ℝ) * (((-60 : ℝ) + 52) / 4 / (1 - Real.exp 2)) =
        (64 / 25 : ℝ) / (Real.exp 2 - 1) := by
      field_simp [ne_of_gt hpos, show (1 - Real.exp 2) ≠ 0 by linarith]; ring
    rw [hsimp, div_lt_iff₀ hpos]; linarith
  have hbm : (9808 / 1000 : ℝ) < betaM (-60) := by
    unfold betaM phiGate
    have hne : -(((-60 : ℝ) + 25) / 5) ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(-(((-60 : ℝ) + 25) / 5)) = -7 := by norm_num
    rw [hrew]
    have hden_pos : 0 < 1 - Real.exp (-7 : ℝ) := by linarith
    have hsimp : (7 / 5 : ℝ) * (-(((-60 : ℝ) + 25) / 5) / (1 - Real.exp (-7 : ℝ))) =
        (49 / 5 : ℝ) / (1 - Real.exp (-7 : ℝ)) := by
      field_simp [ne_of_gt hden_pos]; ring
    rw [hsimp, lt_div_iff₀ hden_pos]; linarith
  have hm_lt : mInf (-60) < 393 / 10000 := by
    unfold mInf gateInf
    have hden : 0 < alphaM (-60) + betaM (-60) := add_pos (alphaM_pos _) (betaM_pos _)
    rw [div_lt_iff₀ hden]; linarith
  have hah : alphaH (-60) < 25 / 100 := by
    unfold alphaH
    have hrew : -(((-60 : ℝ) + 48) / 18) = 2 / 3 := by norm_num
    rw [hrew]; linarith
  have hbh : (36 / 10000 : ℝ) < betaH (-60) := by
    unfold betaH
    have hrew : -(((-60 : ℝ) + 25) / 5) = 7 := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp 7 + 1 := by linarith
    rw [lt_div_iff₀ hpos]; linarith
  have hh_lt : hInf (-60) < 987 / 1000 := by
    unfold hInf gateInf
    have hden : 0 < alphaH (-60) + betaH (-60) := add_pos (alphaH_pos _) (betaH_pos _)
    rw [div_lt_iff₀ hden]; linarith
  have han : (50 / 1000 : ℝ) < alphaN (-60) := by
    unfold alphaN phiGate
    have hne : ((-60 : ℝ) + 50) / 5 ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(((-60 : ℝ) + 50) / 5) = 2 := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp 2 - 1 := by linarith
    have hsimp : (4 / 25 : ℝ) * (((-60 : ℝ) + 50) / 5 / (1 - Real.exp 2)) =
        (8 / 25 : ℝ) / (Real.exp 2 - 1) := by
      field_simp [ne_of_gt hpos, show (1 - Real.exp 2) ≠ 0 by linarith]; ring
    rw [hsimp, lt_div_iff₀ hpos]; linarith
  have hbn : betaN (-60) < 57 / 100 := by
    unfold betaN
    have hrew : -(((-60 : ℝ) + 55) / 40) = 1 / 8 := by norm_num
    rw [hrew]; linarith
  have hn_gt : (80 / 1000 : ℝ) < nInf (-60) := by
    unfold nInf gateInf
    have hden : 0 < alphaN (-60) + betaN (-60) := add_pos (alphaN_pos _) (betaN_pos _)
    rw [lt_div_iff₀ hden]; linarith
  unfold steadyOutwardFull currNa currK currL hhGNa hhGK hhGL hhENa hhEK hhEL
  have hm_pos : 0 < mInf (-60) := (mInf_bounds (-60)).1
  have hh_pos : 0 < hInf (-60) := (hInf_bounds (-60)).1
  have hm3 : mInf (-60) ^ 3 < (393 / 10000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hm_lt (le_of_lt hm_pos) (by norm_num)
  have hn4 : (80 / 1000 : ℝ) ^ 4 < nInf (-60) ^ 4 :=
    pow_lt_pow_left₀ hn_gt (by norm_num) (by norm_num)
  have hna_lt : 50 * mInf (-60) ^ 3 * hInf (-60) * (50 - -60) < 330 / 1000 := by
    have h1 : 50 * mInf (-60) ^ 3 * hInf (-60) * 110 <
        50 * (393 / 10000 : ℝ) ^ 3 * (987 / 1000) * 110 := by
      have hm3_pos : 0 < mInf (-60) ^ 3 := pow_pos hm_pos 3
      have hprod : mInf (-60) ^ 3 * hInf (-60) < (393 / 10000 : ℝ) ^ 3 * (987 / 1000) :=
        mul_lt_mul hm3 (le_of_lt hh_lt) hh_pos (by norm_num)
      linarith
    norm_num at h1 ⊢; linarith
  have hk_lt : 10 * nInf (-60) ^ 4 * (-95 - -60) < -(14 / 1000 : ℝ) := by
    norm_num at hn4 ⊢; linarith
  norm_num at hna_lt hk_lt ⊢
  linarith

private lemma steadyOutwardFull_minus59_pos : 0 < steadyOutwardFull (-59) := by
  have hexp1 : (57 / 10 : ℝ) < Real.exp (7 / 4 : ℝ) := by
    refine exp_gt_of_pow 4 ?_
    have h7 : ((4 : ℕ) : ℝ) * (7 / 4 : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
    rw [h7]
    have hge := exp_nat_gt 7; norm_num at hge ⊢; linarith
  have ham : alphaM (-59) < 48 / 100 := by
    unfold alphaM phiGate
    have hne : ((-59 : ℝ) + 52) / 4 ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(((-59 : ℝ) + 52) / 4) = 7 / 4 := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp (7 / 4 : ℝ) - 1 := by linarith
    have hsimp : (32 / 25 : ℝ) * (((-59 : ℝ) + 52) / 4 / (1 - Real.exp (7 / 4 : ℝ))) =
        (56 / 25 : ℝ) / (Real.exp (7 / 4 : ℝ) - 1) := by
      field_simp [ne_of_gt hpos, show (1 - Real.exp (7 / 4 : ℝ)) ≠ 0 by linarith]; ring
    rw [hsimp, div_lt_iff₀ hpos]; linarith
  have hbm : (95 / 10 : ℝ) < betaM (-59) := by
    unfold betaM phiGate
    have hne : -(((-59 : ℝ) + 25) / 5) ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(-(((-59 : ℝ) + 25) / 5)) = -(34 / 5 : ℝ) := by norm_num
    rw [hrew]
    have hden_pos : 0 < 1 - Real.exp (-(34 / 5 : ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hden_lt1 : 1 - Real.exp (-(34 / 5 : ℝ)) < 1 := sub_lt_self 1 (Real.exp_pos _)
    have hsimp : (7 / 5 : ℝ) * (-(((-59 : ℝ) + 25) / 5) / (1 - Real.exp (-(34 / 5 : ℝ)))) =
        (238 / 25 : ℝ) / (1 - Real.exp (-(34 / 5 : ℝ))) := by
      field_simp [ne_of_gt hden_pos]; ring
    rw [hsimp, lt_div_iff₀ hden_pos]; linarith
  have hm_lt : mInf (-59) < 52 / 1000 := by
    unfold mInf gateInf
    have hden : 0 < alphaM (-59) + betaM (-59) := add_pos (alphaM_pos _) (betaM_pos _)
    rw [div_lt_iff₀ hden]; linarith
  unfold steadyOutwardFull currNa currK currL hhGNa hhGK hhGL hhENa hhEK hhEL
  have hm_pos : 0 < mInf (-59) := (mInf_bounds (-59)).1
  have hm3 : mInf (-59) ^ 3 < (52 / 1000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hm_lt (le_of_lt hm_pos) (by norm_num)
  have hh_lt1 : hInf (-59) < 1 := (hInf_bounds (-59)).2
  have hh_pos : 0 < hInf (-59) := (hInf_bounds (-59)).1
  have hk_neg : 10 * nInf (-59) ^ 4 * (-95 - -59) < 0 := by
    have hn := (nInf_bounds (-59)).1; nlinarith [pow_pos hn 4]
  have hna_lt : 50 * mInf (-59) ^ 3 * hInf (-59) * (50 - -59) < 8 / 10 := by
    have h1 : 50 * mInf (-59) ^ 3 * hInf (-59) * 109 < 50 * (52 / 1000 : ℝ) ^ 3 * 1 * 109 := by
      nlinarith [pow_pos hm_pos 3]
    norm_num at h1 ⊢; linarith
  linarith

private lemma steadyOutwardFull_minus55_neg : steadyOutwardFull (-55) < 0 := by
  have he1_gt : (271 / 100 : ℝ) < Real.exp (1 : ℝ) := by linarith [Real.exp_one_gt_d9]
  have he6_gt : (400 : ℝ) < Real.exp (6 : ℝ) := by
    have hge := exp_nat_gt 6; norm_num at hge ⊢; linarith
  have he_m6_lt : Real.exp (-6 : ℝ) < 1 / 400 := by
    rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (Real.exp_pos 6) (by norm_num)).mpr he6_gt
  have he34_lt : Real.exp (3 / 4 : ℝ) < 22 / 10 := by
    refine exp_lt_of_pow 4 (by norm_num) ?_
    have h3 : ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h3]; have hle := exp_nat_lt 3; norm_num at hle ⊢; linarith
  have he718_gt : (13 / 10 : ℝ) < Real.exp (7 / 18 : ℝ) := by
    have := Real.add_one_lt_exp (show (7 / 18 : ℝ) ≠ 0 by norm_num); linarith
  have ham : (8 / 10 : ℝ) < alphaM (-55) := by
    unfold alphaM phiGate
    have hne : ((-55 : ℝ) + 52) / 4 ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(((-55 : ℝ) + 52) / 4) = 3 / 4 := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp (3 / 4 : ℝ) - 1 := by
      linarith [Real.one_lt_exp_iff.mpr (show (0 : ℝ) < 3 / 4 by norm_num)]
    have hsimp : (32 / 25 : ℝ) * (((-55 : ℝ) + 52) / 4 / (1 - Real.exp (3 / 4 : ℝ))) =
        (24 / 25 : ℝ) / (Real.exp (3 / 4 : ℝ) - 1) := by
      field_simp [ne_of_gt hpos, show (1 - Real.exp (3 / 4 : ℝ)) ≠ 0 by linarith]; ring
    rw [hsimp, lt_div_iff₀ hpos]; linarith
  have hbm : betaM (-55) < 85 / 10 := by
    unfold betaM phiGate
    have hne : -(((-55 : ℝ) + 25) / 5) ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(-(((-55 : ℝ) + 25) / 5)) = -6 := by norm_num
    rw [hrew]
    have hden_pos : 0 < 1 - Real.exp (-6 : ℝ) := by linarith
    have hsimp : (7 / 5 : ℝ) * (-(((-55 : ℝ) + 25) / 5) / (1 - Real.exp (-6 : ℝ))) =
        (42 / 5 : ℝ) / (1 - Real.exp (-6 : ℝ)) := by
      field_simp [ne_of_gt hden_pos]; ring
    rw [hsimp, div_lt_iff₀ hden_pos]; linarith
  have hm_gt : (85 / 1000 : ℝ) < mInf (-55) := by
    unfold mInf gateInf
    have hden : 0 < alphaM (-55) + betaM (-55) := add_pos (alphaM_pos _) (betaM_pos _)
    rw [lt_div_iff₀ hden]; linarith
  have hah : (16 / 100 : ℝ) < alphaH (-55) := by
    unfold alphaH
    have hrew : -(((-55 : ℝ) + 48) / 18) = 7 / 18 := by norm_num
    rw [hrew]; linarith
  have hbh : betaH (-55) < 1 / 100 := by
    unfold betaH
    have hrew : -(((-55 : ℝ) + 25) / 5) = 6 := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp 6 + 1 := by linarith
    rw [div_lt_iff₀ hpos]; linarith
  have hh_gt : (9 / 10 : ℝ) < hInf (-55) := by
    unfold hInf gateInf
    have hden : 0 < alphaH (-55) + betaH (-55) := add_pos (alphaH_pos _) (betaH_pos _)
    rw [lt_div_iff₀ hden]; linarith
  have han : alphaN (-55) < 1 / 10 := by
    unfold alphaN phiGate
    have hne : ((-55 : ℝ) + 50) / 5 ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(((-55 : ℝ) + 50) / 5) = 1 := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp 1 - 1 := by linarith
    have hsimp : (4 / 25 : ℝ) * (((-55 : ℝ) + 50) / 5 / (1 - Real.exp 1)) =
        (4 / 25 : ℝ) / (Real.exp 1 - 1) := by
      field_simp [ne_of_gt hpos, show (1 - Real.exp 1) ≠ 0 by linarith]; ring
    rw [hsimp, div_lt_iff₀ hpos]; linarith
  have hbn : betaN (-55) = 1 / 2 := by
    unfold betaN; norm_num
  have hn_lt : nInf (-55) < 2 / 10 := by
    unfold nInf gateInf
    have hden : 0 < alphaN (-55) + betaN (-55) := add_pos (alphaN_pos _) (betaN_pos _)
    rw [div_lt_iff₀ hden, hbn]; linarith
  unfold steadyOutwardFull currNa currK currL hhGNa hhGK hhGL hhENa hhEK hhEL
  have hm3 : (85 / 1000 : ℝ) ^ 3 < mInf (-55) ^ 3 :=
    pow_lt_pow_left₀ hm_gt (by norm_num) (by norm_num)
  have hn4 : nInf (-55) ^ 4 < (2 / 10 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hn_lt (le_of_lt (nInf_bounds (-55)).1) (by norm_num)
  have hna_gt : (28 / 10 : ℝ) < 50 * mInf (-55) ^ 3 * hInf (-55) * (50 - -55) := by
    have h1 : (85 / 1000 : ℝ) ^ 3 * (9 / 10) < mInf (-55) ^ 3 * hInf (-55) :=
      mul_lt_mul hm3 (le_of_lt hh_gt) (by norm_num) (le_of_lt (pow_pos (mInf_bounds (-55)).1 3))
    norm_num at h1 ⊢; linarith
  norm_num at hn4 hna_gt ⊢
  linarith

private lemma steadyOutwardBlockedK_minus10_neg : steadyOutwardBlockedK (-10) < 0 := by
  have he3_gt : (20 : ℝ) < Real.exp (3 : ℝ) := by
    have hge := exp_nat_gt 3; norm_num at hge ⊢; linarith
  have he3_lt : Real.exp (3 : ℝ) < 201 / 10 := by
    have hle := exp_nat_lt 3; norm_num at hle ⊢; linarith
  have he_m3_gt : (10 / 201 : ℝ) < Real.exp (-3 : ℝ) := by
    rw [Real.exp_neg, show (10 / 201 : ℝ) = (201 / 10)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 3)).mpr he3_lt
  have he199_lt : Real.exp (19 / 9 : ℝ) < 83 / 10 := by
    refine exp_lt_of_pow 9 (by norm_num) ?_
    have h19 : ((9 : ℕ) : ℝ) * (19 / 9 : ℝ) = ((19 : ℕ) : ℝ) := by norm_num
    rw [h19]; have hle := exp_nat_lt 19; norm_num at hle ⊢; linarith
  have he_m199_gt : (10 / 83 : ℝ) < Real.exp (-(19 / 9 : ℝ)) := by
    rw [Real.exp_neg, show (10 / 83 : ℝ) = (83 / 10)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mpr he199_lt
  have ham : (134 / 10 : ℝ) < alphaM (-10) := by
    unfold alphaM phiGate
    have hne : ((-10 : ℝ) + 52) / 4 ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hden_pos : 0 < 1 - Real.exp (-(((-10 : ℝ) + 52) / 4)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hden_lt1 : 1 - Real.exp (-(((-10 : ℝ) + 52) / 4)) < 1 :=
      sub_lt_self 1 (Real.exp_pos _)
    have hsimp : (32 / 25 : ℝ) * (((-10 : ℝ) + 52) / 4 / (1 - Real.exp (-(((-10 : ℝ) + 52) / 4)))) =
        (336 / 25 : ℝ) / (1 - Real.exp (-(((-10 : ℝ) + 52) / 4))) := by
      field_simp [ne_of_gt hden_pos]; ring
    rw [hsimp, lt_div_iff₀ hden_pos]; linarith
  have hbm : betaM (-10) < 23 / 100 := by
    unfold betaM phiGate
    have hne : -(((-10 : ℝ) + 25) / 5) ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hrew : -(-(((-10 : ℝ) + 25) / 5)) = 3 := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp 3 - 1 := by linarith
    have hsimp : (7 / 5 : ℝ) * (-(((-10 : ℝ) + 25) / 5) / (1 - Real.exp 3)) =
        (21 / 5 : ℝ) / (Real.exp 3 - 1) := by
      field_simp [ne_of_gt hpos, show (1 - Real.exp 3) ≠ 0 by linarith]; ring
    rw [hsimp, div_lt_iff₀ hpos]; linarith
  have hm_gt : (98 / 100 : ℝ) < mInf (-10) := by
    unfold mInf gateInf
    have hden : 0 < alphaM (-10) + betaM (-10) := add_pos (alphaM_pos _) (betaM_pos _)
    rw [lt_div_iff₀ hden]; linarith
  have hah : (15 / 1000 : ℝ) < alphaH (-10) := by
    unfold alphaH
    have hrew : -(((-10 : ℝ) + 48) / 18) = -(19 / 9 : ℝ) := by norm_num
    rw [hrew]; linarith
  have hbh : betaH (-10) < 382 / 100 := by
    unfold betaH
    have hrew : -(((-10 : ℝ) + 25) / 5) = -3 := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp (-3 : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hpos]; linarith
  have hh_gt : (39 / 10000 : ℝ) < hInf (-10) := by
    unfold hInf gateInf
    have hden : 0 < alphaH (-10) + betaH (-10) := add_pos (alphaH_pos _) (betaH_pos _)
    rw [lt_div_iff₀ hden]; linarith
  unfold steadyOutwardBlockedK currNa currL hhGNa hhGL hhENa hhEL
  have hm3 : (98 / 100 : ℝ) ^ 3 < mInf (-10) ^ 3 :=
    pow_lt_pow_left₀ hm_gt (by norm_num) (by norm_num)
  have hna_gt : (105 / 10 : ℝ) < 50 * mInf (-10) ^ 3 * hInf (-10) * (50 - -10) := by
    have h1 : (98 / 100 : ℝ) ^ 3 * (39 / 10000) < mInf (-10) ^ 3 * hInf (-10) :=
      mul_lt_mul hm3 (le_of_lt hh_gt) (by norm_num) (le_of_lt (pow_pos (mInf_bounds (-10)).1 3))
    norm_num at h1 ⊢; linarith
  norm_num at hna_gt ⊢
  linarith

private lemma steadyOutwardBlockedK_minus7_pos : 0 < steadyOutwardBlockedK (-7) := by
  have he4118_gt : (95 / 10 : ℝ) < Real.exp (41 / 18 : ℝ) := by
    refine exp_gt_of_pow 18 ?_
    have h41 : ((18 : ℕ) : ℝ) * (41 / 18 : ℝ) = ((41 : ℕ) : ℝ) := by norm_num
    rw [h41]; have hge := exp_nat_gt 41; norm_num at hge ⊢; linarith
  have he_m4118_lt : Real.exp (-(41 / 18 : ℝ)) < 10 / 95 := by
    rw [Real.exp_neg, show (10 / 95 : ℝ) = (95 / 10)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr he4118_gt
  have he3_gt : (20 : ℝ) < Real.exp (3 : ℝ) := by
    have hge := exp_nat_gt 3; norm_num at hge ⊢; linarith
  have he_m185_lt : Real.exp (-(18 / 5 : ℝ)) < 1 / 20 := by
    have hlt : Real.exp (-(18 / 5 : ℝ)) < Real.exp (-3 : ℝ) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have h3 : Real.exp (-3 : ℝ) < 1 / 20 := by
      rw [Real.exp_neg, one_div]; exact (inv_lt_inv₀ (Real.exp_pos 3) (by norm_num)).mpr he3_gt
    linarith
  have hah : alphaH (-7) < 135 / 10000 := by
    unfold alphaH
    have hrew : -(((-7 : ℝ) + 48) / 18) = -(41 / 18 : ℝ) := by norm_num
    rw [hrew]; linarith
  have hbh : (38 / 10 : ℝ) < betaH (-7) := by
    unfold betaH
    have hrew : -(((-7 : ℝ) + 25) / 5) = -(18 / 5 : ℝ) := by norm_num
    rw [hrew]
    have hpos : 0 < Real.exp (-(18 / 5 : ℝ)) + 1 := by linarith [Real.exp_pos (-(18 / 5 : ℝ))]
    rw [lt_div_iff₀ hpos]; linarith
  have hh_lt : hInf (-7) < 36 / 10000 := by
    unfold hInf gateInf
    have hden : 0 < alphaH (-7) + betaH (-7) := add_pos (alphaH_pos _) (betaH_pos _)
    rw [div_lt_iff₀ hden]; linarith
  unfold steadyOutwardBlockedK currNa currL hhGNa hhGL hhENa hhEL
  have hm_lt1 : mInf (-7) < 1 := (mInf_bounds (-7)).2
  have hm_pos : 0 < mInf (-7) := (mInf_bounds (-7)).1
  have hm3_lt1 : mInf (-7) ^ 3 < 1 := by
    have := pow_lt_pow_left₀ hm_lt1 (le_of_lt hm_pos) (by norm_num : 3 ≠ 0)
    simpa using this
  have hh_pos : 0 < hInf (-7) := (hInf_bounds (-7)).1
  have hna_lt : 50 * mInf (-7) ^ 3 * hInf (-7) * (50 - -7) < 103 / 10 := by
    have h1 : mInf (-7) ^ 3 * hInf (-7) < 1 * (36 / 10000) :=
      mul_lt_mul hm3_lt1 (le_of_lt hh_lt) hh_pos (by norm_num)
    norm_num at h1 ⊢; linarith
  norm_num at hna_lt ⊢
  linarith

private lemma neg_currK_minus7_gt500 : 500 < -currK (-7) (nInf (-7)) := by
  have he65_gt : (33 / 10 : ℝ) < Real.exp (6 / 5 : ℝ) := by
    refine exp_gt_of_pow 5 ?_
    have h6 : ((5 : ℕ) : ℝ) * (6 / 5 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
    rw [h6]; have hge := exp_nat_gt 6; norm_num at hge ⊢; linarith
  have he_m65_lt : Real.exp (-(6 / 5 : ℝ)) < 10 / 33 := by
    rw [Real.exp_neg, show (10 / 33 : ℝ) = (33 / 10)⁻¹ by norm_num]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num)).mpr he65_gt
  have han : (1376 / 1000 : ℝ) < alphaN (-7) := by
    unfold alphaN phiGate
    have hne : ((-7 : ℝ) + 50) / 5 ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hden_pos : 0 < 1 - Real.exp (-(((-7 : ℝ) + 50) / 5)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hden_lt1 : 1 - Real.exp (-(((-7 : ℝ) + 50) / 5)) < 1 :=
      sub_lt_self 1 (Real.exp_pos _)
    have hsimp : (4 / 25 : ℝ) * (((-7 : ℝ) + 50) / 5 / (1 - Real.exp (-(((-7 : ℝ) + 50) / 5)))) =
        (172 / 125 : ℝ) / (1 - Real.exp (-(((-7 : ℝ) + 50) / 5))) := by
      field_simp [ne_of_gt hden_pos]; ring
    rw [hsimp, lt_div_iff₀ hden_pos]; linarith
  have hbn : betaN (-7) < 16 / 100 := by
    unfold betaN
    have hrew : -(((-7 : ℝ) + 55) / 40) = -(6 / 5 : ℝ) := by norm_num
    rw [hrew]; linarith
  have hn_gt : (89 / 100 : ℝ) < nInf (-7) := by
    unfold nInf gateInf
    have hden : 0 < alphaN (-7) + betaN (-7) := add_pos (alphaN_pos _) (betaN_pos _)
    rw [lt_div_iff₀ hden]; linarith
  unfold currK hhGK hhEK
  have hn4 : (89 / 100 : ℝ) ^ 4 < nInf (-7) ^ 4 :=
    pow_lt_pow_left₀ hn_gt (by norm_num) (by norm_num)
  norm_num at hn4 ⊢
  linarith

private lemma hh_differentiableAt_away {V : ℝ} (h50 : V ≠ -50) (h52 : V ≠ -52) (h25 : V ≠ -25) :
    DifferentiableAt ℝ steadyOutwardFull V ∧ DifferentiableAt ℝ steadyOutwardBlockedK V := by
  have han : DifferentiableAt ℝ alphaN V := by
    have h1 : DifferentiableAt ℝ (fun t => (t + 50) / 5) V := by fun_prop
    have h2 : DifferentiableAt ℝ phiGate ((V + 50) / 5) :=
      (phiGate_hasDerivAt_ne_zero (by intro h0; apply h50; linarith)).differentiableAt
    exact (h2.comp V h1).const_mul (4 / 25 : ℝ)
  have hbn : DifferentiableAt ℝ betaN V := by unfold betaN; fun_prop
  have ham : DifferentiableAt ℝ alphaM V := by
    have h1 : DifferentiableAt ℝ (fun t => (t + 52) / 4) V := by fun_prop
    have h2 : DifferentiableAt ℝ phiGate ((V + 52) / 4) :=
      (phiGate_hasDerivAt_ne_zero (by intro h0; apply h52; linarith)).differentiableAt
    exact (h2.comp V h1).const_mul (32 / 25 : ℝ)
  have hbm : DifferentiableAt ℝ betaM V := by
    have h1 : DifferentiableAt ℝ (fun t => -((t + 25) / 5)) V := by fun_prop
    have h2 : DifferentiableAt ℝ phiGate (-((V + 25) / 5)) :=
      (phiGate_hasDerivAt_ne_zero (by intro h0; apply h25; linarith)).differentiableAt
    exact (h2.comp V h1).const_mul (7 / 5 : ℝ)
  have hah : DifferentiableAt ℝ alphaH V := by unfold alphaH; fun_prop
  have hbh : DifferentiableAt ℝ betaH V := by
    unfold betaH
    refine DifferentiableAt.div (differentiableAt_const 4) ?_ ?_
    · fun_prop
    · linarith [Real.exp_pos (-((V + 25) / 5))]
  have hm : DifferentiableAt ℝ mInf V :=
    ham.div (ham.add hbm) (ne_of_gt (add_pos (alphaM_pos V) (betaM_pos V)))
  have hh : DifferentiableAt ℝ hInf V :=
    hah.div (hah.add hbh) (ne_of_gt (add_pos (alphaH_pos V) (betaH_pos V)))
  have hn : DifferentiableAt ℝ nInf V :=
    han.div (han.add hbn) (ne_of_gt (add_pos (alphaN_pos V) (betaN_pos V)))
  have hcna : DifferentiableAt ℝ (fun t => currNa t (mInf t) (hInf t)) V := by
    unfold currNa
    exact ((((hm.pow 3).const_mul hhGNa).mul hh).mul ((differentiableAt_const hhENa).sub differentiableAt_id))
  have hck : DifferentiableAt ℝ (fun t => currK t (nInf t)) V := by
    unfold currK
    exact (((hn.pow 4).const_mul hhGK).mul ((differentiableAt_const hhEK).sub differentiableAt_id))
  have hcl : DifferentiableAt ℝ currL V := by
    unfold currL
    exact ((differentiableAt_const hhEL).sub differentiableAt_id).const_mul hhGL
  exact ⟨((hcna.add hck).add hcl).neg, (hcna.add hcl).neg⟩

theorem solution_type_i_hh_rate_positivity_and_blocked_k_subthreshold :
    StatementTypeIHHRatePositivityAndBlockedKSubthreshold := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro V hne
      unfold alphaN phiGate
      have hx : (V + 50) / 5 ≠ 0 := by intro h0; exact hne (by linarith)
      simp only [hx, ↓reduceIte]
      have hden1 : 1 - Real.exp (-((V + 50) / 5)) ≠ 0 := by
        intro h0
        have : -((V + 50) / 5) = 0 := Real.exp_injective (by rw [Real.exp_zero]; linarith)
        exact hx (by linarith)
      have hden2 : Real.exp (-((V + 50) / 5)) - 1 ≠ 0 := by intro h0; exact hden1 (by linarith)
      field_simp [hden1, hden2]; ring
    · intro V hne
      unfold alphaM phiGate
      have hx : (V + 52) / 4 ≠ 0 := by intro h0; exact hne (by linarith)
      simp only [hx, ↓reduceIte]
      have hden1 : 1 - Real.exp (-((V + 52) / 4)) ≠ 0 := by
        intro h0
        have : -((V + 52) / 4) = 0 := Real.exp_injective (by rw [Real.exp_zero]; linarith)
        exact hx (by linarith)
      have hden2 : Real.exp (-((V + 52) / 4)) - 1 ≠ 0 := by intro h0; exact hden1 (by linarith)
      field_simp [hden1, hden2]; ring
    · intro V hne
      unfold betaM phiGate
      have hx : -((V + 25) / 5) ≠ 0 := by intro h0; exact hne (by linarith)
      simp only [hx, ↓reduceIte, neg_neg]
      have hden1 : 1 - Real.exp ((V + 25) / 5) ≠ 0 := by
        intro h0
        have : (V + 25) / 5 = 0 := Real.exp_injective (by rw [Real.exp_zero]; linarith)
        exact hx (by linarith)
      have hden2 : Real.exp ((V + 25) / 5) - 1 ≠ 0 := by intro h0; exact hden1 (by linarith)
      field_simp [hden1, hden2]; ring
    · unfold alphaN
      have hcont : Continuous (fun V : ℝ => (V + 50) / 5) := by fun_prop
      have hlin : Filter.Tendsto (fun V : ℝ => (V + 50) / 5) (nhds (-50)) (nhds 0) := by
        simpa using (hcont.continuousAt (x := (-50 : ℝ))).tendsto
      simpa using (phiGate_tendsto_zero.comp hlin).const_mul (4 / 25 : ℝ)
    · unfold alphaM
      have hcont : Continuous (fun V : ℝ => (V + 52) / 4) := by fun_prop
      have hlin : Filter.Tendsto (fun V : ℝ => (V + 52) / 4) (nhds (-52)) (nhds 0) := by
        simpa using (hcont.continuousAt (x := (-52 : ℝ))).tendsto
      simpa using (phiGate_tendsto_zero.comp hlin).const_mul (32 / 25 : ℝ)
    · unfold betaM
      have hcont : Continuous (fun V : ℝ => -((V + 25) / 5)) := by fun_prop
      have hlin : Filter.Tendsto (fun V : ℝ => -((V + 25) / 5)) (nhds (-25)) (nhds 0) := by
        simpa using (hcont.continuousAt (x := (-25 : ℝ))).tendsto
      simpa using (phiGate_tendsto_zero.comp hlin).const_mul (7 / 5 : ℝ)
  · intro V
    exact ⟨alphaN_pos V, betaN_pos V, alphaM_pos V, betaM_pos V, alphaH_pos V, betaH_pos V,
      (mInf_bounds V).1, (mInf_bounds V).2, (hInf_bounds V).1, (hInf_bounds V).2,
      (nInf_bounds V).1, (nInf_bounds V).2⟩
  · refine ⟨?_, ?_, nInf_strictMono, ?_, ?_, mInf_strictMono, ?_, ?_, hInf_strictAnti⟩
    · intro a b hab; unfold alphaN; exact mul_lt_mul_of_pos_left (phiGate_strictMono (by linarith)) (by norm_num)
    · intro a b hab; unfold betaN; exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
    · intro a b hab; unfold alphaM; exact mul_lt_mul_of_pos_left (phiGate_strictMono (by linarith)) (by norm_num)
    · intro a b hab; unfold betaM; exact mul_lt_mul_of_pos_left (phiGate_strictMono (by linarith)) (by norm_num)
    · intro a b hab; unfold alphaH; exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
    · intro a b hab; unfold betaH
      have hpos : 0 < Real.exp (-((b + 25) / 5)) + 1 := by linarith [Real.exp_pos (-((b + 25) / 5))]
      have hlt : Real.exp (-((b + 25) / 5)) + 1 < Real.exp (-((a + 25) / 5)) + 1 := by
        linarith [Real.exp_lt_exp.mpr (show -((b + 25) / 5) < -((a + 25) / 5) by linarith)]
      exact div_lt_div_of_pos_left (by norm_num) hpos hlt
  · intro V m h n hm0 _ hh0 _ hn0 _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold gateODE; linarith [alphaM_pos V]
    · unfold gateODE; linarith [betaM_pos V]
    · unfold gateODE; linarith [alphaH_pos V]
    · unfold gateODE; linarith [betaH_pos V]
    · unfold gateODE; linarith [alphaN_pos V]
    · unfold gateODE; linarith [betaN_pos V]
    · unfold hhVDot currNa currK currL hhCm hhGNa hhGK hhGL hhENa hhEK hhEL
      have hna : 0 ≤ 50 * m ^ 3 * h * (50 - -95) := by positivity
      norm_num at hna ⊢; linarith
    · unfold hhVDot currNa currK currL hhCm hhGNa hhGK hhGL hhENa hhEK hhEL
      have hk : 10 * n ^ 4 * (-95 - 50) ≤ 0 := by
        have : 0 ≤ n ^ 4 := by positivity
        nlinarith
      norm_num at hk ⊢; linarith
  · intro V hV
    unfold steadyOutwardBlockedK steadyOutwardFull currK hhGK
    have hn_pos : 0 < nInf V := (nInf_bounds V).1
    have hdiff : hhEK - V < 0 := by linarith
    have hk_neg : 10 * nInf V ^ 4 * (hhEK - V) < 0 := by
      have : 0 < nInf V ^ 4 := pow_pos hn_pos 4
      nlinarith
    linarith
  · have h64 := steadyOutwardFull_minus64_neg
    have h63 := steadyOutwardFull_minus63_pos
    have h60 := steadyOutwardFull_minus60_gt
    have h59 := steadyOutwardFull_minus59_pos
    have h55 := steadyOutwardFull_minus55_neg
    have hcont_sub : ContinuousOn steadyOutwardFull (Set.Icc (-64) (-55)) := by
      intro V hV
      exact (hh_differentiableAt_away (by linarith [hV.2]) (by linarith [hV.2]) (by linarith [hV.2])).1.continuousAt.continuousWithinAt
    refine ⟨h64, h63, h60, h55, ?_, ?_, ?_⟩
    · have hcont1 : ContinuousOn steadyOutwardFull (Set.Icc (-64) (-63)) :=
        hcont_sub.mono (Set.Icc_subset_Icc le_rfl (by norm_num))
      have h0mem : (0 : ℝ) ∈ Set.Icc (steadyOutwardFull (-64)) (steadyOutwardFull (-63)) :=
        ⟨le_of_lt h64, le_of_lt h63⟩
      rcases intermediate_value_Icc (by norm_num : (-64 : ℝ) ≤ -63) hcont1 h0mem with ⟨Vr, hVr, hVr0⟩
      have hne1 : Vr ≠ -64 := fun h => by rw [h] at hVr0; linarith
      have hne2 : Vr ≠ -63 := fun h => by rw [h] at hVr0; linarith
      exact ⟨Vr, lt_of_le_of_ne hVr.1 hne1.symm, lt_of_le_of_ne hVr.2 hne2, hVr0⟩
    · have hcont2 : ContinuousOn steadyOutwardFull (Set.Icc (-59) (-55)) :=
        hcont_sub.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
      have h0mem : (0 : ℝ) ∈ Set.Icc (steadyOutwardFull (-55)) (steadyOutwardFull (-59)) :=
        ⟨le_of_lt h55, le_of_lt h59⟩
      rcases intermediate_value_Icc' (by norm_num : (-59 : ℝ) ≤ -55) hcont2 h0mem with ⟨Vu, hVu, hVu0⟩
      have hne1 : Vu ≠ -59 := fun h => by rw [h] at hVu0; linarith
      have hne2 : Vu ≠ -55 := fun h => by rw [h] at hVu0; linarith
      exact ⟨Vu, lt_of_le_of_ne hVu.1 hne1.symm, lt_of_le_of_ne hVu.2 hne2, hVu0⟩
    · have hcont3 : ContinuousOn steadyOutwardFull (Set.Icc (-63) (-55)) :=
        hcont_sub.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
      rcases isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (-63 : ℝ) ≤ -55))
        hcont3 with ⟨Vc, hVc_mem, hVc_max⟩
      have hVc_gt : (35 / 100 : ℝ) < steadyOutwardFull Vc :=
        lt_of_lt_of_le h60 (hVc_max ⟨by norm_num, by norm_num⟩)
      have h63_lt35 : steadyOutwardFull (-63) < 35 / 100 := by
        unfold steadyOutwardFull currNa currK currL hhGNa hhGK hhGL hhENa hhEK hhEL
        have hna : 0 < 50 * mInf (-63) ^ 3 * hInf (-63) * (50 - -63) := by
          have hm := (mInf_bounds (-63)).1; have hh := (hInf_bounds (-63)).1; positivity
        have hn_lt : nInf (-63) < 95 / 1000 :=
          lt_trans (nInf_strictMono (by norm_num : (-63 : ℝ) < -59)) nInf_minus59_lt
        have hn4 : nInf (-63) ^ 4 < (95 / 1000 : ℝ) ^ 4 :=
          pow_lt_pow_left₀ hn_lt (le_of_lt (nInf_bounds (-63)).1) (by norm_num)
        nlinarith
      have hVc_gt63 : -63 < Vc := lt_of_le_of_ne hVc_mem.1 (fun h => by rw [← h] at hVc_gt; linarith)
      have hVc_lt55 : Vc < -55 := lt_of_le_of_ne hVc_mem.2 (fun h => by rw [h] at hVc_gt; linarith)
      have hloc : IsLocalMax steadyOutwardFull Vc :=
        hVc_max.isLocalMax (Icc_mem_nhds hVc_gt63 hVc_lt55)
      have hdiff : DifferentiableAt ℝ steadyOutwardFull Vc :=
        (hh_differentiableAt_away (by linarith) (by linarith) (by linarith)).1
      exact ⟨Vc, hVc_gt63, hVc_lt55, hVc_gt, hloc.hasDerivAt_eq_zero hdiff.hasDerivAt⟩
  · refine ⟨?_, neg_currK_minus7_gt500⟩
    intro V hV1 hV2
    unfold currK hhGK hhEK
    have hn_pos : 0 < nInf V := (nInf_bounds V).1
    have hn_le : nInf V ≤ nInf (-59) := nInf_strictMono.monotone hV2
    have hn_lt : nInf V < 95 / 1000 := lt_of_le_of_lt hn_le nInf_minus59_lt
    have hn4 : nInf V ^ 4 < (95 / 1000 : ℝ) ^ 4 := pow_lt_pow_left₀ hn_lt (le_of_lt hn_pos) (by norm_num)
    have hV95_pos : 0 < V + 95 := by linarith
    have hV95_le : V + 95 ≤ 36 := by linarith
    have hrew : -(10 * nInf V ^ 4 * (-95 - V)) = 10 * nInf V ^ 4 * (V + 95) := by ring
    rw [hrew]
    refine ⟨by positivity, ?_⟩
    have h1 : 10 * nInf V ^ 4 * (V + 95) < 10 * (95 / 1000 : ℝ) ^ 4 * 36 := by
      have h4pos : 0 < nInf V ^ 4 := pow_pos hn_pos 4
      nlinarith
    norm_num at h1 ⊢; linarith
  · have h10 := steadyOutwardBlockedK_minus10_neg
    have h7 := steadyOutwardBlockedK_minus7_pos
    have hcont : ContinuousOn steadyOutwardBlockedK (Set.Icc (-10) (-7)) := by
      intro V hV
      exact (hh_differentiableAt_away (by linarith [hV.1]) (by linarith [hV.1]) (by linarith [hV.1])).2.continuousAt.continuousWithinAt
    have h0mem : (0 : ℝ) ∈ Set.Icc (steadyOutwardBlockedK (-10)) (steadyOutwardBlockedK (-7)) :=
      ⟨le_of_lt h10, le_of_lt h7⟩
    rcases intermediate_value_Icc (by norm_num : (-10 : ℝ) ≤ -7) hcont h0mem with ⟨Vs, hVs, hVs0⟩
    have hne1 : Vs ≠ -10 := fun h => by rw [h] at hVs0; linarith
    have hne2 : Vs ≠ -7 := fun h => by rw [h] at hVs0; linarith
    exact ⟨h10, h7, Vs, lt_of_le_of_ne hVs.1 hne1.symm, lt_of_le_of_ne hVs.2 hne2, hVs0⟩

/-! ## Theorem 5: 4D HH Arrow-Matrix Jacobian & Saddle-Node Critical Slowing Down -/

theorem solution_saddle_node_arrow_jacobian_and_critical_slowing_down :
    StatementSaddleNodeArrowJacobianAndCriticalSlowingDown := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Cm gtot bm bh bn rm rh rn sm sh sn hCm hrm hrh hrn
    dsimp only
    have hdet : (hhJacobian4 Cm gtot bm bh bn rm rh rn sm sh sn).det =
        (rm * rh * rn / Cm) * (gtot - Cm * (bm * sm + bh * sh + bn * sn)) := by
      unfold hhJacobian4
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
      field_simp [ne_of_gt hCm]
      ring
    have hfac_pos : 0 < rm * rh * rn / Cm := by positivity
    have htr : (hhJacobian4 Cm gtot bm bh bn rm rh rn sm sh sn).trace =
        -(gtot / Cm) - rm - rh - rn := by
      unfold hhJacobian4 Matrix.trace Matrix.diag
      simp [Fin.sum_univ_four]
      ring
    refine ⟨hdet, ?_, ?_, ?_, htr, ?_⟩
    · rw [hdet, mul_eq_zero]
      exact ⟨fun h => h.resolve_left (ne_of_gt hfac_pos), Or.inr⟩
    · rw [hdet, mul_pos_iff_of_pos_left hfac_pos]
    · rw [hdet, mul_neg_iff]
      constructor
      · intro h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩; exact h2; linarith
      · intro h; exact Or.inl ⟨hfac_pos, h⟩
    · intro hgtot; rw [htr]
      have : 0 < gtot / Cm := div_pos hgtot hCm
      linarith
  · intro Cm gtot bm bh rm rh sm sh hCm hrm hrh
    dsimp only
    have hdet : (hhJacobian3 Cm gtot bm bh rm rh sm sh).det =
        -(rm * rh / Cm) * (gtot - Cm * (bm * sm + bh * sh)) := by
      unfold hhJacobian3
      rw [Matrix.det_fin_three]
      simp
      field_simp [ne_of_gt hCm]
      ring
    have hfac_pos : 0 < rm * rh / Cm := by positivity
    refine ⟨hdet, ?_, ?_⟩
    · rw [hdet, mul_eq_zero]
      exact ⟨fun h => h.resolve_left (neg_ne_zero.mpr (ne_of_gt hfac_pos)), Or.inr⟩
    · rw [hdet]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
  · intro Cm a Vc Ic Iex hCm ha
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      have hdI : 0 < Ic - Iex := sub_pos.mpr hlt
      have hrad : 0 < 2 * (Ic - Iex) / a := by positivity
      have hsq : Real.sqrt (2 * (Ic - Iex) / a) ^ 2 = 2 * (Ic - Iex) / a :=
        Real.sq_sqrt (le_of_lt hrad)
      have hsqrt_pos : 0 < Real.sqrt (2 * (Ic - Iex) / a) := Real.sqrt_pos.mpr hrad
      have hder : ∀ V : ℝ, HasDerivAt (snNormalForm Cm a Vc Ic Iex) ((a * (V - Vc)) / Cm) V := by
        intro V
        unfold snNormalForm
        have h1 : HasDerivAt (fun x => (a / 2) * (x - Vc) ^ 2 - (Ic - Iex))
            ((a / 2) * (2 * (V - Vc) ^ 1)) V := by
          have hs := ((hasDerivAt_id V).sub_const Vc).pow 2
          simpa using (hs.const_mul (a / 2)).sub_const (Ic - Iex)
        refine (h1.div_const Cm).congr_deriv ?_
        ring
      have ha_mul_sqrt : a * Real.sqrt (2 * (Ic - Iex) / a) = Real.sqrt (2 * a * (Ic - Iex)) := by
        have h1 : a = Real.sqrt (a ^ 2) := (Real.sqrt_sq (le_of_lt ha)).symm
        calc a * Real.sqrt (2 * (Ic - Iex) / a)
            = Real.sqrt (a ^ 2) * Real.sqrt (2 * (Ic - Iex) / a) := by rw [← h1]
          _ = Real.sqrt (a ^ 2 * (2 * (Ic - Iex) / a)) := (Real.sqrt_mul (sq_nonneg a) _).symm
          _ = Real.sqrt (2 * a * (Ic - Iex)) := by congr 1; field_simp [ne_of_gt ha]
      have heig_neg : snEigenvalueRest Cm a Ic Iex < 0 := by
        unfold snEigenvalueRest
        exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.sqrt_pos.mpr (by positivity))) hCm
      refine ⟨by unfold snRestV; linarith, by unfold snThreshV; linarith, ?_, ?_, heig_neg, ?_, by linarith, ?_⟩
      · intro V
        unfold snNormalForm snRestV snThreshV
        rw [div_eq_zero_iff]
        have hCm_ne : Cm ≠ 0 := ne_of_gt hCm
        constructor
        · intro h
          have h0 : (a / 2) * (V - Vc) ^ 2 - (Ic - Iex) = 0 := h.resolve_right hCm_ne
          have hsqV : (V - Vc) ^ 2 = Real.sqrt (2 * (Ic - Iex) / a) ^ 2 := by
            rw [hsq]; field_simp [ne_of_gt ha]; linarith
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqV with hpos | hneg
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
        · intro h
          refine Or.inl ?_
          rcases h with rfl | rfl
          · have : (Vc - Real.sqrt (2 * (Ic - Iex) / a) - Vc) ^ 2 = 2 * (Ic - Iex) / a := by
              calc (Vc - Real.sqrt (2 * (Ic - Iex) / a) - Vc) ^ 2
                  = Real.sqrt (2 * (Ic - Iex) / a) ^ 2 := by ring
                _ = 2 * (Ic - Iex) / a := hsq
            rw [this]; field_simp [ne_of_gt ha]; ring
          · have : (Vc + Real.sqrt (2 * (Ic - Iex) / a) - Vc) ^ 2 = 2 * (Ic - Iex) / a := by
              calc (Vc + Real.sqrt (2 * (Ic - Iex) / a) - Vc) ^ 2
                  = Real.sqrt (2 * (Ic - Iex) / a) ^ 2 := by ring
                _ = 2 * (Ic - Iex) / a := hsq
            rw [this]; field_simp [ne_of_gt ha]; ring
      · have hd := hder (snRestV a Vc Ic Iex)
        convert hd using 1
        unfold snRestV snEigenvalueRest
        rw [show Vc - Real.sqrt (2 * (Ic - Iex) / a) - Vc = -Real.sqrt (2 * (Ic - Iex) / a) by ring,
            mul_neg, ha_mul_sqrt]
      · have hd := hder (snThreshV a Vc Ic Iex)
        convert hd using 1
        unfold snThreshV snEigenvalueRest
        rw [show Vc + Real.sqrt (2 * (Ic - Iex) / a) - Vc = Real.sqrt (2 * (Ic - Iex) / a) by ring,
            ha_mul_sqrt]
        ring
      · rw [abs_of_neg heig_neg]
        unfold snRecoveryTime snEigenvalueRest
        rw [neg_div, neg_neg, one_div_div]
    · intro heq
      rw [heq]
      refine ⟨?_, ?_⟩
      · intro V
        unfold snNormalForm
        rw [sub_self, sub_zero, div_eq_zero_iff]
        constructor
        · intro h
          have h0 : (a / 2) * (V - Vc) ^ 2 = 0 := h.resolve_right (ne_of_gt hCm)
          have hsq0 : (V - Vc) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left (by positivity)
          linarith [sq_eq_zero_iff.mp hsq0]
        · intro h; rw [h]; left; ring
      · unfold snNormalForm
        have h1 : HasDerivAt (fun x => (a / 2) * (x - Vc) ^ 2 - (Ic - Ic))
            ((a / 2) * (2 * (Vc - Vc) ^ 1)) Vc := by
          simpa using (((hasDerivAt_id Vc).sub_const Vc).pow 2).const_mul (a / 2) |>.sub_const (Ic - Ic)
        refine (h1.div_const Cm).congr_deriv ?_
        ring
    · intro hgt V
      unfold snNormalForm
      have hsq : 0 ≤ (a / 2) * (V - Vc) ^ 2 := by positivity
      have h1 : (Iex - Ic) / Cm ≤ ((a / 2) * (V - Vc) ^ 2 - (Ic - Iex)) / Cm :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hCm)
      exact ⟨h1, lt_of_lt_of_le (div_pos (sub_pos.mpr hgt) hCm) h1⟩
  · intro Cm a D0 A1 A2 Vc Ic I1 I2 hCm ha hD0 hA1 hA12 hI12 hI2c
    have hd1 : 0 < Ic - I1 := by linarith
    have hd2 : 0 < Ic - I2 := by linarith
    have hlt_d : Ic - I2 < Ic - I1 := by linarith
    have hsq1 : Real.sqrt (2 * (Ic - I2) / a) < Real.sqrt (2 * (Ic - I1) / a) :=
      Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by linarith) ha)
    have hsq2 : Real.sqrt (2 * a * (Ic - I2)) < Real.sqrt (2 * a * (Ic - I1)) :=
      Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hsq2_pos : 0 < Real.sqrt (2 * a * (Ic - I2)) := Real.sqrt_pos.mpr (by positivity)
    have hsq1_pos : 0 < Real.sqrt (2 * a * (Ic - I1)) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨by unfold snRestV; linarith, by unfold snThreshV; linarith, ?_, ?_, ?_, ?_⟩
    · unfold snRecoveryTime
      exact div_lt_div_of_pos_left hCm hsq2_pos hsq2
    · unfold snOUVariance
      exact div_lt_div_of_pos_left (mul_pos hCm hD0) (by positivity) (by nlinarith)
    · unfold snOUVariance
      exact div_lt_div_of_pos_left (mul_pos hCm hD0) (by positivity) (by nlinarith)
    · unfold snOUVariance
      have hratio : (Cm * D0 / (2 * A1 * Real.sqrt (2 * a * (Ic - I2)))) /
          (Cm * D0 / (2 * A1 * Real.sqrt (2 * a * (Ic - I1)))) =
          Real.sqrt (2 * a * (Ic - I1)) / Real.sqrt (2 * a * (Ic - I2)) := by
        field_simp [ne_of_gt hCm, ne_of_gt hD0, ne_of_gt hA1, ne_of_gt hsq1_pos, ne_of_gt hsq2_pos]
      rw [hratio, ← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [ne_of_gt ha]
  · intro a Vc Ic Iex ha hlt
    have hdI : 0 < Ic - Iex := sub_pos.mpr hlt
    refine ⟨?_, ?_, ?_⟩
    · intro V
      unfold snPotential
      have h1 : HasDerivAt (fun x => -(a / 6) * (x - Vc) ^ 3)
          (-(a / 6) * (3 * (V - Vc) ^ 2)) V := by
        simpa using (((hasDerivAt_id V).sub_const Vc).pow 3).const_mul (-(a / 6))
      have h2 : HasDerivAt (fun x => (Ic - Iex) * (x - Vc)) ((Ic - Iex) * 1) V := by
        simpa using ((hasDerivAt_id V).sub_const Vc).const_mul (Ic - Iex)
      refine (h1.add h2).congr_deriv ?_
      ring
    · unfold snPotential snThreshV snRestV
      set r := Real.sqrt (2 * (Ic - Iex) / a)
      have hr2 : r ^ 2 = 2 * (Ic - Iex) / a := Real.sq_sqrt (by positivity)
      have hr_fac : r = Real.sqrt (2 / a) * Real.sqrt (Ic - Iex) := by
        dsimp only [r]
        rw [show 2 * (Ic - Iex) / a = (2 / a) * (Ic - Iex) by ring, Real.sqrt_mul (by positivity)]
      calc -(a / 6) * (Vc + r - Vc) ^ 3 + (Ic - Iex) * (Vc + r - Vc) -
            (-(a / 6) * (Vc - r - Vc) ^ 3 + (Ic - Iex) * (Vc - r - Vc))
          = r * (2 * (Ic - Iex) - (a / 3) * r ^ 2) := by ring
        _ = r * (2 * (Ic - Iex) - (a / 3) * (2 * (Ic - Iex) / a)) := by rw [hr2]
        _ = (4 / 3 : ℝ) * r * (Ic - Iex) := by field_simp [ne_of_gt ha]; ring
        _ = (4 / 3 : ℝ) * Real.sqrt (2 / a) * (Ic - Iex) * Real.sqrt (Ic - Iex) := by
          rw [hr_fac]; ring
    · unfold snPotential snThreshV snRestV
      set r := Real.sqrt (2 * (Ic - Iex) / a)
      have hr2 : r ^ 2 = 2 * (Ic - Iex) / a := Real.sq_sqrt (by positivity)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have heq : -(a / 6) * (Vc + r - Vc) ^ 3 + (Ic - Iex) * (Vc + r - Vc) -
            (-(a / 6) * (Vc - r - Vc) ^ 3 + (Ic - Iex) * (Vc - r - Vc)) =
          (4 / 3 : ℝ) * r * (Ic - Iex) := by
        calc _ = r * (2 * (Ic - Iex) - (a / 3) * r ^ 2) := by ring
          _ = r * (2 * (Ic - Iex) - (a / 3) * (2 * (Ic - Iex) / a)) := by rw [hr2]
          _ = (4 / 3 : ℝ) * r * (Ic - Iex) := by field_simp [ne_of_gt ha]; ring
      rw [heq]; positivity

end BioProblems.StochasticHHCriticalIntermittency
