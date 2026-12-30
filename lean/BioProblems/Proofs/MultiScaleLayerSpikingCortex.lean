import BioProblems.Statements.MultiScaleLayerSpikingCortex

/-!
# Proofs for A Multi-Scale Layer-Resolved Spiking Network Model of Resting-State Dynamics in Macaque Visual Cortical Areas

Complete machine-checked Lean 4 proofs for Maximilian Schmidt, Rembrandt Bakker, Kelly Shen,
Gleb Bezgin, Markus Diesmann, and Sacha J. van Albada (2018),
*PLoS Computational Biology* 14(10): e1006359
(DOI:10.1371/journal.pcbi.1006359, PMC6193609, PMID:30335761).
-/

namespace BioProblems.MultiScaleLayerSpikingCortex

/-! ## Shared analytic helpers -/

private lemma integral_Ioi_exp_neg_div {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / a)) = a := by
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x => -a * Real.exp (-x / a)) (Real.exp (-t / a)) t := by
    intro t _
    have h1 : HasDerivAt (fun x => -x / a) (-1 / a) t :=
      (hasDerivAt_id t).neg.div_const a
    have h2 := h1.exp.const_mul (-a)
    refine h2.congr_deriv ?_
    field_simp [ha_ne]
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t / a)) (Set.Ioi 0)
      MeasureTheory.volume := by
    have hrew : (fun t : ℝ => Real.exp (-t / a)) = fun t => Real.exp (-(1 / a) * t) := by
      ext t; congr 1; ring
    rw [hrew]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr ha)) 0
  have htend : Filter.Tendsto (fun x : ℝ => -a * Real.exp (-x / a)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => -(1 / a) * x) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (one_div_pos.mpr ha)) Filter.tendsto_id
    have h2 : Filter.Tendsto (fun x : ℝ => Real.exp (-x / a)) Filter.atTop (nhds 0) := by
      have hrew : (fun x : ℝ => Real.exp (-x / a)) = fun x => Real.exp (-(1 / a) * x) := by
        ext x; congr 1; ring
      rw [hrew]
      exact Real.tendsto_exp_atBot.comp h1
    simpa using h2.const_mul (-a)
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one, zero_sub, neg_neg] at hval
  exact hval

/-! ## Theorem 1: Subthreshold LIF PSP calibration & 2D colored-noise OU diffusion -/

theorem solution_lif_subthreshold_psp_and_diffusion_calibration :
    StatementLIFSubthresholdPSPAndDiffusionCalibration := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro J C_m tau_m tau_s hJ hCm hts hlt
    have htm : 0 < tau_m := lt_trans hts hlt
    have hdiff : 0 < tau_m - tau_s := sub_pos.mpr hlt
    have htm_ne : tau_m ≠ 0 := ne_of_gt htm
    have hts_ne : tau_s ≠ 0 := ne_of_gt hts
    have hCm_ne : C_m ≠ 0 := ne_of_gt hCm
    have hdiff_ne : tau_m - tau_s ≠ 0 := ne_of_gt hdiff
    have hcoef_pos : 0 < J * tau_m * tau_s / (C_m * (tau_m - tau_s)) := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold lifPSP; simp
    · intro t
      unfold lifPSP
      have hm : HasDerivAt (fun x => Real.exp (-x / tau_m))
          (Real.exp (-t / tau_m) * (-1 / tau_m)) t :=
        ((hasDerivAt_id t).neg.div_const tau_m).exp
      have hs : HasDerivAt (fun x => Real.exp (-x / tau_s))
          (Real.exp (-t / tau_s) * (-1 / tau_s)) t :=
        ((hasDerivAt_id t).neg.div_const tau_s).exp
      have htot := (hm.sub hs).const_mul (J * tau_m * tau_s / (C_m * (tau_m - tau_s)))
      refine htot.congr_deriv ?_
      field_simp [htm_ne, hts_ne, hCm_ne, hdiff_ne]
      ring
    · intro t ht
      unfold lifPSP
      have hdiv : t / tau_m < t / tau_s := div_lt_div_of_pos_left ht hts hlt
      have hexp : Real.exp (-t / tau_s) < Real.exp (-t / tau_m) := by
        apply Real.exp_lt_exp.mpr
        rw [neg_div, neg_div]
        linarith
      exact mul_pos hcoef_pos (sub_pos.mpr hexp)
    · unfold lifPeakTime
      have hlog : 0 < Real.log (tau_m / tau_s) := Real.log_pos ((one_lt_div hts).mpr hlt)
      positivity
    · unfold lifPSP lifPeakTime lifPeakAmp
      set r := tau_s / tau_m
      have hr_pos : 0 < r := div_pos hts htm
      set q := tau_s / (tau_m - tau_s)
      have hlog_neg : Real.log (tau_m / tau_s) = -Real.log r := by
        dsimp only [r]
        rw [Real.log_div htm_ne hts_ne, Real.log_div hts_ne htm_ne]
        ring
      have he1 : Real.exp (-((tau_m * tau_s / (tau_m - tau_s)) * Real.log (tau_m / tau_s)) / tau_m) =
          r ^ q := by
        rw [Real.rpow_def_of_pos hr_pos, hlog_neg]
        congr 1
        dsimp only [q]
        field_simp [htm_ne, hdiff_ne]
      have he2 : Real.exp (-((tau_m * tau_s / (tau_m - tau_s)) * Real.log (tau_m / tau_s)) / tau_s) =
          r * r ^ q := by
        calc Real.exp (-((tau_m * tau_s / (tau_m - tau_s)) * Real.log (tau_m / tau_s)) / tau_s)
            = Real.exp (Real.log r + Real.log r * q) := by
              congr 1
              rw [hlog_neg]
              dsimp only [q]
              field_simp [hts_ne, hdiff_ne]
              ring
          _ = Real.exp (Real.log r) * Real.exp (Real.log r * q) := Real.exp_add _ _
          _ = r * r ^ q := by rw [Real.exp_log hr_pos, Real.rpow_def_of_pos hr_pos]
      rw [he1, he2]
      dsimp only [r]
      field_simp [htm_ne, hCm_ne, hdiff_ne]
    · intro t _
      set tp := lifPeakTime tau_m tau_s
      set x := t - tp
      set a := tau_s / tau_m
      have ha_pos : 0 < a := div_pos hts htm
      have ha_lt1 : a < 1 := (div_lt_one htm).mpr hlt
      have h1ma : 0 ≤ 1 - a := by linarith
      have hlog_neg : Real.log (tau_m / tau_s) = -Real.log a := by
        dsimp only [a]
        rw [Real.log_div htm_ne hts_ne, Real.log_div hts_ne htm_ne]
        ring
      have htp_m : Real.exp (-tp / tau_m) = a ^ (tau_s / (tau_m - tau_s)) := by
        dsimp only [tp, lifPeakTime]
        rw [Real.rpow_def_of_pos ha_pos, hlog_neg]
        congr 1
        field_simp [htm_ne, hdiff_ne]
      have htp_s : Real.exp (-tp / tau_s) = a * Real.exp (-tp / tau_m) := by
        rw [htp_m]
        dsimp only [tp, lifPeakTime]
        calc Real.exp (-(tau_m * tau_s / (tau_m - tau_s) * Real.log (tau_m / tau_s)) / tau_s)
            = Real.exp (Real.log a + Real.log a * (tau_s / (tau_m - tau_s))) := by
              congr 1
              rw [hlog_neg]
              field_simp [hts_ne, hdiff_ne]
              ring
          _ = Real.exp (Real.log a) * Real.exp (Real.log a * (tau_s / (tau_m - tau_s))) :=
              Real.exp_add _ _
          _ = a * a ^ (tau_s / (tau_m - tau_s)) := by
              rw [Real.exp_log ha_pos, Real.rpow_def_of_pos ha_pos]
      have ht_eq : t = tp + x := by dsimp only [x]; ring
      have hsplit_m : Real.exp (-t / tau_m) = Real.exp (-tp / tau_m) * Real.exp (-x / tau_m) := by
        rw [ht_eq, ← Real.exp_add]; congr 1; ring
      have hsplit_s : Real.exp (-t / tau_s) =
          a * Real.exp (-tp / tau_m) * Real.exp (-x / tau_s) := by
        rw [ht_eq, ← htp_s, ← Real.exp_add]; congr 1; ring
      have hamgm : Real.exp (-x / tau_m) ≤ (1 - a) * 1 + a * Real.exp (-x / tau_s) := by
        have h := Real.geom_mean_le_arith_mean2_weighted h1ma (le_of_lt ha_pos)
          (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt (Real.exp_pos (-x / tau_s))) (by ring)
        rw [Real.one_rpow, one_mul, ← Real.exp_mul] at h
        have hexp_eq : -x / tau_s * a = -x / tau_m := by
          dsimp only [a]; field_simp [hts_ne, htm_ne]
        rwa [hexp_eq] at h
      have hbound : Real.exp (-x / tau_m) - a * Real.exp (-x / tau_s) ≤ 1 - a := by linarith
      unfold lifPSP lifPeakAmp
      rw [hsplit_m, hsplit_s]
      have hfac : Real.exp (-tp / tau_m) * Real.exp (-x / tau_m) -
          a * Real.exp (-tp / tau_m) * Real.exp (-x / tau_s) =
          Real.exp (-tp / tau_m) * (Real.exp (-x / tau_m) - a * Real.exp (-x / tau_s)) := by ring
      rw [hfac]
      have hle1 : Real.exp (-tp / tau_m) * (Real.exp (-x / tau_m) - a * Real.exp (-x / tau_s)) ≤
          Real.exp (-tp / tau_m) * (1 - a) :=
        mul_le_mul_of_nonneg_left hbound (le_of_lt (Real.exp_pos _))
      have hle2 : (J * tau_m * tau_s / (C_m * (tau_m - tau_s))) *
          (Real.exp (-tp / tau_m) * (Real.exp (-x / tau_m) - a * Real.exp (-x / tau_s))) ≤
          (J * tau_m * tau_s / (C_m * (tau_m - tau_s))) * (Real.exp (-tp / tau_m) * (1 - a)) :=
        mul_le_mul_of_nonneg_left hle1 (le_of_lt hcoef_pos)
      have hrhs : (J * tau_m * tau_s / (C_m * (tau_m - tau_s))) *
          (Real.exp (-tp / tau_m) * (1 - a)) =
          (J * tau_s / C_m) * a ^ (tau_s / (tau_m - tau_s)) := by
        rw [htp_m]
        dsimp only [a]
        field_simp [htm_ne, hCm_ne, hdiff_ne]
      linarith
    · unfold lifPSP
      rw [MeasureTheory.integral_const_mul]
      have hint_m : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t / tau_m)) (Set.Ioi 0)
          MeasureTheory.volume := by
        have hrew : (fun t : ℝ => Real.exp (-t / tau_m)) = fun t => Real.exp (-(1 / tau_m) * t) := by
          ext t; congr 1; ring
        rw [hrew]; exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr htm)) 0
      have hint_s : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t / tau_s)) (Set.Ioi 0)
          MeasureTheory.volume := by
        have hrew : (fun t : ℝ => Real.exp (-t / tau_s)) = fun t => Real.exp (-(1 / tau_s) * t) := by
          ext t; congr 1; ring
        rw [hrew]; exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (one_div_pos.mpr hts)) 0
      rw [MeasureTheory.integral_sub hint_m hint_s,
          integral_Ioi_exp_neg_div htm, integral_Ioi_exp_neg_div hts]
      field_simp [hCm_ne, hdiff_ne]
  · refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · unfold lifPeakAmp
      have hsimp : (878 / 10 : ℝ) * (1 / 2) / 250 * ((1 / 2) / 10) ^ ((1 / 2) / (10 - 1 / 2 : ℝ)) =
          (439 / 2500 : ℝ) / ((20 : ℝ) ^ (1 / 19 : ℝ)) := by
        have h1 : ((1 / 2 : ℝ) / 10) = (20 : ℝ)⁻¹ := by norm_num
        have h2 : ((1 / 2 : ℝ) / (10 - 1 / 2 : ℝ)) = (1 / 19 : ℝ) := by norm_num
        rw [h1, h2, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 20)]
        ring
      rw [hsimp]
      have hpow_hi : (20 : ℝ) ^ (1 / 19 : ℝ) < 293 / 250 := by
        have h19 : (20 : ℝ) < (293 / 250 : ℝ) ^ (19 : ℕ) := by norm_num
        have hmono : (20 : ℝ) ^ (1 / 19 : ℝ) < ((293 / 250 : ℝ) ^ (19 : ℕ)) ^ (1 / 19 : ℝ) :=
          Real.rpow_lt_rpow (by norm_num) h19 (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 293 / 250)] at hmono
        norm_num at hmono
        exact hmono
      have hpos : 0 < (20 : ℝ) ^ (1 / 19 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      rw [lt_div_iff₀ hpos]
      nlinarith
    · unfold lifPeakAmp
      have hsimp : (878 / 10 : ℝ) * (1 / 2) / 250 * ((1 / 2) / 10) ^ ((1 / 2) / (10 - 1 / 2 : ℝ)) =
          (439 / 2500 : ℝ) / ((20 : ℝ) ^ (1 / 19 : ℝ)) := by
        have h1 : ((1 / 2 : ℝ) / 10) = (20 : ℝ)⁻¹ := by norm_num
        have h2 : ((1 / 2 : ℝ) / (10 - 1 / 2 : ℝ)) = (1 / 19 : ℝ) := by norm_num
        rw [h1, h2, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 20)]
        ring
      rw [hsimp]
      have hpow_lo : (117 / 100 : ℝ) < (20 : ℝ) ^ (1 / 19 : ℝ) := by
        have h19 : (117 / 100 : ℝ) ^ (19 : ℕ) < 20 := by norm_num
        have hmono : ((117 / 100 : ℝ) ^ (19 : ℕ)) ^ (1 / 19 : ℝ) < (20 : ℝ) ^ (1 / 19 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) h19 (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 117 / 100)] at hmono
        norm_num at hmono
        exact hmono
      have hpos : 0 < (20 : ℝ) ^ (1 / 19 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
      rw [div_lt_iff₀ hpos]
      nlinarith
  · intro tau_m tau_s sigma htm hts hsig
    have htm_ne : tau_m ≠ 0 := ne_of_gt htm
    have hts_ne : tau_s ≠ 0 := ne_of_gt hts
    have hsum_ne : tau_m + tau_s ≠ 0 := ne_of_gt (add_pos htm hts)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [ouDrift, ouStatCov, ouDiff, Matrix.add_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Matrix.zero_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;>
        field_simp [htm_ne, hts_ne, hsum_ne] <;> ring
    · intro S hsym hlyap
      have hs10 : S 1 0 = S 0 1 := by
        have h := congrFun (congrFun hsym 0) 1
        simpa [Matrix.transpose_apply] using h
      have heq11 : -(1 / tau_s) * S 1 1 + S 1 1 * -(1 / tau_s) + sigma ^ 2 * tau_m / tau_s ^ 2 = 0 := by
        have h := congrFun (congrFun hlyap 1) 1
        simp only [ouDrift, ouDiff, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.zero_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h
        linarith
      have hS11 : S 1 1 = sigma ^ 2 * tau_m / (2 * tau_s) := by
        field_simp [hts_ne] at heq11 ⊢
        linarith
      have heq01 : -(1 / tau_m) * S 0 1 + (1 / tau_m) * S 1 1 + S 0 1 * -(1 / tau_s) = 0 := by
        have h := congrFun (congrFun hlyap 0) 1
        simp only [ouDrift, ouDiff, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.zero_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h
        linarith
      have hS01 : S 0 1 = sigma ^ 2 * tau_m / (2 * (tau_m + tau_s)) := by
        rw [hS11] at heq01
        field_simp [htm_ne, hts_ne, hsum_ne] at heq01 ⊢
        linarith
      have heq00 : -(1 / tau_m) * S 0 0 + (1 / tau_m) * S 1 0 +
          (S 0 0 * -(1 / tau_m) + S 0 1 * (1 / tau_m)) = 0 := by
        have h := congrFun (congrFun hlyap 0) 0
        simp only [ouDrift, ouDiff, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.zero_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one] at h
        linarith
      have hS00 : S 0 0 = sigma ^ 2 * tau_m / (2 * (tau_m + tau_s)) := by
        rw [hs10, hS01] at heq00
        field_simp [htm_ne, hsum_ne] at heq00 ⊢; linarith
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [ouStatCov, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_eta, Fin.mk_one]
      · exact hS00
      · exact hS01
      · rw [hs10]; exact hS01
      · exact hS11
    · simp only [ouStatCov, Matrix.of_apply, Matrix.cons_val_zero]; positivity
    · simp only [ouStatCov, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      field_simp [hts_ne, hsum_ne]; ring
    · simp only [ouStatCov, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hrew : sigma ^ 2 * tau_m / (2 * (tau_m + tau_s)) * (sigma ^ 2 * tau_m / (2 * tau_s)) -
          sigma ^ 2 * tau_m / (2 * (tau_m + tau_s)) *
            (sigma ^ 2 * tau_m / (2 * (tau_m + tau_s))) =
          sigma ^ 4 * tau_m ^ 3 / (4 * tau_s * (tau_m + tau_s) ^ 2) := by
        field_simp [hts_ne, hsum_ne]; ring
      rw [hrew]; positivity
    · simp only [ouStatCov, Matrix.of_apply, Matrix.cons_val_zero]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [sq_pos_of_pos hsig]
    · simp only [ouStatCov, Matrix.of_apply, Matrix.cons_val_zero]; ring
    · simp [ouStatCov]; ring
  · refine ⟨?_, ?_, by norm_num, by norm_num, by norm_num⟩
    · simp only [ouStatCov, Matrix.of_apply, Matrix.cons_val_one]; norm_num
    · simp only [ouStatCov, Matrix.of_apply, Matrix.cons_val_one]; norm_num

/-! ## Theorem 2: Fourcaud-Brunel / Siegert transfer, stability, E-I balance & architecture -/

private lemma integrable_exp_neg_sq_shifted (x : ℝ) :
    MeasureTheory.Integrable (fun u : ℝ => Real.exp (-(x - u) ^ 2)) MeasureTheory.volume := by
  have h0 : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) MeasureTheory.volume := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    simpa [neg_mul, one_mul] using h
  have h1 := h0.comp_sub_left x
  simpa using h1

private lemma integrableOn_siegert_shift (x : ℝ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (2 * x * u - u ^ 2)) (Set.Ioi 0)
      MeasureTheory.volume := by
  have hrew : (fun u : ℝ => Real.exp (2 * x * u - u ^ 2)) =
      fun u => Real.exp (x ^ 2) * Real.exp (-(x - u) ^ 2) := by
    ext u
    rw [← Real.exp_add]
    congr 1; ring
  rw [hrew]
  exact ((integrable_exp_neg_sq_shifted x).const_mul (Real.exp (x ^ 2))).integrableOn

private lemma setIntegral_comp_sub_left_Ioi (g : ℝ → ℝ) (x : ℝ)
    (hg : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume) :
    (∫ u in Set.Ioi (0 : ℝ), g (x - u)) = ∫ t in Set.Iio x, g t := by
  have hmeas : Measurable (fun u : ℝ => x - u) := measurable_const.sub measurable_id
  have hmap : MeasureTheory.Measure.map (fun u : ℝ => x - u) MeasureTheory.volume =
      MeasureTheory.volume :=
    MeasureTheory.Measure.map_sub_left_eq_self MeasureTheory.volume x
  have hind : (fun u : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun u => g (x - u)) u) =
      fun u => (Set.Iio x).indicator g (x - u) := by
    ext u
    by_cases hu : 0 < u
    · have hx : x - u < x := by linarith
      simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hu), Set.indicator_of_mem (Set.mem_Iio.mpr hx)]
    · have hx : ¬ x - u < x := by linarith
      simp [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu),
            Set.indicator_of_notMem (show x - u ∉ Set.Iio x from hx)]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi, hind,
      ← MeasureTheory.integral_indicator measurableSet_Iio]
  have hchg := MeasureTheory.integral_map (f := (Set.Iio x).indicator g) hmeas.aemeasurable
    (by rw [hmap]; exact hg.indicator measurableSet_Iio)
  rw [hmap] at hchg
  exact hchg.symm

private lemma integral_Iic_zero_exp_neg_sq :
    (∫ t in Set.Iic (0 : ℝ), Real.exp (-(t ^ 2))) = Real.sqrt Real.pi / 2 := by
  have hIoi : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2))) = Real.sqrt Real.pi / 2 := by
    have h := integral_gaussian_Ioi (1 : ℝ)
    simpa [neg_mul, one_mul, div_one] using h
  have hcomp : (∫ t in Set.Iio (0 : ℝ), Real.exp (-(t ^ 2))) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) := by
    have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
    have h := setIntegral_comp_sub_left_Ioi (fun t : ℝ => Real.exp (-(t ^ 2))) 0
      hcont.aestronglyMeasurable
    simpa [zero_sub, neg_sq] using h.symm
  rw [MeasureTheory.integral_Iic_eq_integral_Iio, hcomp, hIoi]

private lemma integral_Iic_eq_Iic_zero_add_interval (x : ℝ) :
    (∫ t in Set.Iic x, Real.exp (-(t ^ 2))) =
      (∫ t in Set.Iic (0 : ℝ), Real.exp (-(t ^ 2))) +
        ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)) := by
  have hint : MeasureTheory.Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) MeasureTheory.volume := by
    simpa [neg_mul, one_mul] using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
  by_cases hx : 0 ≤ x
  · have hunion : Set.Iic x = Set.Iic (0 : ℝ) ∪ Set.Ioc 0 x :=
      (Set.Iic_union_Ioc_eq_Iic hx).symm
    have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1 ht2.1
    rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
        intervalIntegral.integral_of_le hx]
  · push Not at hx
    have hx' : x ≤ 0 := le_of_lt hx
    have hunion : Set.Iic (0 : ℝ) = Set.Iic x ∪ Set.Ioc x 0 :=
      (Set.Iic_union_Ioc_eq_Iic hx').symm
    have hdisj : Disjoint (Set.Iic x) (Set.Ioc x 0) :=
      Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1 ht2.1
    have hsplit : (∫ t in Set.Iic (0 : ℝ), Real.exp (-(t ^ 2))) =
        (∫ t in Set.Iic x, Real.exp (-(t ^ 2))) + ∫ t in Set.Ioc x 0, Real.exp (-(t ^ 2)) := by
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx']
    linarith

private lemma siegertIntegrand_eq_Ioi (x : ℝ) :
    siegertIntegrand x =
      (2 / Real.sqrt Real.pi) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (2 * x * u - u ^ 2) := by
  have hpi : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hcomp : (∫ u in Set.Ioi (0 : ℝ), Real.exp (-(x - u) ^ 2)) =
      ∫ t in Set.Iic x, Real.exp (-(t ^ 2)) := by
    have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
    rw [MeasureTheory.integral_Iic_eq_integral_Iio]
    exact setIntegral_comp_sub_left_Ioi (fun t : ℝ => Real.exp (-(t ^ 2))) x
      hcont.aestronglyMeasurable
  have hrew : (fun u : ℝ => Real.exp (2 * x * u - u ^ 2)) =
      fun u => Real.exp (x ^ 2) * Real.exp (-(x - u) ^ 2) := by
    ext u; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, MeasureTheory.integral_const_mul, hcomp, integral_Iic_eq_Iic_zero_add_interval,
      integral_Iic_zero_exp_neg_sq]
  unfold siegertIntegrand erf
  field_simp [hpi]

private lemma siegertIntegrand_pos (x : ℝ) : 0 < siegertIntegrand x := by
  rw [siegertIntegrand_eq_Ioi]
  have hpos_pref : 0 < 2 / Real.sqrt Real.pi := by positivity
  have hint : 0 < ∫ u in Set.Ioi (0 : ℝ), Real.exp (2 * x * u - u ^ 2) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun u => le_of_lt (Real.exp_pos _))
      (integrableOn_siegert_shift x)]
    have hsupp : Function.support (fun u : ℝ => Real.exp (2 * x * u - u ^ 2)) = Set.univ := by
      ext u; simp [ne_of_gt (Real.exp_pos _)]
    rw [hsupp, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  exact mul_pos hpos_pref hint

private lemma siegertIntegrand_strictMono : StrictMono siegertIntegrand := by
  intro x₁ x₂ hlt
  rw [siegertIntegrand_eq_Ioi x₁, siegertIntegrand_eq_Ioi x₂]
  have hpos_pref : 0 < 2 / Real.sqrt Real.pi := by positivity
  refine mul_lt_mul_of_pos_left ?_ hpos_pref
  have hsub : (∫ u in Set.Ioi (0 : ℝ), Real.exp (2 * x₂ * u - u ^ 2)) -
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (2 * x₁ * u - u ^ 2)) =
      ∫ u in Set.Ioi (0 : ℝ), (Real.exp (2 * x₂ * u - u ^ 2) - Real.exp (2 * x₁ * u - u ^ 2)) :=
    (MeasureTheory.integral_sub (integrableOn_siegert_shift x₂) (integrableOn_siegert_shift x₁)).symm
  have hdiff_pos : 0 < ∫ u in Set.Ioi (0 : ℝ),
      (Real.exp (2 * x₂ * u - u ^ 2) - Real.exp (2 * x₁ * u - u ^ 2)) := by
    have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
        fun u => Real.exp (2 * x₂ * u - u ^ 2) - Real.exp (2 * x₁ * u - u ^ 2) := by
      refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      have hu' : 0 < u := hu
      have hle : 2 * x₁ * u - u ^ 2 ≤ 2 * x₂ * u - u ^ 2 := by nlinarith
      change 0 ≤ Real.exp (2 * x₂ * u - u ^ 2) - Real.exp (2 * x₁ * u - u ^ 2)
      linarith [Real.exp_le_exp.mpr hle]
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg
      ((integrableOn_siegert_shift x₂).sub (integrableOn_siegert_shift x₁))]
    have hsub_set : Set.Ioi (0 : ℝ) ⊆
        Function.support (fun u => Real.exp (2 * x₂ * u - u ^ 2) - Real.exp (2 * x₁ * u - u ^ 2)) ∩
          Set.Ioi (0 : ℝ) := by
      intro u hu
      refine ⟨?_, hu⟩
      have hu' : 0 < u := hu
      have hlt_exp : Real.exp (2 * x₁ * u - u ^ 2) < Real.exp (2 * x₂ * u - u ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      exact ne_of_gt (sub_pos.mpr hlt_exp)
    calc (0 : ENNReal) < MeasureTheory.volume (Set.Ioi (0 : ℝ)) := by
            rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
      _ ≤ _ := MeasureTheory.measure_mono hsub_set
  linarith

private lemma hasDerivAt_siegertIntegrand (x : ℝ) :
    HasDerivAt siegertIntegrand (2 * x * siegertIntegrand x + 2 / Real.sqrt Real.pi) x := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have herf_int : HasDerivAt (fun y : ℝ => ∫ t in (0 : ℝ)..y, Real.exp (-(t ^ 2)))
      (Real.exp (-(x ^ 2))) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter _ _)
      hcont.continuousAt
  have herf : HasDerivAt erf ((2 / Real.sqrt Real.pi) * Real.exp (-(x ^ 2))) x :=
    herf_int.const_mul (2 / Real.sqrt Real.pi)
  have hexp : HasDerivAt (fun y : ℝ => Real.exp (y ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x := by
    simpa [pow_one] using ((hasDerivAt_pow 2 x).exp)
  have hprod := hexp.mul (herf.const_add 1)
  have hcancel : Real.exp (x ^ 2) * Real.exp (-(x ^ 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine hprod.congr_deriv ?_
  unfold siegertIntegrand
  calc Real.exp (x ^ 2) * (2 * x) * (1 + erf x) +
          Real.exp (x ^ 2) * (2 / Real.sqrt Real.pi * Real.exp (-(x ^ 2)))
      = Real.exp (x ^ 2) * (2 * x) * (1 + erf x) +
          (2 / Real.sqrt Real.pi) * (Real.exp (x ^ 2) * Real.exp (-(x ^ 2))) := by ring
    _ = 2 * x * (Real.exp (x ^ 2) * (1 + erf x)) + 2 / Real.sqrt Real.pi := by
          rw [hcancel]; ring

private lemma continuous_siegertIntegrand : Continuous siegertIntegrand :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_siegertIntegrand x).continuousAt

private lemma siegert_window_strictMono {a₁ a₂ L : ℝ} (ha : a₁ < a₂) (hL : 0 < L) :
    (∫ x in a₁..(a₁ + L), siegertIntegrand x) < ∫ x in a₂..(a₂ + L), siegertIntegrand x := by
  have h1 : (∫ x in a₁..(a₁ + L), siegertIntegrand x) =
      ∫ s in (0 : ℝ)..L, siegertIntegrand (a₁ + s) := by
    simp [intervalIntegral.integral_comp_add_left]
  have h2 : (∫ x in a₂..(a₂ + L), siegertIntegrand x) =
      ∫ s in (0 : ℝ)..L, siegertIntegrand (a₂ + s) := by
    simp [intervalIntegral.integral_comp_add_left]
  rw [h1, h2]
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    (continuous_siegertIntegrand.comp (continuous_const.add continuous_id)).continuousOn
    (continuous_siegertIntegrand.comp (continuous_const.add continuous_id)).continuousOn
    (fun s _ => le_of_lt (siegertIntegrand_strictMono (by linarith)))
    ⟨0, Set.left_mem_Icc.mpr (le_of_lt hL), siegertIntegrand_strictMono (by linarith)⟩

theorem solution_fourcaud_brunel_transfer_stability_and_ei_balance :
    StatementFourcaudBrunelTransferStabilityAndEIBalance := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨siegertIntegrand_eq_Ioi, siegertIntegrand_pos,
      siegertIntegrand_strictMono, hasDerivAt_siegertIntegrand⟩
  · intro tau_r tau_m tau_s gamma Vr Theta sigma htr htm hts hgam hVT hsig
    have hsig_ne : sigma ≠ 0 := ne_of_gt hsig
    have hL : 0 < (Theta - Vr) / sigma := div_pos (sub_pos.mpr hVT) hsig
    have hdenom_gt : ∀ mu : ℝ,
        tau_r < tau_r + tau_m * Real.sqrt Real.pi *
          ∫ x in ((Vr - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m))..
                 ((Theta - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m)),
            siegertIntegrand x := by
      intro mu
      have hlt : (Vr - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m) <
          (Theta - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m) := by
        have : (Vr - mu) / sigma < (Theta - mu) / sigma :=
          div_lt_div_of_pos_right (by linarith) hsig
        linarith
      have hint_pos : 0 < ∫ x in ((Vr - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m))..
          ((Theta - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m)), siegertIntegrand x :=
        intervalIntegral.integral_pos hlt continuous_siegertIntegrand.continuousOn
          (fun x _ => le_of_lt (siegertIntegrand_pos x))
          ⟨_, Set.left_mem_Icc.mpr (le_of_lt hlt), siegertIntegrand_pos _⟩
      have hprod_pos : 0 < tau_m * Real.sqrt Real.pi *
          ∫ x in ((Vr - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m))..
                 ((Theta - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m)),
            siegertIntegrand x :=
        mul_pos (mul_pos htm (Real.sqrt_pos.mpr Real.pi_pos)) hint_pos
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro mu
      have hd := hdenom_gt mu
      have hd_pos : 0 < tau_r + tau_m * Real.sqrt Real.pi *
          ∫ x in ((Vr - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m))..
                 ((Theta - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m)),
            siegertIntegrand x := lt_trans htr hd
      unfold siegertRate
      refine ⟨inv_pos.mpr hd_pos, ?_⟩
      rw [one_div]
      exact inv_strictAnti₀ htr hd
    · intro mu₁ mu₂ hlt_mu
      set a₁ := (Vr - mu₁) / sigma + gamma * Real.sqrt (tau_s / tau_m)
      set a₂ := (Vr - mu₂) / sigma + gamma * Real.sqrt (tau_s / tau_m)
      have ha : a₂ < a₁ := by
        dsimp only [a₁, a₂]
        have : (Vr - mu₂) / sigma < (Vr - mu₁) / sigma :=
          div_lt_div_of_pos_right (by linarith) hsig
        linarith
      have hb₁ : (Theta - mu₁) / sigma + gamma * Real.sqrt (tau_s / tau_m) =
          a₁ + (Theta - Vr) / sigma := by dsimp only [a₁]; ring
      have hb₂ : (Theta - mu₂) / sigma + gamma * Real.sqrt (tau_s / tau_m) =
          a₂ + (Theta - Vr) / sigma := by dsimp only [a₂]; ring
      have hint_lt := siegert_window_strictMono ha hL
      have hd₂_pos : 0 < tau_r + tau_m * Real.sqrt Real.pi *
          ∫ x in a₂..(a₂ + (Theta - Vr) / sigma), siegertIntegrand x := by
        rw [← hb₂]; exact lt_trans htr (hdenom_gt mu₂)
      unfold siegertRate
      rw [hb₁, hb₂]
      refine inv_strictAnti₀ hd₂_pos ?_
      have hfac : 0 < tau_m * Real.sqrt Real.pi := mul_pos htm (Real.sqrt_pos.mpr Real.pi_pos)
      nlinarith
    · intro mu
      dsimp only
      set c := gamma * Real.sqrt (tau_s / tau_m)
      set aFn : ℝ → ℝ := fun m => (Vr - m) / sigma + c
      set bFn : ℝ → ℝ := fun m => (Theta - m) / sigma + c
      have ha_deriv : HasDerivAt aFn (-(1 / sigma)) mu := by
        have h1 : HasDerivAt (fun m => Vr - m) (-1) mu := (hasDerivAt_id mu).const_sub Vr
        exact ((h1.div_const sigma).add_const c).congr_deriv (by ring)
      have hb_deriv : HasDerivAt bFn (-(1 / sigma)) mu := by
        have h1 : HasDerivAt (fun m => Theta - m) (-1) mu := (hasDerivAt_id mu).const_sub Theta
        exact ((h1.div_const sigma).add_const c).congr_deriv (by ring)
      have hF_deriv : ∀ y : ℝ, HasDerivAt (fun u => ∫ x in (0 : ℝ)..u, siegertIntegrand x)
          (siegertIntegrand y) y := fun y =>
        intervalIntegral.integral_hasDerivAt_right
          (continuous_siegertIntegrand.intervalIntegrable 0 y)
          (continuous_siegertIntegrand.stronglyMeasurableAtFilter MeasureTheory.volume (nhds y))
          continuous_siegertIntegrand.continuousAt
      have hI_eq : (fun m => ∫ x in (aFn m)..(bFn m), siegertIntegrand x) =
          fun m => (∫ x in (0 : ℝ)..(bFn m), siegertIntegrand x) -
            (∫ x in (0 : ℝ)..(aFn m), siegertIntegrand x) := by
        ext m
        have h := intervalIntegral.integral_add_adjacent_intervals
          (continuous_siegertIntegrand.intervalIntegrable (μ := MeasureTheory.volume) 0 (aFn m))
          (continuous_siegertIntegrand.intervalIntegrable (μ := MeasureTheory.volume) (aFn m) (bFn m))
        linarith
      have hI_deriv : HasDerivAt (fun m => ∫ x in (aFn m)..(bFn m), siegertIntegrand x)
          (siegertIntegrand (bFn mu) * (-(1 / sigma)) - siegertIntegrand (aFn mu) * (-(1 / sigma))) mu := by
        rw [hI_eq]
        exact ((hF_deriv (bFn mu)).comp mu hb_deriv).sub ((hF_deriv (aFn mu)).comp mu ha_deriv)
      have hD_deriv : HasDerivAt
          (fun m => tau_r + tau_m * Real.sqrt Real.pi * ∫ x in (aFn m)..(bFn m), siegertIntegrand x)
          (tau_m * Real.sqrt Real.pi *
            (siegertIntegrand (bFn mu) * (-(1 / sigma)) - siegertIntegrand (aFn mu) * (-(1 / sigma)))) mu :=
        (hI_deriv.const_mul (tau_m * Real.sqrt Real.pi)).const_add tau_r
      have hD_pos : 0 < tau_r + tau_m * Real.sqrt Real.pi *
          ∫ x in (aFn mu)..(bFn mu), siegertIntegrand x :=
        lt_trans htr (hdenom_gt mu)
      have hinv := hD_deriv.inv (ne_of_gt hD_pos)
      refine ⟨?_, ?_⟩
      · refine hinv.congr_deriv ?_
        set D := tau_r + tau_m * Real.sqrt Real.pi * ∫ x in (aFn mu)..(bFn mu), siegertIntegrand x
        change -(tau_m * Real.sqrt Real.pi *
            (siegertIntegrand (bFn mu) * -(1 / sigma) - siegertIntegrand (aFn mu) * -(1 / sigma))) /
            D ^ 2 =
          D⁻¹ ^ 2 * (tau_m * Real.sqrt Real.pi / sigma) *
            (siegertIntegrand (bFn mu) - siegertIntegrand (aFn mu))
        rw [inv_pow]
        ring
      · have hab : aFn mu < bFn mu := by
          dsimp only [aFn, bFn]
          have : (Vr - mu) / sigma < (Theta - mu) / sigma :=
            div_lt_div_of_pos_right (by linarith) hsig
          linarith
        have hdiff_pos : 0 < siegertIntegrand (bFn mu) - siegertIntegrand (aFn mu) :=
          sub_pos.mpr (siegertIntegrand_strictMono hab)
        have hphi_pos : 0 < siegertRate tau_r tau_m tau_s gamma Vr Theta mu sigma := by
          unfold siegertRate; exact inv_pos.mpr hD_pos
        have hpref : 0 < tau_m * Real.sqrt Real.pi / sigma := by
          have := Real.sqrt_pos.mpr Real.pi_pos; positivity
        positivity
    · intro hgam_pos hts_pos mu
      have hshift_pos : 0 < gamma * Real.sqrt (tau_s / tau_m) :=
        mul_pos hgam_pos (Real.sqrt_pos.mpr (div_pos hts_pos htm))
      set a0 := (Vr - mu) / sigma
      set a1 := (Vr - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m)
      have ha : a0 < a1 := by dsimp only [a0, a1]; linarith
      have hint_lt := siegert_window_strictMono ha hL
      have hb0 : (Theta - mu) / sigma + gamma * Real.sqrt (0 / tau_m) =
          a0 + (Theta - Vr) / sigma := by
        simp only [zero_div, Real.sqrt_zero, mul_zero, add_zero, a0]; ring
      have ha0_eq : (Vr - mu) / sigma + gamma * Real.sqrt (0 / tau_m) = a0 := by
        simp only [zero_div, Real.sqrt_zero, mul_zero, add_zero, a0]
      have hb1 : (Theta - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m) =
          a1 + (Theta - Vr) / sigma := by dsimp only [a1]; ring
      have hd0_pos : 0 < tau_r + tau_m * Real.sqrt Real.pi *
          ∫ x in a0..(a0 + (Theta - Vr) / sigma), siegertIntegrand x := by
        have hpos_i : 0 < ∫ x in a0..(a0 + (Theta - Vr) / sigma), siegertIntegrand x :=
          intervalIntegral.integral_pos (by linarith) continuous_siegertIntegrand.continuousOn
            (fun x _ => le_of_lt (siegertIntegrand_pos x))
            ⟨a0, Set.left_mem_Icc.mpr (by linarith), siegertIntegrand_pos a0⟩
        have hfac : 0 < tau_m * Real.sqrt Real.pi := mul_pos htm (Real.sqrt_pos.mpr Real.pi_pos)
        nlinarith
      unfold siegertRate
      rw [ha0_eq, hb0, hb1]
      refine inv_strictAnti₀ hd0_pos ?_
      have hfac : 0 < tau_m * Real.sqrt Real.pi := mul_pos htm (Real.sqrt_pos.mpr Real.pi_pos)
      nlinarith
    · intro c mu hc
      have hc_ne : c ≠ 0 := ne_of_gt hc
      unfold siegertRate
      have h1 : (c * Vr - c * mu) / (c * sigma) = (Vr - mu) / sigma := by
        field_simp [hc_ne, hsig_ne]
      have h2 : (c * Theta - c * mu) / (c * sigma) = (Theta - mu) / sigma := by
        field_simp [hc_ne, hsig_ne]
      rw [h1, h2]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro n Phi nu
      constructor
      · intro h
        ext i
        have hi := congrFun h i
        simp only [Pi.zero_apply] at hi
        linarith
      · intro h
        ext i
        simp [h]
    · intro lam h hh
      constructor
      · intro hexp
        have hneg : (lam - 1) * h < 0 := by
          have := Real.log_lt_log (Real.exp_pos _) hexp
          rwa [Real.log_exp, Real.log_one] at this
        nlinarith
      · intro hlt
        have hneg : (lam - 1) * h < 0 := mul_neg_of_neg_of_pos (by linarith) hh
        have := Real.exp_lt_exp.mpr hneg
        rwa [Real.exp_zero] at this
    · intro G
      simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    · intro G lam v htr hdet hv hmul
      have htr' : G 0 0 + G 1 1 < 2 := by
        simp only [Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq] at htr; linarith
      have hdet' : G 0 0 + G 1 1 < 1 + (G 0 0 * G 1 1 - G 0 1 * G 1 0) := by
        simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
          Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at hdet
        linarith
      have h0 : G 0 0 * v 0 + G 0 1 * v 1 = lam * v 0 := by
        have h := congrFun hmul 0
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
      have h1 : G 1 0 * v 0 + G 1 1 * v 1 = lam * v 1 := by
        have h := congrFun hmul 1
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
      have hchar : (lam - G 0 0) * (lam - G 1 1) - G 0 1 * G 1 0 = 0 := by
        have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
          by_contra hboth
          push Not at hboth
          apply hv
          ext i; fin_cases i
          · exact hboth.1
          · exact hboth.2
        have hprod0 : ((lam - G 0 0) * (lam - G 1 1) - G 0 1 * G 1 0) * v 0 = 0 := by
          have ha : (lam - G 0 0) * v 0 = G 0 1 * v 1 := by linarith
          have hb : (lam - G 1 1) * v 1 = G 1 0 * v 0 := by linarith
          calc ((lam - G 0 0) * (lam - G 1 1) - G 0 1 * G 1 0) * v 0
              = (lam - G 1 1) * ((lam - G 0 0) * v 0) - G 0 1 * (G 1 0 * v 0) := by ring
            _ = (lam - G 1 1) * (G 0 1 * v 1) - G 0 1 * ((lam - G 1 1) * v 1) := by rw [ha, ← hb]
            _ = 0 := by ring
        have hprod1 : ((lam - G 0 0) * (lam - G 1 1) - G 0 1 * G 1 0) * v 1 = 0 := by
          have ha : (lam - G 0 0) * v 0 = G 0 1 * v 1 := by linarith
          have hb : (lam - G 1 1) * v 1 = G 1 0 * v 0 := by linarith
          calc ((lam - G 0 0) * (lam - G 1 1) - G 0 1 * G 1 0) * v 1
              = (lam - G 0 0) * ((lam - G 1 1) * v 1) - G 1 0 * (G 0 1 * v 1) := by ring
            _ = (lam - G 0 0) * (G 1 0 * v 0) - G 1 0 * ((lam - G 0 0) * v 0) := by rw [hb, ← ha]
            _ = 0 := by ring
        rcases hv_or with hv0 | hv1
        · exact (mul_eq_zero.mp hprod0).resolve_right hv0
        · exact (mul_eq_zero.mp hprod1).resolve_right hv1
      by_contra hge
      push Not at hge
      have hmu : 0 ≤ lam - 1 := by linarith
      have hpoly : (lam - 1) ^ 2 + (2 - (G 0 0 + G 1 1)) * (lam - 1) +
          (1 - (G 0 0 + G 1 1) + (G 0 0 * G 1 1 - G 0 1 * G 1 0)) = 0 := by
        linarith
      nlinarith [sq_nonneg (lam - 1)]
  · intro wEE wEI wIE wII cE cI chi chiI hwEI hwII hcE hcI
    dsimp only
    have hdet_eq :
        (eiCoupledGain wEE wEI wIE wII cE cI chi chiI - 1).det =
        (eiCoupledGain wEE wEI wIE wII cE cI 0 chiI - 1).det +
          chi * (wEI * cI * chiI - (1 + wII) * cE) := by
      simp only [eiCoupledGain, Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    refine ⟨hdet_eq, ?_, ?_⟩
    · intro hlt hd0
      have hden_pos : 0 < (1 + wII) * cE - wEI * cI * chiI := by
        have h := (lt_div_iff₀ (mul_pos hwEI hcI)).mp hlt
        linarith
      have hden_ne : (1 + wII) * cE - wEI * cI * chiI ≠ 0 := ne_of_gt hden_pos
      refine ⟨div_pos hd0 hden_pos, ?_, ?_⟩
      · have hsn : (eiCoupledGain wEE wEI wIE wII cE cI
            ((eiCoupledGain wEE wEI wIE wII cE cI 0 chiI - 1).det /
              ((1 + wII) * cE - wEI * cI * chiI)) chiI - 1).det =
          (eiCoupledGain wEE wEI wIE wII cE cI 0 chiI - 1).det +
            ((eiCoupledGain wEE wEI wIE wII cE cI 0 chiI - 1).det /
              ((1 + wII) * cE - wEI * cI * chiI)) * (wEI * cI * chiI - (1 + wII) * cE) := by
          simp only [eiCoupledGain, Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
            Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
            Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [hsn]
        field_simp [hden_ne]
        ring
      · intro chi' hchi'
        have hdet' : (eiCoupledGain wEE wEI wIE wII cE cI chi' chiI - 1).det =
            (eiCoupledGain wEE wEI wIE wII cE cI 0 chiI - 1).det +
              chi' * (wEI * cI * chiI - (1 + wII) * cE) := by
          simp only [eiCoupledGain, Matrix.det_fin_two, Matrix.sub_apply, Matrix.one_apply_eq,
            Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
            Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [hdet']
        have hmul := (div_lt_iff₀ hden_pos).mp hchi'
        nlinarith
    · intro hgt _ hchi
      have hslope_pos : 0 < wEI * cI * chiI - (1 + wII) * cE := by
        have h := (div_lt_iff₀ (mul_pos hwEI hcI)).mp hgt
        linarith
      nlinarith
  · refine ⟨?_, ?_⟩
    · intro n K K' hn hK hK'
      have hiff : indegreeRatioProp K K' ↔ ∃ c : ℝ, 0 < c ∧ ∀ i j, K i j = c * K' i j := by
        constructor
        · intro hprop
          let z : Fin n := ⟨0, hn⟩
          refine ⟨K z z / K' z z, div_pos (hK z z) (hK' z z), fun i j => ?_⟩
          have h := hprop i j z z
          have hKzz : K z z ≠ 0 := ne_of_gt (hK z z)
          have hK'zz : K' z z ≠ 0 := ne_of_gt (hK' z z)
          field_simp [hKzz, hK'zz] at h ⊢
          linarith
        · rintro ⟨c, hc, hmul⟩ i j k l
          rw [hmul i j, hmul k l, mul_div_mul_left _ _ (ne_of_gt hc)]
      refine ⟨hiff, ?_⟩
      intro hprop isE i
      rcases hiff.mp hprop with ⟨c, hc, hmul⟩
      have hnum : (∑ j : Fin n, if isE j then K i j else 0) =
          c * ∑ j : Fin n, if isE j then K' i j else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hmul i j]
      have hden : (∑ j : Fin n, if isE j then 0 else K i j) =
          c * ∑ j : Fin n, if isE j then 0 else K' i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hmul i j]
      rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt hc)]
    · refine ⟨by norm_num, by decide, ?_, ?_, ?_, ?_⟩
      · rw [Real.sq_sqrt (by positivity)]; field_simp [ne_of_gt Real.pi_pos]
      · unfold extDrive6E; norm_num
      · unfold extDrive6E; norm_num
      · unfold extDrive6E; norm_num

/-! ## Theorem 3: Gain matrix erratum (`e024`-`e025`) & Bellman-Ford critical spectral bound -/

private lemma hasDerivAt_update_sum {n : ℕ} (a nu : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun x => ∑ k : Fin n, a k * Function.update nu j x k) (a j) (nu j) := by
  have hrew : (fun x => ∑ k : Fin n, a k * Function.update nu j x k) =
      fun x => a j * x + ∑ k ∈ Finset.univ.erase j, a k * nu k := by
    ext x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrew]
  simpa using ((hasDerivAt_id (nu j)).const_mul (a j)).add_const
    (∑ k ∈ Finset.univ.erase j, a k * nu k)

private lemma fin_cyclic_shift_prod {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) :
    (∏ r : Fin k, f ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩) = ∏ r : Fin k, f r := by
  let e : Fin k ≃ Fin k :=
    { toFun := fun r => ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩
      invFun := fun r => ⟨(r.val + k - 1) % k, Nat.mod_lt _ hk⟩
      left_inv := fun r => by
        ext
        change ((r.val + 1) % k + k - 1) % k = r.val
        by_cases h : r.val + 1 < k
        · rw [Nat.mod_eq_of_lt h]
          have h1 : r.val + 1 + k - 1 = r.val + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        · have heq : r.val + 1 = k := by omega
          rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
          omega
      right_inv := fun r => by
        ext
        change ((r.val + k - 1) % k + 1) % k = r.val
        by_cases h : r.val = 0
        · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
          have h1 : k - 1 + 1 = k := by omega
          rw [h1, Nat.mod_self]
        · have h1 : r.val + k - 1 = (r.val - 1) + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r.val - 1 < k)]
          have h2 : r.val - 1 + 1 = r.val := by omega
          rw [h2, Nat.mod_eq_of_lt r.isLt] }
  exact Fintype.prod_equiv e (fun r => f (e r)) f (fun _ => rfl)

theorem solution_gain_matrix_erratum_and_bellman_ford_cycle_bound :
    StatementGainMatrixErratumAndBellmanFordCycleBound := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n tau_m K J mu_ext var_ext nu i j
    refine ⟨?_, ?_⟩
    · unfold inputMean
      have h := ((hasDerivAt_update_sum (fun k => K i k * J i k) nu j).const_mul tau_m).add_const (mu_ext i)
      exact h.congr_deriv (by ring)
    · unfold inputVar
      have h := ((hasDerivAt_update_sum (fun k => K i k * J i k ^ 2) nu j).const_mul tau_m).add_const (var_ext i)
      exact h.congr_deriv (by ring)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro tau_m K J s_mu s_var c hc
      have hc_ne : c ≠ 0 := ne_of_gt hc
      unfold gainExact
      field_simp [hc_ne]
    · intro tau_m K J
      unfold gainPrintedE024; ring
    · intro tau_m K J c htm hK hJ hc hne
      unfold gainPrintedE024
      rw [abs_of_pos (mul_pos hc hJ), abs_of_pos hJ]
      have hdiff : K * (c * J) * (tau_m * K * (c * J)) + K * (c * J) ^ 2 * (tau_m * K * (c * J) ^ 2) -
          (K * J * (tau_m * K * J) + K * J ^ 2 * (tau_m * K * J ^ 2)) =
          tau_m * K ^ 2 * J ^ 2 * (c - 1) * (c + 1) * (1 + J ^ 2 * (c ^ 2 + 1)) := by ring
      intro heq
      have hzero : tau_m * K ^ 2 * J ^ 2 * (c - 1) * (c + 1) * (1 + J ^ 2 * (c ^ 2 + 1)) = 0 := by
        linarith
      have h1 : 0 < tau_m * K ^ 2 * J ^ 2 := by positivity
      have h2 : 0 < c + 1 := by linarith
      have h3 : 0 < 1 + J ^ 2 * (c ^ 2 + 1) := by positivity
      have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr hne
      have hprod_ne : tau_m * K ^ 2 * J ^ 2 * (c - 1) * (c + 1) * (1 + J ^ 2 * (c ^ 2 + 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (ne_of_gt h1) hc1) (ne_of_gt h2)) (ne_of_gt h3)
      exact hprod_ne hzero
    · intro tau_m K J htm hK
      refine ⟨?_, ?_⟩
      · intro hm1 hneg
        unfold gainPrintedE024
        rw [abs_of_neg hneg]
        have hfac : K * -J * (tau_m * K * J) + K * J ^ 2 * (tau_m * K * J ^ 2) =
            tau_m * K ^ 2 * J ^ 2 * (J ^ 2 - 1) := by ring
        rw [hfac]
        have hsq : J ^ 2 < 1 := by nlinarith
        have hpos : 0 < tau_m * K ^ 2 * J ^ 2 :=
          mul_pos (mul_pos htm (sq_pos_of_pos hK)) (sq_pos_of_neg hneg)
        nlinarith
      · intro hlt
        unfold gainPrintedE024
        rw [abs_of_neg (by linarith : J < 0)]
        have hfac : K * -J * (tau_m * K * J) + K * J ^ 2 * (tau_m * K * J ^ 2) =
            tau_m * K ^ 2 * J ^ 2 * (J ^ 2 - 1) := by ring
        rw [hfac]
        have hsq : 1 < J ^ 2 := by nlinarith
        have hpos : 0 < tau_m * K ^ 2 * J ^ 2 :=
          mul_pos (mul_pos htm (sq_pos_of_pos hK)) (sq_pos_of_neg (by linarith))
        nlinarith
    · unfold gainPrintedE024; norm_num
  · refine ⟨?_, ?_⟩
    · intro k w hw
      have hprod_ne : ∏ r : Fin k, w r ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ => ne_of_gt (hw r)
      rw [Real.log_prod (fun r _ => ne_of_gt (hw r)), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold edgeDist
      rw [one_div, Real.log_inv]
    · intro N k hk G' lam v cyc hlam hG' hv hsub
      dsimp only
      set g : Fin k → ℝ := fun r => G' (cyc r) (cyc ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩)
      intro hg
      have hstep : ∀ r : Fin k,
          g r * v (cyc ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩) ≤ lam * v (cyc r) := by
        intro r
        set j0 := cyc ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩
        have hle1 : G' (cyc r) j0 * v j0 ≤ ∑ j : Fin N, G' (cyc r) j * v j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (hG' (cyc r) j) (le_of_lt (hv j)))
            (Finset.mem_univ j0)
        exact le_trans hle1 (hsub (cyc r))
      have hprod_le : (∏ r : Fin k, g r * v (cyc ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩)) ≤
          ∏ r : Fin k, (lam * v (cyc r)) :=
        Finset.prod_le_prod (fun r _ => mul_nonneg (le_of_lt (hg r)) (le_of_lt (hv _)))
          (fun r _ => hstep r)
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          fin_cyclic_shift_prod hk (fun r => v (cyc r)),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_le
      have hv_prod_pos : 0 < ∏ r : Fin k, v (cyc r) :=
        Finset.prod_pos fun r _ => hv (cyc r)
      have hbound : ∏ r : Fin k, g r ≤ lam ^ k := le_of_mul_le_mul_right hprod_le hv_prod_pos
      have hprod_g_pos : 0 < ∏ r : Fin k, g r := Finset.prod_pos fun r _ => hg r
      have hsum_eq : ∑ r : Fin k, edgeDist (g r) = -Real.log (∏ r : Fin k, g r) := by
        rw [Real.log_prod (fun r _ => ne_of_gt (hg r)), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => by unfold edgeDist; rw [one_div, Real.log_inv]
      have hlog_le : Real.log (∏ r : Fin k, g r) ≤ (k : ℝ) * Real.log lam := by
        have h := Real.log_le_log hprod_g_pos hbound
        rwa [Real.log_pow] at h
      refine ⟨hbound, by linarith, ?_⟩
      intro hlam1
      have hlog0 : Real.log (∏ r : Fin k, g r) ≤ 0 := by
        rw [hlam1, Real.log_one, mul_zero] at hlog_le
        exact hlog_le
      change 0 ≤ ∑ r : Fin k, edgeDist (g r)
      linarith
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp only [edgeDist, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_div, Real.log_inv, neg_lt_zero]
      exact Real.log_pos (by norm_num)
    · simp only [edgeDist, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        one_div, inv_inv, Real.log_inv]
      ring
    · intro lam hlam
      have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
      have hsum : edgeDist (lam * (2 : ℝ)) + edgeDist (lam * (1 / 2 : ℝ)) = -2 * Real.log lam := by
        unfold edgeDist
        rw [one_div, one_div, Real.log_inv, Real.log_inv,
            Real.log_mul (ne_of_gt hlam_pos) (by norm_num),
            Real.log_mul (ne_of_gt hlam_pos) (by norm_num)]
        have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
        rw [hhalf]; ring
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hsum]
      exact ⟨rfl, by linarith [Real.log_pos hlam]⟩
    · simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · simp only [edgeDist, Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
      rw [one_div, Real.log_inv]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
    · simp only [edgeDist, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      rw [one_div, Real.log_inv]
      linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]

/-! ## Theorem 4: Temporal hierarchy erratum (`e018`-`e019`), Hodge minimizer & `e020` audit -/

private lemma sum_antisym_zero {n : ℕ} (tau : Fin n → Fin n → ℝ)
    (hanti : ∀ A B, tau B A = -tau A B) :
    (∑ A : Fin n, ∑ B : Fin n, tau A B) = 0 := by
  have hswap : (∑ A : Fin n, ∑ B : Fin n, tau A B) = -(∑ A : Fin n, ∑ B : Fin n, tau A B) := by
    calc (∑ A : Fin n, ∑ B : Fin n, tau A B)
        = ∑ B : Fin n, ∑ A : Fin n, tau A B := Finset.sum_comm
      _ = ∑ B : Fin n, ∑ A : Fin n, -tau B A := by
          refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
          linarith [hanti A B]
      _ = -(∑ B : Fin n, ∑ A : Fin n, tau B A) := by
          simp only [Finset.sum_neg_distrib]
  linarith

theorem solution_temporal_hierarchy_erratum_and_hodge_solution :
    StatementTemporalHierarchyErratumAndHodgeSolution := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro n h₁ h₂ tau
      have hval : ∀ h : Fin n → ℝ, tempObjPrinted h tau = -(∑ A : Fin n, ∑ B : Fin n, tau A B) := by
        intro h
        unfold tempObjPrinted tempDev
        have hsplit : (∑ A : Fin n, ∑ B : Fin n, (h A - h B - tau A B)) =
            (∑ A : Fin n, ∑ B : Fin n, h A) - (∑ A : Fin n, ∑ B : Fin n, h B) -
              (∑ A : Fin n, ∑ B : Fin n, tau A B) := by
          simp only [Finset.sum_sub_distrib]
        rw [hsplit]
        have hcancel : (∑ A : Fin n, ∑ B : Fin n, h A) = ∑ A : Fin n, ∑ B : Fin n, h B := by
          rw [Finset.sum_comm]
        linarith
      rw [hval h₁, hval h₂]
      exact ⟨rfl, rfl⟩
    · intro n h tau hanti
      have hval : tempObjPrinted h tau = -(∑ A : Fin n, ∑ B : Fin n, tau A B) := by
        unfold tempObjPrinted tempDev
        simp only [Finset.sum_sub_distrib]
        have hcancel : (∑ A : Fin n, ∑ B : Fin n, h A) = ∑ A : Fin n, ∑ B : Fin n, h B := by
          rw [Finset.sum_comm]
        linarith
      rw [hval, sum_antisym_zero tau hanti, neg_zero]
    · intro n tau M hn
      let C : ℝ := ∑ A : Fin n, ∑ B : Fin n, if A.val < B.val then tau A B else 0
      let c : ℝ := |M| + |C| + 1
      let h : Fin n → ℝ := fun i => if i.val = 0 then -c else 0
      refine ⟨h, ?_⟩
      have heval : tempObjUpper h tau = -(((n : ℝ) - 1) * c) - C := by
        unfold tempObjUpper tempDev
        have hsplit : (∑ A : Fin n, ∑ B : Fin n, if A.val < B.val then h A - h B - tau A B else 0) =
            (∑ A : Fin n, ∑ B : Fin n, if A.val < B.val then h A - h B else 0) - C := by
          dsimp only [C]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun B _ => by split_ifs <;> ring
        rw [hsplit]
        let hz : Fin n := ⟨0, by omega⟩
        have hrow : ∀ A : Fin n,
            (∑ B : Fin n, if A.val < B.val then h A - h B else 0) =
              if A = hz then -(((n : ℝ) - 1) * c) else 0 := by
          intro A
          by_cases hA : A = hz
          · subst hA
            simp only [↓reduceIte]
            have hterm : ∀ B : Fin n,
                (if (hz : Fin n).val < B.val then h hz - h B else 0) =
                  if B = hz then 0 else -c := by
              intro B
              by_cases hB : B = hz
              · subst hB; simp [hz]
              · have hBpos : 0 < B.val := Nat.pos_of_ne_zero (fun h0 => hB (Fin.ext h0))
                have hBne : B.val ≠ 0 := Nat.ne_of_gt hBpos
                simp [hz, h, hB, hBpos, hBne]
            simp_rw [hterm]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ hz)]
            simp only [↓reduceIte, zero_add]
            have herase : (∑ B ∈ Finset.univ.erase hz, if B = hz then (0 : ℝ) else -c) =
                ∑ _B ∈ Finset.univ.erase hz, (-c) :=
              Finset.sum_congr rfl fun B hB => by rw [if_neg (Finset.ne_of_mem_erase hB)]
            rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ hz),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n)]
            push_cast; ring
          · rw [if_neg hA]
            refine Finset.sum_eq_zero fun B _ => ?_
            split_ifs with hlt
            · have hApos : A.val ≠ 0 := fun h0 => hA (Fin.ext h0)
              have hBpos : B.val ≠ 0 := by omega
              simp [h, hApos, hBpos]
            · rfl
        simp_rw [hrow]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [heval]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hc_pos : 0 < c := by dsimp only [c]; linarith [abs_nonneg M, abs_nonneg C]
      have h1 : c ≤ ((n : ℝ) - 1) * c := by nlinarith
      have hM : -|M| ≤ M := neg_abs_le M
      have hC : -C ≤ |C| := neg_le_abs C
      have hc_def : c = |M| + |C| + 1 := rfl
      linarith
  · intro n tau hn hanti
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hsum_hstar : ∑ A : Fin n, hodgeLevel tau A = 0 := by
      unfold hodgeLevel
      rw [← Finset.mul_sum, sum_antisym_zero tau hanti, mul_zero]
    refine ⟨hsum_hstar, ?_, ?_⟩
    · intro h
      set hbar := (1 / (n : ℝ)) * ∑ A : Fin n, h A
      set d : Fin n → ℝ := fun A => h A - hbar - hodgeLevel tau A
      set r : Fin n → Fin n → ℝ := fun A B => hodgeLevel tau A - hodgeLevel tau B - tau A B
      have hsum_d : ∑ A : Fin n, d A = 0 := by
        dsimp only [d]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsum_hstar, sub_zero]
        dsimp only [hbar]
        field_simp [hn_ne]
        ring
      have hr_anti : ∀ A B, r B A = -r A B := fun A B => by
        dsimp only [r]; linarith [hanti A B]
      have hr_row : ∀ A : Fin n, ∑ B : Fin n, r A B = 0 := by
        intro A
        dsimp only [r]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsum_hstar, sub_zero]
        unfold hodgeLevel
        field_simp [hn_ne]
        ring
      have hcross : ∑ A : Fin n, ∑ B : Fin n, (d A - d B) * r A B = 0 := by
        have h1 : (∑ A : Fin n, ∑ B : Fin n, (d A - d B) * r A B) =
            (∑ A : Fin n, ∑ B : Fin n, d A * r A B) - (∑ A : Fin n, ∑ B : Fin n, d B * r A B) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun B _ => by ring
        have h2 : ∑ A : Fin n, ∑ B : Fin n, d A * r A B = 0 := by
          refine Finset.sum_eq_zero fun A _ => ?_
          rw [← Finset.mul_sum, hr_row A, mul_zero]
        have h3 : ∑ A : Fin n, ∑ B : Fin n, d B * r A B = 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun B _ => ?_
          have hrew : (∑ A : Fin n, d B * r A B) = -d B * ∑ A : Fin n, r B A := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun A _ => by rw [hr_anti B A]; ring
          rw [hrew, hr_row B, mul_zero]
        rw [h1, h2, h3, sub_zero]
      have hquad : ∑ A : Fin n, ∑ B : Fin n, (d A - d B) ^ 2 =
          2 * (n : ℝ) * ∑ A : Fin n, (d A) ^ 2 := by
        have h1 : (∑ A : Fin n, ∑ B : Fin n, (d A - d B) ^ 2) =
            (∑ A : Fin n, ∑ B : Fin n, (d A) ^ 2) +
            (∑ A : Fin n, ∑ B : Fin n, (d B) ^ 2) -
            2 * (∑ A : Fin n, ∑ B : Fin n, d A * d B) := by
          have hsplit : ∀ A B : Fin n, (d A - d B) ^ 2 = ((d A) ^ 2 + (d B) ^ 2) - 2 * (d A * d B) :=
            fun _ _ => by ring
          simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsq1 : (∑ A : Fin n, ∑ _B : Fin n, (d A) ^ 2) = (n : ℝ) * ∑ A : Fin n, (d A) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
        have hsq2 : (∑ _A : Fin n, ∑ B : Fin n, (d B) ^ 2) = (n : ℝ) * ∑ A : Fin n, (d A) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hbilin : (∑ A : Fin n, ∑ B : Fin n, d A * d B) = 0 := by
          simp_rw [← Finset.mul_sum, hsum_d, mul_zero, Finset.sum_const_zero]
        rw [h1, hsq1, hsq2, hbilin]; ring
      have hpyth : tempObjLS h tau = tempObjLS (hodgeLevel tau) tau +
          2 * (n : ℝ) * ∑ A : Fin n, (d A) ^ 2 := by
        unfold tempObjLS tempDev
        have hstep : ∀ A B : Fin n, (h A - h B - tau A B) ^ 2 =
            (r A B) ^ 2 + (d A - d B) ^ 2 + 2 * ((d A - d B) * r A B) := by
          intro A B; dsimp only [d, r]; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hquad, hcross]
        dsimp only [r]
        ring
      have hsum_nonneg : 0 ≤ ∑ A : Fin n, (d A) ^ 2 :=
        Finset.sum_nonneg fun A _ => sq_nonneg (d A)
      refine ⟨hpyth, by nlinarith, ?_, ?_⟩
      · constructor
        · intro heq
          have hzero : ∑ A : Fin n, (d A) ^ 2 = 0 := by nlinarith
          have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun A _ => sq_nonneg (d A))).mp hzero
          refine ⟨hbar, fun A => ?_⟩
          have hd0 : d A = 0 := sq_eq_zero_iff.mp (hall A (Finset.mem_univ A))
          dsimp only [d] at hd0
          linarith
        · rintro ⟨c, hc⟩
          have hcbar : hbar = c := by
            dsimp only [hbar]
            simp_rw [hc, Finset.sum_add_distrib, hsum_hstar, zero_add,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_ne]
          have hzero : ∑ A : Fin n, (d A) ^ 2 = 0 :=
            Finset.sum_eq_zero fun A _ => by dsimp only [d]; rw [hc A, hcbar]; ring
          rw [hpyth, hzero, mul_zero, add_zero]
      · intro c
        unfold tempObjLS tempDev
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => by ring
    · intro g hg
      have hlev : ∀ A : Fin n, hodgeLevel tau A = g A - (1 / (n : ℝ)) * ∑ B : Fin n, g B := by
        intro A
        unfold hodgeLevel
        simp_rw [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp [hn_ne]
      refine ⟨?_, hlev⟩
      unfold tempObjLS tempDev
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ => ?_
      rw [hlev A, hlev B, hg A B]; ring
  · intro x hmin hmax c _
    have h1 : (x + c) - (hmin + c) = x - hmin := by ring
    have h2 : (hmax + c) - (hmin + c) = hmax - hmin := by ring
    rw [h1, h2]
  · refine ⟨?_, ?_, ?_⟩
    · intro n K J r hK hr
      have habs_term : ∀ j : Fin n, |K j * J j * r j| = K j * |J j| * r j := by
        intro j
        rw [abs_mul, abs_mul, abs_of_nonneg (hK j), abs_of_nonneg (hr j)]
      refine ⟨?_, ?_⟩
      · unfold signedSynCurrent unsignedSynCurrent
        calc |∑ j : Fin n, K j * J j * r j|
            ≤ ∑ j : Fin n, |K j * J j * r j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, K j * |J j| * r j := Finset.sum_congr rfl fun j _ => habs_term j
      · rintro ⟨jE, hjE⟩ ⟨jI, hjI⟩
        have hne : jE ≠ jI := fun heq => by subst heq; linarith
        set a := K jE * J jE * r jE
        set b := K jI * J jI * r jI
        set S := (Finset.univ.erase jE).erase jI
        have hjI_mem : jI ∈ Finset.univ.erase jE := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        have hsplit1 : signedSynCurrent K J r = (a + b) + ∑ j ∈ S, K j * J j * r j := by
          unfold signedSynCurrent
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jE),
              ← Finset.add_sum_erase _ _ hjI_mem]
          ring
        have hsplit2 : unsignedSynCurrent K J r =
            (|a| + |b|) + ∑ j ∈ S, |K j * J j * r j| := by
          unfold unsignedSynCurrent
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jE),
              ← Finset.add_sum_erase _ _ hjI_mem]
          have h1 : K jE * |J jE| * r jE = |a| := (habs_term jE).symm
          have h2 : K jI * |J jI| * r jI = |b| := (habs_term jI).symm
          rw [h1, h2, add_assoc]
          congr 1; congr 1
          exact Finset.sum_congr rfl fun j _ => (habs_term j).symm
        have hab_lt : |a + b| < |a| + |b| := by
          rw [abs_of_pos hjE, abs_of_neg hjI]
          rw [abs_lt]
          constructor <;> linarith
        have hrest : |∑ j ∈ S, K j * J j * r j| ≤ ∑ j ∈ S, |K j * J j * r j| :=
          Finset.abs_sum_le_sum_abs _ _
        rw [hsplit1, hsplit2]
        have htri := abs_add_le (a + b) (∑ j ∈ S, K j * J j * r j)
        linarith
    · intro IE hIE
      refine ⟨?_, ?_⟩
      · unfold signedSynCurrent
        simp [Fin.sum_univ_two]
      · unfold unsignedSynCurrent
        simp [Fin.sum_univ_two, abs_of_pos hIE, abs_neg]
        ring
    · intro tau_s hts
      exact ⟨by simp, integral_Ioi_exp_neg_div hts⟩

/-! ## Theorem 5: Balloon hemodynamic BOLD model & omitted `k = 3` FWHM audit (`e021`-`e023`) -/

private lemma integrableOn_pow_mul_exp_neg_Ioi (k : ℕ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u)) (Set.Ioi 0)
      MeasureTheory.volume := by
  have hcont : Continuous (fun u : ℝ => u ^ k * Real.exp (-u)) := by fun_prop
  have hbigO : (fun u : ℝ => u ^ k * Real.exp (-u)) =O[Filter.atTop]
      fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u) := by
    have ht : Filter.Tendsto (fun u : ℝ => u ^ k * Real.exp (-(1 / 2 : ℝ) * u))
        Filter.atTop (nhds 0) := by
      have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
      have h2 : Filter.Tendsto (fun u : ℝ => (1 / 2 : ℝ) * u) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
      have h3 := (h1.comp h2).const_mul ((2 : ℝ) ^ k)
      have hrew : (fun u : ℝ => (2 : ℝ) ^ k * (((1 / 2 : ℝ) * u) ^ k * Real.exp (-((1 / 2 : ℝ) * u)))) =
          fun u : ℝ => u ^ k * Real.exp (-(1 / 2 : ℝ) * u) := by
        ext u
        have h1 : (2 : ℝ) ^ k * ((1 / 2 : ℝ) * u) ^ k = u ^ k := by
          rw [← mul_pow]; congr 1; ring
        calc (2 : ℝ) ^ k * (((1 / 2 : ℝ) * u) ^ k * Real.exp (-((1 / 2 : ℝ) * u)))
            = ((2 : ℝ) ^ k * ((1 / 2 : ℝ) * u) ^ k) * Real.exp (-(1 / 2 : ℝ) * u) := by
              rw [← mul_assoc]; congr 2; ring
          _ = u ^ k * Real.exp (-(1 / 2 : ℝ) * u) := by rw [h1]
      have h3' : Filter.Tendsto
          (fun u : ℝ => (2 : ℝ) ^ k * (((1 / 2 : ℝ) * u) ^ k * Real.exp (-((1 / 2 : ℝ) * u))))
          Filter.atTop (nhds 0) := by
        simpa [mul_zero] using h3
      rwa [hrew] at h3'
    rw [Asymptotics.isBigO_iff]
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    refine ⟨1, Filter.eventually_atTop.mpr ⟨max M 0, fun u hu => ?_⟩⟩
    have huM : M ≤ u := le_trans (le_max_left _ _) hu
    have hu0 : 0 ≤ u := le_trans (le_max_right _ _) hu
    have hball : ‖u ^ k * Real.exp (-(1 / 2 : ℝ) * u)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hM u huM
    have hpos_e : 0 < Real.exp (-(1 / 2 : ℝ) * u) := Real.exp_pos _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos_e, one_mul,
        abs_of_nonneg (mul_nonneg (pow_nonneg hu0 k) (le_of_lt (Real.exp_pos _)))]
    have hsplit : Real.exp (-u) = Real.exp (-(1 / 2 : ℝ) * u) * Real.exp (-(1 / 2 : ℝ) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    have hle1 : u ^ k * Real.exp (-(1 / 2 : ℝ) * u) ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu0 k) (le_of_lt hpos_e))] at hball
      linarith
    nlinarith
  have hint_dom : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u)) (Set.Ioi 0)
      MeasureTheory.volume := integrableOn_exp_mul_Ioi (by norm_num) 0
  have hint_tail : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u)) (Set.Ioi 0)
      MeasureTheory.volume := by
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hbigO
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hc
    set R' := max R 1
    have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u)) (Set.Ioc 0 R')
        MeasureTheory.volume :=
      hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h2 : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ k * Real.exp (-u)) (Set.Ioi R')
        MeasureTheory.volume := by
      refine (hint_dom.mono_set (Set.Ioi_subset_Ioi (le_of_lt hR'_pos))).norm.const_mul c |>.mono'
        hcont.aestronglyMeasurable ?_
      refine (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_
      exact hR u (le_trans (le_max_left R 1) (le_of_lt hu))
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 R' ∪ Set.Ioi R' :=
      (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hR'_pos)).symm
    rw [hunion]
    exact h1.union h2
  exact hint_tail

private lemma integral_Ioi_pow_mul_exp_neg (k : ℕ) :
    (∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-u)) = (k.factorial : ℝ) := by
  induction k with
  | zero =>
    simpa [Nat.factorial, pow_zero, one_mul, div_one] using integral_Ioi_exp_neg_div zero_lt_one
  | succ k ih =>
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun x : ℝ => -x ^ (k + 1) * Real.exp (-x))
          (u ^ (k + 1) * Real.exp (-u) - ((k + 1 : ℕ) : ℝ) * (u ^ k * Real.exp (-u))) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ => -x ^ (k + 1)) (-(((k + 1 : ℕ) : ℝ) * u ^ k)) u :=
        (hasDerivAt_pow (k + 1) u).neg
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
        (hasDerivAt_id u).neg.exp
      refine (h1.mul h2).congr_deriv ?_
      push_cast; ring
    have hint : MeasureTheory.IntegrableOn
        (fun u : ℝ => u ^ (k + 1) * Real.exp (-u) - ((k + 1 : ℕ) : ℝ) * (u ^ k * Real.exp (-u)))
        (Set.Ioi 0) MeasureTheory.volume :=
      (integrableOn_pow_mul_exp_neg_Ioi (k + 1)).sub
        ((integrableOn_pow_mul_exp_neg_Ioi k).const_mul _)
    have htend : Filter.Tendsto (fun x : ℝ => -x ^ (k + 1) * Real.exp (-x)) Filter.atTop (nhds 0) := by
      have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).neg
      simpa [neg_mul] using h
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simp only [zero_pow (Nat.succ_ne_zero k), neg_zero, zero_mul, sub_zero] at hftc
    rw [MeasureTheory.integral_sub (integrableOn_pow_mul_exp_neg_Ioi (k + 1))
          ((integrableOn_pow_mul_exp_neg_Ioi k).const_mul _),
        MeasureTheory.integral_const_mul, ih] at hftc
    rw [Nat.factorial_succ, Nat.cast_mul]
    linarith

private lemma exp_quarter_approx {y : ℝ} (hy : |y| ≤ 4) :
    let q := y / 4
    let p := ∑ m ∈ Finset.range 9, q ^ m / (m.factorial : ℝ)
    (p - (1 / 10000 : ℝ)) ^ 4 ≤ Real.exp y ∧
    Real.exp y ≤ (p + (1 / 10000 : ℝ)) ^ 4 := by
  dsimp only
  set q := y / 4
  set p := ∑ m ∈ Finset.range 9, q ^ m / (m.factorial : ℝ)
  have hq : |q| ≤ 1 := by
    dsimp only [q]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hb := Real.exp_bound hq (n := 9) (by norm_num)
  have herr : |q| ^ 9 * (((9 : ℕ).succ : ℝ) / (((9 : ℕ).factorial : ℝ) * (9 : ℕ))) ≤ 1 / 10000 := by
    have hq9 : |q| ^ 9 ≤ 1 := pow_le_one₀ (abs_nonneg q) hq
    have hfac : (((9 : ℕ).succ : ℝ) / (((9 : ℕ).factorial : ℝ) * (9 : ℕ))) ≤ 1 / 10000 := by
      norm_num [Nat.factorial]
    nlinarith [abs_nonneg q]
  have habs_le : |Real.exp q - p| ≤ 1 / 10000 := le_trans hb herr
  have hlo : p - 1 / 10000 ≤ Real.exp q := by linarith [(abs_le.mp habs_le).1]
  have hhi : Real.exp q ≤ p + 1 / 10000 := by linarith [(abs_le.mp habs_le).2]
  have hpow_eq : Real.exp y = (Real.exp q) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [q]; ring
  have hlo_nonneg : 0 ≤ p - 1 / 10000 := by
    have hge : Real.exp (-1) ≤ Real.exp q := Real.exp_le_exp.mpr (by linarith [(abs_le.mp hq).1])
    have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hinv : (1 / 3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) he1
    linarith [(abs_le.mp habs_le).2]
  rw [hpow_eq]
  exact ⟨pow_le_pow_left₀ hlo_nonneg hlo 4, pow_le_pow_left₀ (le_of_lt (Real.exp_pos q)) hhi 4⟩

private lemma gammaShape_half_cmp_lt {k : ℕ} {u : ℝ} (hk : 1 ≤ k) (hu : 0 < u) (hbd : |u - (k : ℝ)| ≤ 4)
    (hcheck : let q := (u - (k : ℝ)) / 4
              let p := ∑ m ∈ Finset.range 9, q ^ m / (m.factorial : ℝ)
              2 * (u / (k : ℝ)) ^ k < (p - (1 / 10000 : ℝ)) ^ 4) :
    gammaShape k u < gammaShape k (k : ℝ) / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp := (exp_quarter_approx hbd).1
  have hlt : 2 * (u / (k : ℝ)) ^ k < Real.exp (u - (k : ℝ)) := lt_of_lt_of_le hcheck hexp
  unfold gammaShape
  have hmul := mul_lt_mul_of_pos_right hlt
    (mul_pos (pow_pos hk_pos k) (Real.exp_pos (-u)))
  have h1 : 2 * (u / (k : ℝ)) ^ k * ((k : ℝ) ^ k * Real.exp (-u)) = 2 * (u ^ k * Real.exp (-u)) := by
    rw [div_pow]; field_simp [ne_of_gt hk_pos]
  have h2 : Real.exp (u - (k : ℝ)) * ((k : ℝ) ^ k * Real.exp (-u)) = (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
    calc Real.exp (u - (k : ℝ)) * ((k : ℝ) ^ k * Real.exp (-u))
        = (k : ℝ) ^ k * (Real.exp (u - (k : ℝ)) * Real.exp (-u)) := by ring
      _ = (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
  rw [h1, h2] at hmul
  linarith

private lemma gammaShape_half_cmp_gt {k : ℕ} {u : ℝ} (hk : 1 ≤ k) (hbd : |u - (k : ℝ)| ≤ 4)
    (hcheck : let q := (u - (k : ℝ)) / 4
              let p := ∑ m ∈ Finset.range 9, q ^ m / (m.factorial : ℝ)
              (p + (1 / 10000 : ℝ)) ^ 4 < 2 * (u / (k : ℝ)) ^ k) :
    gammaShape k (k : ℝ) / 2 < gammaShape k u := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp := (exp_quarter_approx hbd).2
  have hlt : Real.exp (u - (k : ℝ)) < 2 * (u / (k : ℝ)) ^ k := lt_of_le_of_lt hexp hcheck
  unfold gammaShape
  have hmul := mul_lt_mul_of_pos_right hlt
    (mul_pos (pow_pos hk_pos k) (Real.exp_pos (-u)))
  have h1 : 2 * (u / (k : ℝ)) ^ k * ((k : ℝ) ^ k * Real.exp (-u)) = 2 * (u ^ k * Real.exp (-u)) := by
    rw [div_pow]; field_simp [ne_of_gt hk_pos]
  have h2 : Real.exp (u - (k : ℝ)) * ((k : ℝ) ^ k * Real.exp (-u)) = (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
    calc Real.exp (u - (k : ℝ)) * ((k : ℝ) ^ k * Real.exp (-u))
        = (k : ℝ) ^ k * (Real.exp (u - (k : ℝ)) * Real.exp (-u)) := by ring
      _ = (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
  rw [h1, h2] at hmul
  linarith

private lemma exists_root_Ioo_of_lt_gt {f : ℝ → ℝ} {a b c : ℝ}
    (hf : Continuous f) (hab : a < b) (hfa : f a < c) (hfb : c < f b) :
    ∃ u : ℝ, a < u ∧ u < b ∧ f u = c := by
  have hmem : c ∈ Set.Ioo (f a) (f b) := ⟨hfa, hfb⟩
  have hsub := intermediate_value_Ioo (le_of_lt hab) hf.continuousOn
  rcases hsub hmem with ⟨u, ⟨hu1, hu2⟩, hfu⟩
  exact ⟨u, hu1, hu2, hfu⟩

private lemma exists_root_Ioo_of_gt_lt {f : ℝ → ℝ} {a b c : ℝ}
    (hf : Continuous f) (hab : a < b) (hfa : c < f a) (hfb : f b < c) :
    ∃ u : ℝ, a < u ∧ u < b ∧ f u = c := by
  have hmem : c ∈ Set.Ioo (f b) (f a) := ⟨hfb, hfa⟩
  have hsub := intermediate_value_Ioo' (le_of_lt hab) hf.continuousOn
  rcases hsub hmem with ⟨u, ⟨hu1, hu2⟩, hfu⟩
  exact ⟨u, hu1, hu2, hfu⟩

theorem solution_balloon_hemodynamic_bold_model_and_audit :
    StatementBalloonHemodynamicBOLDModelAndAudit := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro k tau_h hk hth
      have hth_ne : tau_h ≠ 0 := ne_of_gt hth
      have hfac_nat : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
      have hfac_real : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
        exact_mod_cast hfac_nat
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := ne_of_gt hfac_pos
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      refine ⟨hfac_real, ?_, ?_, ?_, ?_⟩
      · unfold gammaKernel
        have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
          (fun u : ℝ => u ^ k * Real.exp (-u)) 0 (inv_pos.mpr hth)
        simp only [mul_zero, smul_eq_mul, inv_inv] at hcomp
        have hrew : (fun t : ℝ => (1 / ((k : ℝ) * tau_h * ((k - 1).factorial : ℝ))) *
            (t / tau_h) ^ k * Real.exp (-t / tau_h)) =
            fun t => (1 / ((k.factorial : ℝ) * tau_h)) *
              ((tau_h⁻¹ * t) ^ k * Real.exp (-(tau_h⁻¹ * t))) := by
          ext t
          rw [← hfac_real]
          have h1 : t / tau_h = tau_h⁻¹ * t := by ring
          have h2 : -t / tau_h = -(tau_h⁻¹ * t) := by ring
          rw [h1, h2]; ring
        rw [hrew, MeasureTheory.integral_const_mul, hcomp, integral_Ioi_pow_mul_exp_neg k]
        field_simp [hfac_ne, hth_ne]
      · unfold gammaKernel
        have h1 : HasDerivAt (fun t : ℝ => (t / tau_h) ^ k)
            ((k : ℝ) * ((k : ℝ) * tau_h / tau_h) ^ (k - 1) * (1 / tau_h)) ((k : ℝ) * tau_h) :=
          ((hasDerivAt_id ((k : ℝ) * tau_h)).div_const tau_h).pow k
        have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t / tau_h))
            (Real.exp (-((k : ℝ) * tau_h) / tau_h) * (-1 / tau_h)) ((k : ℝ) * tau_h) :=
          ((hasDerivAt_id ((k : ℝ) * tau_h)).neg.div_const tau_h).exp
        have hprod := (h1.const_mul (1 / ((k : ℝ) * tau_h * ((k - 1).factorial : ℝ)))).mul h2
        refine hprod.congr_deriv ?_
        have hsimp : (k : ℝ) * tau_h / tau_h = (k : ℝ) := mul_div_cancel_right₀ (k : ℝ) hth_ne
        rw [hsimp]
        have hpow : (k : ℝ) * (k : ℝ) ^ (k - 1) = (k : ℝ) ^ k := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        calc 1 / ((k : ℝ) * tau_h * ((k - 1).factorial : ℝ)) *
              ((k : ℝ) * (k : ℝ) ^ (k - 1) * (1 / tau_h)) * Real.exp (-((k : ℝ) * tau_h) / tau_h) +
              1 / ((k : ℝ) * tau_h * ((k - 1).factorial : ℝ)) * (k : ℝ) ^ k *
                (Real.exp (-((k : ℝ) * tau_h) / tau_h) * (-1 / tau_h))
            = 1 / ((k : ℝ) * tau_h * ((k - 1).factorial : ℝ)) *
                ((k : ℝ) ^ k * (1 / tau_h)) * Real.exp (-((k : ℝ) * tau_h) / tau_h) +
              1 / ((k : ℝ) * tau_h * ((k - 1).factorial : ℝ)) * (k : ℝ) ^ k *
                (Real.exp (-((k : ℝ) * tau_h) / tau_h) * (-1 / tau_h)) := by rw [hpow]
          _ = 0 := by ring
      · intro t ht
        unfold gammaKernel
        have hpref : 0 < 1 / ((k : ℝ) * tau_h * ((k - 1).factorial : ℝ)) := by
          have : (0 : ℝ) < ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
          positivity
        conv_lhs => rw [mul_assoc]
        conv_rhs => rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpref)
        set u := t / tau_h
        have hu : 0 ≤ u := div_nonneg ht (le_of_lt hth)
        have hsimp1 : (k : ℝ) * tau_h / tau_h = (k : ℝ) := mul_div_cancel_right₀ (k : ℝ) hth_ne
        have hsimp2 : -((k : ℝ) * tau_h) / tau_h = -(k : ℝ) := by field_simp [hth_ne]
        have hsimp3 : -t / tau_h = -u := by dsimp only [u]; ring
        rw [hsimp1, hsimp2, hsimp3]
        have hbase : u / (k : ℝ) ≤ Real.exp (u / (k : ℝ) - 1) := by
          have h := Real.add_one_le_exp (u / (k : ℝ) - 1)
          linarith
        have hpow_le : (u / (k : ℝ)) ^ k ≤ (Real.exp (u / (k : ℝ) - 1)) ^ k :=
          pow_le_pow_left₀ (div_nonneg hu (le_of_lt hk_pos)) hbase k
        rw [← Real.exp_nat_mul] at hpow_le
        have hexp_eq : (k : ℝ) * (u / (k : ℝ) - 1) = u - (k : ℝ) := by
          field_simp [ne_of_gt hk_pos]
        rw [hexp_eq, div_pow] at hpow_le
        have hmul := mul_le_mul_of_nonneg_right hpow_le
          (mul_nonneg (pow_nonneg (le_of_lt hk_pos) k) (le_of_lt (Real.exp_pos (-u))))
        have hlhs : u ^ k / (k : ℝ) ^ k * ((k : ℝ) ^ k * Real.exp (-u)) = u ^ k * Real.exp (-u) := by
          field_simp [ne_of_gt (pow_pos hk_pos k)]
        have hrhs : Real.exp (u - (k : ℝ)) * ((k : ℝ) ^ k * Real.exp (-u)) =
            (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by
          calc Real.exp (u - (k : ℝ)) * ((k : ℝ) ^ k * Real.exp (-u))
              = (k : ℝ) ^ k * (Real.exp (u - (k : ℝ)) * Real.exp (-u)) := by ring
            _ = (k : ℝ) ^ k * Real.exp (-(k : ℝ)) := by rw [← Real.exp_add]; congr 2; ring
        linarith
      · unfold gammaKernel
        have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
          (fun u : ℝ => u ^ (k + 1) * Real.exp (-u)) 0 (inv_pos.mpr hth)
        simp only [mul_zero, smul_eq_mul, inv_inv] at hcomp
        have hrew : (fun t : ℝ => t * ((1 / ((k : ℝ) * tau_h * ((k - 1).factorial : ℝ))) *
            (t / tau_h) ^ k * Real.exp (-t / tau_h))) =
            fun t => (1 / (k.factorial : ℝ)) *
              ((tau_h⁻¹ * t) ^ (k + 1) * Real.exp (-(tau_h⁻¹ * t))) := by
          ext t
          rw [← hfac_real, pow_succ]
          have h1 : t / tau_h = tau_h⁻¹ * t := by ring
          have h2 : -t / tau_h = -(tau_h⁻¹ * t) := by ring
          rw [h1, h2]; field_simp [hth_ne]
        rw [hrew, MeasureTheory.integral_const_mul, hcomp, integral_Ioi_pow_mul_exp_neg (k + 1),
            Nat.factorial_succ, Nat.cast_mul]
        push_cast
        field_simp [hfac_ne]
    · have hcont3 : Continuous (gammaShape 3) := by unfold gammaShape; fun_prop
      have hlo1 : gammaShape 3 (139 / 100) < gammaShape 3 3 / 2 :=
        gammaShape_half_cmp_lt (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have hhi1 : gammaShape 3 3 / 2 < gammaShape 3 (140 / 100) :=
        gammaShape_half_cmp_gt (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have hhi2 : gammaShape 3 3 / 2 < gammaShape 3 (552 / 100) :=
        gammaShape_half_cmp_gt (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have hlo2 : gammaShape 3 (553 / 100) < gammaShape 3 3 / 2 :=
        gammaShape_half_cmp_lt (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      rcases exists_root_Ioo_of_lt_gt hcont3 (by norm_num) hlo1 hhi1 with ⟨u₁, hu1a, hu1b, hfu1⟩
      rcases exists_root_Ioo_of_gt_lt hcont3 (by norm_num) hhi2 hlo2 with ⟨u₂, hu2a, hu2b, hfu2⟩
      refine ⟨u₁, u₂, hu1a, hu1b, hu2a, hu2b, hfu1, hfu2, ?_, ?_⟩
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · rw [div_lt_iff₀ (by linarith)]; linarith
    · have hcont2 : Continuous (gammaShape 2) := by unfold gammaShape; fun_prop
      have hlo1 : gammaShape 2 (75 / 100) < gammaShape 2 2 / 2 :=
        gammaShape_half_cmp_lt (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have hhi1 : gammaShape 2 2 / 2 < gammaShape 2 (77 / 100) :=
        gammaShape_half_cmp_gt (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have hhi2 : gammaShape 2 2 / 2 < gammaShape 2 (415 / 100) :=
        gammaShape_half_cmp_gt (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have hlo2 : gammaShape 2 (417 / 100) < gammaShape 2 2 / 2 :=
        gammaShape_half_cmp_lt (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      rcases exists_root_Ioo_of_lt_gt hcont2 (by norm_num) hlo1 hhi1 with ⟨u₁, hu1a, hu1b, hfu1⟩
      rcases exists_root_Ioo_of_gt_lt hcont2 (by norm_num) hhi2 hlo2 with ⟨u₂, hu2a, hu2b, hfu2⟩
      refine ⟨u₁, u₂, hu1a, hu1b, hu2a, hu2b, hfu1, hfu2, ?_⟩
      rw [lt_div_iff₀ (by linarith)]; linarith
    · have hcont4 : Continuous (gammaShape 4) := by unfold gammaShape; fun_prop
      have hlo1 : gammaShape 4 (208 / 100) < gammaShape 4 4 / 2 :=
        gammaShape_half_cmp_lt (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have hhi1 : gammaShape 4 4 / 2 < gammaShape 4 (209 / 100) :=
        gammaShape_half_cmp_gt (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have hhi2 : gammaShape 4 4 / 2 < gammaShape 4 (683 / 100) :=
        gammaShape_half_cmp_gt (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have hlo2 : gammaShape 4 (684 / 100) < gammaShape 4 4 / 2 :=
        gammaShape_half_cmp_lt (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      rcases exists_root_Ioo_of_lt_gt hcont4 (by norm_num) hlo1 hhi1 with ⟨u₁, hu1a, hu1b, hfu1⟩
      rcases exists_root_Ioo_of_gt_lt hcont4 (by norm_num) hhi2 hlo2 with ⟨u₂, hu2a, hu2b, hfu2⟩
      refine ⟨u₁, u₂, hu1a, hu1b, hu2a, hu2b, hfu1, hfu2, ?_⟩
      rw [div_lt_iff₀ (by linarith)]; linarith
    · intro tau_h t hth ht
      unfold gammaKernel
      have hpref : 0 < 1 / (((3 : ℕ) : ℝ) * tau_h * ((3 - 1).factorial : ℝ)) := by
        norm_num [Nat.factorial]; positivity
      have hdiv_neg : t / tau_h < 0 := div_neg_of_neg_of_pos ht hth
      have hcube_neg : (t / tau_h) ^ 3 < 0 := by nlinarith [sq_pos_of_neg hdiv_neg]
      have hexp_pos : 0 < Real.exp (-t / tau_h) := Real.exp_pos _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpref hcube_neg) hexp_pos
  · intro tau_mtt tau_v alpha E0 f m v q dv fout E dq htm htv _ hE0 hf _
    have htm_ne : tau_mtt ≠ 0 := ne_of_gt htm
    have hsum_ne : tau_mtt + tau_v ≠ 0 := ne_of_gt (by linarith)
    have hE0_ne : E0 ≠ 0 := ne_of_gt hE0
    have hf_ne : f ≠ 0 := ne_of_gt hf
    unfold balloonVdot balloonFout balloonQdot
    constructor
    · rintro ⟨hdv, hfout, hE, hdq⟩
      have hdv' : dv = (f - v ^ (1 / alpha)) / (tau_mtt + tau_v) := by
        rw [hfout] at hdv
        field_simp [htm_ne, hsum_ne] at hdv ⊢
        linarith
      have hfout' : fout = (tau_mtt * v ^ (1 / alpha) + tau_v * f) / (tau_mtt + tau_v) := by
        rw [hfout, hdv']
        field_simp [hsum_ne]; ring
      have hdq' : dq = (1 / tau_mtt) *
          (m - (q / v) * ((tau_mtt * v ^ (1 / alpha) + tau_v * f) / (tau_mtt + tau_v))) := by
        rw [hdq, hE, hfout']
        have hcancel : f * (E0 * (m / f) / E0) = m := by field_simp [hE0_ne, hf_ne]
        rw [hcancel]
      exact ⟨hdv', hfout', hE, hdq'⟩
    · rintro ⟨hdv', hfout', hE, hdq'⟩
      refine ⟨?_, ?_, hE, ?_⟩
      · rw [hdv', hfout']; field_simp [htm_ne, hsum_ne]; ring
      · rw [hdv', hfout']; field_simp [hsum_ne]; ring
      · rw [hdq', hE, hfout']
        have hcancel : f * (E0 * (m / f) / E0) = m := by field_simp [hE0_ne, hf_ne]
        rw [hcancel]
        rfl
  · intro tau_mtt tau_v alpha f m htm htv halp hf _
    have htm_ne : tau_mtt ≠ 0 := ne_of_gt htm
    have hsum_pos : 0 < tau_mtt + tau_v := by linarith
    have hsum_ne : tau_mtt + tau_v ≠ 0 := ne_of_gt hsum_pos
    have halp_ne : alpha ≠ 0 := ne_of_gt halp
    have hf_ne : f ≠ 0 := ne_of_gt hf
    have hvstar_pos : 0 < f ^ alpha := Real.rpow_pos_of_pos hf alpha
    have hvstar_pow : (f ^ alpha) ^ (1 / alpha) = f := by
      rw [← Real.rpow_mul (le_of_lt hf), mul_one_div_cancel halp_ne, Real.rpow_one]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v q hv
      unfold balloonVdot balloonQdot balloonFout
      constructor
      · rintro ⟨h1, h2⟩
        have hpow : v ^ (1 / alpha) = f := by
          have := (div_eq_zero_iff.mp h1).resolve_right hsum_ne
          linarith
        have hv_eq : v = f ^ alpha := by
          calc v = v ^ (1 : ℝ) := (Real.rpow_one v).symm
            _ = v ^ ((1 / alpha) * alpha) := by rw [one_div_mul_cancel halp_ne]
            _ = (v ^ (1 / alpha)) ^ alpha := Real.rpow_mul (le_of_lt hv) (1 / alpha) alpha
            _ = f ^ alpha := by rw [hpow]
        have hfout_eq : (tau_mtt * v ^ (1 / alpha) + tau_v * f) / (tau_mtt + tau_v) = f := by
          rw [hpow]; field_simp [hsum_ne]
        rw [hfout_eq] at h2
        have hq_eq : q = m * f ^ (alpha - 1) := by
          have hzero : m - q / v * f = 0 := by
            have := (mul_eq_zero.mp h2).resolve_left (by positivity : (1 : ℝ) / tau_mtt ≠ 0)
            exact this
          rw [hv_eq] at hzero
          rw [Real.rpow_sub hf, Real.rpow_one]
          field_simp [ne_of_gt hvstar_pos, hf_ne] at hzero ⊢
          linarith
        exact ⟨hv_eq, hq_eq⟩
      · rintro ⟨hv_eq, hq_eq⟩
        subst hv_eq; subst hq_eq
        rw [hvstar_pow]
        refine ⟨by simp, ?_⟩
        have hfout_eq : (tau_mtt * f + tau_v * f) / (tau_mtt + tau_v) = f := by
          field_simp [hsum_ne]
        rw [hfout_eq, Real.rpow_sub hf, Real.rpow_one]
        field_simp [ne_of_gt hvstar_pos, hf_ne, htm_ne]
        ring
    · unfold balloonVdot
      have hrpow := Real.hasDerivAt_rpow_const (x := f ^ alpha) (p := 1 / alpha)
        (Or.inl (ne_of_gt hvstar_pos))
      have hsub := (hrpow.const_sub f).div_const (tau_mtt + tau_v)
      refine hsub.congr_deriv ?_
      have hexp : (f ^ alpha) ^ (1 / alpha - 1) = f ^ (1 - alpha) := by
        rw [← Real.rpow_mul (le_of_lt hf)]
        congr 1; field_simp [halp_ne]
      rw [hexp]
      field_simp [halp_ne, hsum_ne]
    · unfold balloonQdot balloonFout
      rw [hvstar_pow]
      have hfout_eq : (tau_mtt * f + tau_v * f) / (tau_mtt + tau_v) = f := by
        field_simp [hsum_ne]
      rw [hfout_eq]
      have hlin := (((hasDerivAt_id (m * f ^ (alpha - 1))).div_const (f ^ alpha)).mul_const f
        |>.const_sub m).const_mul (1 / tau_mtt)
      refine hlin.congr_deriv ?_
      rw [Real.rpow_sub hf, Real.rpow_one]
      field_simp [htm_ne, ne_of_gt hvstar_pos]
    · have : 0 < f ^ (1 - alpha) / (alpha * (tau_mtt + tau_v)) :=
        div_pos (Real.rpow_pos_of_pos hf _) (mul_pos halp hsum_pos)
      linarith
    · have : 0 < f ^ (1 - alpha) / tau_mtt := div_pos (Real.rpow_pos_of_pos hf _) htm
      linarith
  · refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
    · intro V0 a1 a2 tau_mtt tau_v alpha m q hV0 ha1 htm htv _ hm hq
      have hsum_ne : tau_mtt + tau_v ≠ 0 := ne_of_gt (by linarith)
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold balloonBOLD; ring
      · unfold balloonVdot; simp
      · unfold balloonQdot balloonFout
        simp only [Real.one_rpow, mul_one, div_one, one_mul]
        have hfout1 : (tau_mtt + tau_v) / (tau_mtt + tau_v) = 1 := div_self hsum_ne
        rw [hfout1]
        exact mul_pos (div_pos zero_lt_one htm) (by linarith)
      · unfold balloonBOLD
        have h1 : a1 * (1 - q) - a2 * (1 - 1) = a1 * (1 - q) := by ring
        rw [h1]
        exact mul_neg_of_pos_of_neg hV0 (mul_neg_of_pos_of_neg ha1 (by linarith))
    · refine ⟨by norm_num, ?_⟩
      unfold balloonBOLD
      have hv_gt1 : (1 : ℝ) < (3 / 2 : ℝ) ^ (2 / 5 : ℝ) :=
        Real.one_lt_rpow (by norm_num) (by norm_num)
      have hq_lt1 : (5 / 4 : ℝ) * (3 / 2 : ℝ) ^ ((2 / 5 : ℝ) - 1) < 1 := by
        have h5 : (5 / 4 : ℝ) ^ (5 : ℕ) < (3 / 2 : ℝ) ^ (3 : ℕ) := by norm_num
        have hr : ((5 / 4 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) < ((3 / 2 : ℝ) ^ (3 : ℕ)) ^ (1 / 5 : ℝ) :=
          Real.rpow_lt_rpow (by positivity) h5 (by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5 / 4),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hr
        norm_num at hr
        have hpow_neg : (3 / 2 : ℝ) ^ ((2 / 5 : ℝ) - 1) = ((3 / 2 : ℝ) ^ (3 / 5 : ℝ))⁻¹ := by
          have : ((2 / 5 : ℝ) - 1) = -(3 / 5 : ℝ) := by norm_num
          rw [this, Real.rpow_neg (by norm_num)]
        rw [hpow_neg, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
        exact hr
      nlinarith

end BioProblems.MultiScaleLayerSpikingCortex
