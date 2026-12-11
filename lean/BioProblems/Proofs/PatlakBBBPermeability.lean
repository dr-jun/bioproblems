import BioProblems.Statements.PatlakBBBPermeability

/-!
# Verified Proofs for DCE-MRI Patlak BBB Permeability & CSF sPDGFRβ Biomarker Separation

Machine-checked Lean 4 proofs for Nation et al. (2019), *Nature Medicine* 25:270–276 (`PMC6367058`):
1. Graphical Patlak linearization, two-point & OLS identifiability, and bi-exponential carotid AIF
   stretch-time dilation (`solution_patlak_linearization_identifiability`).
2. Positivity, unidirectional monotonicity, equal-`v_p` separation, and asymptotic saturation of
   `K_trans` gadolinium contrast leakage (`solution_ktrans_leakage_monotonicity_positivity`).
3. Covariate-invariant hierarchical logistic odds-ratio separation, peak decision sensitivity, and
   `log₁₀`-scale power-law odds ratios for CSF sPDGFRβ (`solution_logistic_biomarker_separation`).
-/

namespace BioProblems.Proofs.PatlakBBBPermeability

open MeasureTheory Filter Topology
open BioProblems.Statements.PatlakBBBPermeability

private lemma biExpConc_pos (p : BiExpAIF) (t : ℝ) : 0 < biExpConc p t := by
  unfold biExpConc
  exact add_pos (mul_pos p.hA1 (Real.exp_pos _)) (mul_pos p.hA2 (Real.exp_pos _))

private lemma biExpConc_ne_zero (p : BiExpAIF) (t : ℝ) : biExpConc p t ≠ 0 :=
  ne_of_gt (biExpConc_pos p t)

private lemma biExpDeriv_neg (p : BiExpAIF) (t : ℝ) : biExpDeriv p t < 0 := by
  unfold biExpDeriv
  have h1 : 0 < p.A1 * p.alpha1 * Real.exp (-(p.alpha1 * t)) :=
    mul_pos (mul_pos p.hA1 p.halpha1) (Real.exp_pos _)
  have h2 : 0 < p.A2 * p.alpha2 * Real.exp (-(p.alpha2 * t)) :=
    mul_pos (mul_pos p.hA2 p.halpha2) (Real.exp_pos _)
  linarith

private lemma biExpConc_continuous (p : BiExpAIF) : Continuous (biExpConc p) := by
  unfold biExpConc
  fun_prop

private lemma hasDerivAt_biExpConc (p : BiExpAIF) (t : ℝ) :
    HasDerivAt (biExpConc p) (biExpDeriv p t) t := by
  have hlin1 : HasDerivAt (fun u : ℝ => -(p.alpha1 * u)) (-p.alpha1) t := by
    have hfun : (fun u : ℝ => -(p.alpha1 * u)) = (fun u : ℝ => (-p.alpha1) * u) :=
      funext fun u => by ring
    rw [hfun]
    exact ((hasDerivAt_id t).const_mul (-p.alpha1)).congr_deriv (by ring)
  have hlin2 : HasDerivAt (fun u : ℝ => -(p.alpha2 * u)) (-p.alpha2) t := by
    have hfun : (fun u : ℝ => -(p.alpha2 * u)) = (fun u : ℝ => (-p.alpha2) * u) :=
      funext fun u => by ring
    rw [hfun]
    exact ((hasDerivAt_id t).const_mul (-p.alpha2)).congr_deriv (by ring)
  have hterm1 : HasDerivAt (fun u : ℝ => p.A1 * Real.exp (-(p.alpha1 * u)))
      (p.A1 * (Real.exp (-(p.alpha1 * t)) * (-p.alpha1))) t :=
    hlin1.exp.const_mul p.A1
  have hterm2 : HasDerivAt (fun u : ℝ => p.A2 * Real.exp (-(p.alpha2 * u)))
      (p.A2 * (Real.exp (-(p.alpha2 * t)) * (-p.alpha2))) t :=
    hlin2.exp.const_mul p.A2
  exact (hterm1.add hterm2).congr_deriv (by unfold biExpDeriv; ring)

private lemma hasDerivAt_biExpIntegralClosed (p : BiExpAIF) (t : ℝ) :
    HasDerivAt (biExpIntegralClosed p) (biExpConc p t) t := by
  have hlin1 : HasDerivAt (fun u : ℝ => -(p.alpha1 * u)) (-p.alpha1) t := by
    have hfun : (fun u : ℝ => -(p.alpha1 * u)) = (fun u : ℝ => (-p.alpha1) * u) :=
      funext fun u => by ring
    rw [hfun]
    exact ((hasDerivAt_id t).const_mul (-p.alpha1)).congr_deriv (by ring)
  have hlin2 : HasDerivAt (fun u : ℝ => -(p.alpha2 * u)) (-p.alpha2) t := by
    have hfun : (fun u : ℝ => -(p.alpha2 * u)) = (fun u : ℝ => (-p.alpha2) * u) :=
      funext fun u => by ring
    rw [hfun]
    exact ((hasDerivAt_id t).const_mul (-p.alpha2)).congr_deriv (by ring)
  have hsub1 : HasDerivAt (fun u : ℝ => 1 - Real.exp (-(p.alpha1 * u)))
      (0 - Real.exp (-(p.alpha1 * t)) * (-p.alpha1)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hlin1.exp
  have hsub2 : HasDerivAt (fun u : ℝ => 1 - Real.exp (-(p.alpha2 * u)))
      (0 - Real.exp (-(p.alpha2 * t)) * (-p.alpha2)) t :=
    (hasDerivAt_const t (1 : ℝ)).sub hlin2.exp
  have hterm1 := hsub1.const_mul (p.A1 / p.alpha1)
  have hterm2 := hsub2.const_mul (p.A2 / p.alpha2)
  refine (hterm1.add hterm2).congr_deriv ?_
  unfold biExpConc
  have ha1 : p.alpha1 ≠ 0 := ne_of_gt p.halpha1
  have ha2 : p.alpha2 ≠ 0 := ne_of_gt p.halpha2
  field_simp [ha1, ha2]
  ring

private lemma aifIntegral_biExp (p : BiExpAIF) (t : ℝ) :
    aifIntegral (biExpConc p) t = biExpIntegralClosed p t := by
  unfold aifIntegral
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := biExpIntegralClosed p) (f' := biExpConc p) (a := 0) (b := t)
    (fun u _ => hasDerivAt_biExpIntegralClosed p u)
    ((biExpConc_continuous p).intervalIntegrable 0 t)
  have hzero : biExpIntegralClosed p 0 = 0 := by
    unfold biExpIntegralClosed
    simp
  rw [hftc, hzero, sub_zero]

private lemma biExpIntegralClosed_pos (p : BiExpAIF) {t : ℝ} (ht : 0 < t) :
    0 < biExpIntegralClosed p t := by
  unfold biExpIntegralClosed
  have h1 : Real.exp (-(p.alpha1 * t)) < 1 := by
    have : -(p.alpha1 * t) < 0 := by nlinarith [p.halpha1]
    exact Real.exp_lt_one_iff.mpr this
  have h2 : Real.exp (-(p.alpha2 * t)) < 1 := by
    have : -(p.alpha2 * t) < 0 := by nlinarith [p.halpha2]
    exact Real.exp_lt_one_iff.mpr this
  have ht1 : 0 < (p.A1 / p.alpha1) * (1 - Real.exp (-(p.alpha1 * t))) :=
    mul_pos (div_pos p.hA1 p.halpha1) (by linarith)
  have ht2 : 0 < (p.A2 / p.alpha2) * (1 - Real.exp (-(p.alpha2 * t))) :=
    mul_pos (div_pos p.hA2 p.halpha2) (by linarith)
  linarith

private lemma patlakRatio_linear (K_trans v_p : ℝ) (C_AIF : ℝ → ℝ) (t : ℝ) (hC : C_AIF t ≠ 0) :
    patlakRatio K_trans v_p C_AIF t = K_trans * patlakTime C_AIF t + v_p := by
  unfold patlakRatio tissueConc extravascularLeakage patlakTime
  field_simp [hC]

private lemma patlakOLS_exact (K_trans v_p : ℝ) (C_AIF : ℝ → ℝ) (s : Finset ℝ)
    (hne : s.Nonempty) (hC : ∀ t ∈ s, C_AIF t ≠ 0)
    (hvar : 0 < ∑ t ∈ s, (patlakTime C_AIF t - sampleMean s (patlakTime C_AIF)) ^ 2) :
    patlakOLSSlope s (patlakTime C_AIF) (patlakRatio K_trans v_p C_AIF) = K_trans ∧
    patlakOLSIntercept s (patlakTime C_AIF) (patlakRatio K_trans v_p C_AIF) = v_p := by
  set θ := patlakTime C_AIF
  set Y := patlakRatio K_trans v_p C_AIF
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hY_eq : ∀ t ∈ s, Y t = K_trans * θ t + v_p :=
    fun t ht => patlakRatio_linear K_trans v_p C_AIF t (hC t ht)
  have hmeanY : sampleMean s Y = K_trans * sampleMean s θ + v_p := by
    unfold sampleMean
    rw [Finset.sum_congr rfl hY_eq, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
  have hslope : patlakOLSSlope s θ Y = K_trans := by
    unfold patlakOLSSlope
    dsimp only
    have hnum : ∑ t ∈ s, (θ t - sampleMean s θ) * (Y t - sampleMean s Y) =
        K_trans * ∑ t ∈ s, (θ t - sampleMean s θ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t ht
      rw [hY_eq t ht, hmeanY]
      ring
    rw [hnum]
    have hvar_ne : (∑ t ∈ s, (θ t - sampleMean s θ) ^ 2) ≠ 0 := ne_of_gt hvar
    field_simp [hvar_ne]
  refine ⟨hslope, ?_⟩
  unfold patlakOLSIntercept
  rw [hslope, hmeanY]
  ring

private lemma hasDerivAt_patlakTime_biExp (p : BiExpAIF) (t : ℝ) :
    HasDerivAt (patlakTime (biExpConc p))
      (1 - patlakTime (biExpConc p) t * (biExpDeriv p t / biExpConc p t)) t := by
  have hfun : patlakTime (biExpConc p) = fun u => biExpIntegralClosed p u / biExpConc p u := by
    funext u
    unfold patlakTime
    rw [aifIntegral_biExp]
  rw [hfun]
  have hdiv := (hasDerivAt_biExpIntegralClosed p t).div (hasDerivAt_biExpConc p t)
    (biExpConc_ne_zero p t)
  refine hdiv.congr_deriv ?_
  have hne : biExpConc p t ≠ 0 := biExpConc_ne_zero p t
  field_simp [hne]

private lemma patlakTime_biExp_deriv_gt_one (p : BiExpAIF) {t : ℝ} (ht : 0 < t) :
    1 < 1 - patlakTime (biExpConc p) t * (biExpDeriv p t / biExpConc p t) := by
  have hθ_pos : 0 < patlakTime (biExpConc p) t := by
    unfold patlakTime
    rw [aifIntegral_biExp]
    exact div_pos (biExpIntegralClosed_pos p ht) (biExpConc_pos p t)
  have hratio_neg : biExpDeriv p t / biExpConc p t < 0 :=
    div_neg_of_neg_of_pos (biExpDeriv_neg p t) (biExpConc_pos p t)
  have hprod_neg : patlakTime (biExpConc p) t * (biExpDeriv p t / biExpConc p t) < 0 :=
    mul_neg_of_pos_of_neg hθ_pos hratio_neg
  linarith

private lemma patlakTime_biExp_superlinear (p : BiExpAIF) {t1 t2 : ℝ}
    (ht1 : 0 ≤ t1) (h12 : t1 < t2) :
    t2 - t1 < patlakTime (biExpConc p) t2 - patlakTime (biExpConc p) t1 := by
  have hdiff : Differentiable ℝ (patlakTime (biExpConc p)) :=
    fun u => (hasDerivAt_patlakTime_biExp p u).differentiableAt
  have hcont : ContinuousOn (patlakTime (biExpConc p)) (Set.Icc t1 t2) :=
    hdiff.continuous.continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (patlakTime (biExpConc p))
    (fun u => 1 - patlakTime (biExpConc p) u * (biExpDeriv p u / biExpConc p u))
    h12 hcont (fun u _ => hasDerivAt_patlakTime_biExp p u)
  have hc_pos : 0 < c := lt_of_le_of_lt ht1 hc.1
  have hgt1 : 1 < (patlakTime (biExpConc p) t2 - patlakTime (biExpConc p) t1) / (t2 - t1) := by
    rw [← hslope]
    exact patlakTime_biExp_deriv_gt_one p hc_pos
  have hdt : 0 < t2 - t1 := sub_pos.mpr h12
  exact (one_lt_div hdt).mp hgt1

private lemma sum_sq_dev_pos_of_distinct {s : Finset ℝ} {f : ℝ → ℝ} {t1 t2 : ℝ}
    (ht1 : t1 ∈ s) (ht2 : t2 ∈ s) (hne : f t1 ≠ f t2) :
    0 < ∑ t ∈ s, (f t - sampleMean s f) ^ 2 := by
  set m := sampleMean s f
  have hnonneg : ∀ t ∈ s, 0 ≤ (f t - m) ^ 2 := fun t _ => sq_nonneg _
  by_cases h1 : f t1 = m
  · have h2 : f t2 ≠ m := by
      intro h2eq
      exact hne (h1.trans h2eq.symm)
    have hpos2 : 0 < (f t2 - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h2)
    exact lt_of_lt_of_le hpos2 (Finset.single_le_sum hnonneg ht2)
  · have hpos1 : 0 < (f t1 - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h1)
    exact lt_of_lt_of_le hpos1 (Finset.single_le_sum hnonneg ht1)

theorem solution_patlak_linearization_identifiability :
    TargetPatlakLinearizationIdentifiability := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K_trans v_p C_AIF t hC
    exact patlakRatio_linear K_trans v_p C_AIF t hC
  · intro K_trans v_p C_AIF t1 t2 hC1 hC2 hθne
    dsimp only
    have hY1 := patlakRatio_linear K_trans v_p C_AIF t1 hC1
    have hY2 := patlakRatio_linear K_trans v_p C_AIF t2 hC2
    have hdiff : patlakTime C_AIF t2 - patlakTime C_AIF t1 ≠ 0 := sub_ne_zero.mpr hθne.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hY1, hY2]
      field_simp [hdiff]
      ring
    · rw [hY1, hY2]
      field_simp [hdiff]
      ring
    · intro K' v' heq1 heq2
      have hY1' : patlakRatio K' v' C_AIF t1 = patlakRatio K_trans v_p C_AIF t1 := by
        unfold patlakRatio
        rw [heq1]
      have hY2' : patlakRatio K' v' C_AIF t2 = patlakRatio K_trans v_p C_AIF t2 := by
        unfold patlakRatio
        rw [heq2]
      rw [patlakRatio_linear K' v' C_AIF t1 hC1, hY1] at hY1'
      rw [patlakRatio_linear K' v' C_AIF t2 hC2, hY2] at hY2'
      have hsub : (K' - K_trans) * (patlakTime C_AIF t2 - patlakTime C_AIF t1) = 0 := by
        linarith
      have hK : K' = K_trans := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hdiff)
      have hv : v' = v_p := by
        rw [hK] at hY1'
        linarith
      exact ⟨hK, hv⟩
  · intro K_trans v_p C_AIF s hne hC hvar
    exact patlakOLS_exact K_trans v_p C_AIF s hne hC hvar
  · intro p
    refine ⟨aifIntegral_biExp p, hasDerivAt_patlakTime_biExp p,
      fun t ht => patlakTime_biExp_deriv_gt_one p ht,
      fun t1 t2 ht1 h12 => patlakTime_biExp_superlinear p ht1 h12, ?_, ?_⟩
    · intro t ht
      have h := patlakTime_biExp_superlinear p le_rfl ht
      have h0 : patlakTime (biExpConc p) 0 = 0 := by
        unfold patlakTime
        rw [aifIntegral_biExp]
        unfold biExpIntegralClosed
        simp
      rw [h0, sub_zero, sub_zero] at h
      exact h
    · intro K_trans v_p s t1 t2 ht1 ht2 h01 h12
      have hsup := patlakTime_biExp_superlinear p h01 h12
      have hθlt : patlakTime (biExpConc p) t1 < patlakTime (biExpConc p) t2 := by linarith
      have hvar := sum_sq_dev_pos_of_distinct (s := s) (f := patlakTime (biExpConc p))
        ht1 ht2 (ne_of_lt hθlt)
      exact patlakOLS_exact K_trans v_p (biExpConc p) s ⟨t1, ht1⟩
        (fun t _ => biExpConc_ne_zero p t) hvar

private lemma tendsto_exp_neg_mul_atTop {alpha : ℝ} (halpha : 0 < alpha) :
    Tendsto (fun t : ℝ => Real.exp (-(alpha * t))) atTop (nhds 0) := by
  have h1 : Tendsto (fun t : ℝ => alpha * t) atTop atTop :=
    tendsto_id.const_mul_atTop halpha
  have h2 : Tendsto (fun t : ℝ => -(alpha * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h1
  exact Real.tendsto_exp_atBot.comp h2

theorem solution_ktrans_leakage_monotonicity_positivity :
    TargetKTransLeakageMonotonicityPositivity := by
  constructor
  · intro C_AIF hcont hpos
    have haif_pos : ∀ t : ℝ, 0 < t → 0 < aifIntegral C_AIF t := by
      intro t ht
      unfold aifIntegral
      exact intervalIntegral.integral_pos ht hcont.continuousOn
        (fun u hu => le_of_lt (hpos u (le_of_lt hu.1)))
        ⟨0, ⟨le_rfl, le_of_lt ht⟩, hpos 0 le_rfl⟩
    refine ⟨haif_pos, ?_, ?_, ?_, ?_⟩
    · intro K_trans v_p t ht
      have hI : 0 < aifIntegral C_AIF t := haif_pos t ht
      unfold tissueConc extravascularLeakage
      refine ⟨?_, ?_, ?_⟩
      · constructor
        · intro hK
          have := mul_nonneg hK (le_of_lt hI)
          linarith
        · intro hle
          have hmul : 0 ≤ K_trans * aifIntegral C_AIF t := by linarith
          exact nonneg_of_mul_nonneg_left hmul hI
      · constructor
        · intro hK
          rw [hK, zero_mul, zero_add]
        · intro heq
          have hmul : K_trans * aifIntegral C_AIF t = 0 := by linarith
          exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt hI)
      · constructor
        · intro hK
          have := mul_pos hK hI
          linarith
        · intro hlt
          have hmul : 0 < K_trans * aifIntegral C_AIF t := by linarith
          exact pos_of_mul_pos_left hmul (le_of_lt hI)
    · intro K1 K2 v_p t ht
      have hI : 0 < aifIntegral C_AIF t := haif_pos t ht
      have hC : 0 < C_AIF t := hpos t (le_of_lt ht)
      have hCne : C_AIF t ≠ 0 := ne_of_gt hC
      have hθ_pos : 0 < patlakTime C_AIF t := div_pos hI hC
      have hY1 := patlakRatio_linear K1 v_p C_AIF t hCne
      have hY2 := patlakRatio_linear K2 v_p C_AIF t hCne
      refine ⟨?_, ?_, ?_⟩
      · unfold tissueConc extravascularLeakage
        constructor
        · intro hK
          have := mul_lt_mul_of_pos_right hK hI
          linarith
        · intro hlt
          have : K1 * aifIntegral C_AIF t < K2 * aifIntegral C_AIF t := by linarith
          exact lt_of_mul_lt_mul_right this (le_of_lt hI)
      · rw [hY1, hY2]
        constructor
        · intro hK
          have := mul_lt_mul_of_pos_right hK hθ_pos
          linarith
        · intro hlt
          have : K1 * patlakTime C_AIF t < K2 * patlakTime C_AIF t := by linarith
          exact lt_of_mul_lt_mul_right this (le_of_lt hθ_pos)
      · rw [hY1, hY2]
        ring
    · intro K_trans t
      unfold extravascularLeakage aifIntegral
      have hI : HasDerivAt (fun x : ℝ => ∫ u in (0 : ℝ)..x, C_AIF u) (C_AIF t) t :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable 0 t)
          (hcont.stronglyMeasurableAtFilter _ _)
          hcont.continuousAt
      exact hI.const_mul K_trans
    · intro K_trans t1 t2 hK ht1 h12
      unfold extravascularLeakage aifIntegral
      have hsplit : (∫ u in (0 : ℝ)..t1, C_AIF u) + (∫ u in t1..t2, C_AIF u) =
          ∫ u in (0 : ℝ)..t2, C_AIF u :=
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 t1) (hcont.intervalIntegrable t1 t2)
      have hseg_pos : 0 < ∫ u in t1..t2, C_AIF u :=
        intervalIntegral.integral_pos h12 hcont.continuousOn
          (fun u hu => le_of_lt (hpos u (le_trans ht1 (le_of_lt hu.1))))
          ⟨t1, ⟨le_rfl, le_of_lt h12⟩, hpos t1 ht1⟩
      have hint_lt : (∫ u in (0 : ℝ)..t1, C_AIF u) < ∫ u in (0 : ℝ)..t2, C_AIF u := by linarith
      exact mul_lt_mul_of_pos_left hint_lt hK
  · intro p K_trans v_p hK
    constructor
    · intro t ht
      unfold extravascularLeakage
      rw [aifIntegral_biExp]
      unfold biExpIntegralClosed biExpTotalAUC
      have he1_le : Real.exp (-(p.alpha1 * t)) ≤ 1 := by
        have : -(p.alpha1 * t) ≤ 0 := by nlinarith [p.halpha1]
        exact Real.exp_le_one_iff.mpr this
      have he2_le : Real.exp (-(p.alpha2 * t)) ≤ 1 := by
        have : -(p.alpha2 * t) ≤ 0 := by nlinarith [p.halpha2]
        exact Real.exp_le_one_iff.mpr this
      have he1_pos : 0 < Real.exp (-(p.alpha1 * t)) := Real.exp_pos _
      have he2_pos : 0 < Real.exp (-(p.alpha2 * t)) := Real.exp_pos _
      have hc1_pos : 0 < p.A1 / p.alpha1 := div_pos p.hA1 p.halpha1
      have hc2_pos : 0 < p.A2 / p.alpha2 := div_pos p.hA2 p.halpha2
      have hnonneg : 0 ≤ (p.A1 / p.alpha1) * (1 - Real.exp (-(p.alpha1 * t))) +
          (p.A2 / p.alpha2) * (1 - Real.exp (-(p.alpha2 * t))) :=
        add_nonneg (mul_nonneg (le_of_lt hc1_pos) (by linarith))
          (mul_nonneg (le_of_lt hc2_pos) (by linarith))
      have hlt : (p.A1 / p.alpha1) * (1 - Real.exp (-(p.alpha1 * t))) +
          (p.A2 / p.alpha2) * (1 - Real.exp (-(p.alpha2 * t))) <
          p.A1 / p.alpha1 + p.A2 / p.alpha2 := by
        have h1 : (p.A1 / p.alpha1) * (1 - Real.exp (-(p.alpha1 * t))) < p.A1 / p.alpha1 := by
          nlinarith
        have h2 : (p.A2 / p.alpha2) * (1 - Real.exp (-(p.alpha2 * t))) < p.A2 / p.alpha2 := by
          nlinarith
        linarith
      exact ⟨mul_nonneg (le_of_lt hK) hnonneg, mul_lt_mul_of_pos_left hlt hK⟩
    · have hfun : tissueConc K_trans v_p (biExpConc p) =
          fun t => K_trans * biExpIntegralClosed p t + v_p * biExpConc p t := by
        funext t
        unfold tissueConc extravascularLeakage
        rw [aifIntegral_biExp]
      rw [hfun]
      have he1 := tendsto_exp_neg_mul_atTop p.halpha1
      have he2 := tendsto_exp_neg_mul_atTop p.halpha2
      have hI_lim : Tendsto (biExpIntegralClosed p) atTop (nhds (biExpTotalAUC p)) := by
        unfold biExpIntegralClosed biExpTotalAUC
        have ht1 : Tendsto (fun t : ℝ => (p.A1 / p.alpha1) * (1 - Real.exp (-(p.alpha1 * t))))
            atTop (nhds ((p.A1 / p.alpha1) * (1 - 0))) :=
          (tendsto_const_nhds.sub he1).const_mul (p.A1 / p.alpha1)
        have ht2 : Tendsto (fun t : ℝ => (p.A2 / p.alpha2) * (1 - Real.exp (-(p.alpha2 * t))))
            atTop (nhds ((p.A2 / p.alpha2) * (1 - 0))) :=
          (tendsto_const_nhds.sub he2).const_mul (p.A2 / p.alpha2)
        simpa using ht1.add ht2
      have hC_lim : Tendsto (biExpConc p) atTop (nhds 0) := by
        unfold biExpConc
        have ht1 := he1.const_mul p.A1
        have ht2 := he2.const_mul p.A2
        simpa using ht1.add ht2
      have htot := (hI_lim.const_mul K_trans).add (hC_lim.const_mul v_p)
      simpa using htot

private lemma logisticProb_bounds (eta : ℝ) :
    0 < logisticProb eta ∧ logisticProb eta < 1 := by
  unfold logisticProb
  have hexp : 0 < Real.exp (-eta) := Real.exp_pos _
  constructor
  · exact div_pos one_pos (by linarith)
  · exact (div_lt_one (by linarith)).mpr (by linarith)

private lemma odds_logisticProb (eta : ℝ) :
    odds (logisticProb eta) = Real.exp eta := by
  unfold odds logisticProb
  have hexp : 0 < Real.exp (-eta) := Real.exp_pos _
  have hden : 1 + Real.exp (-eta) ≠ 0 := by linarith
  have hexp_ne : Real.exp (-eta) ≠ 0 := ne_of_gt hexp
  have h1 : 1 - 1 / (1 + Real.exp (-eta)) = Real.exp (-eta) / (1 + Real.exp (-eta)) := by
    field_simp [hden]
    ring
  rw [h1]
  have h2 : 1 / (1 + Real.exp (-eta)) / (Real.exp (-eta) / (1 + Real.exp (-eta))) =
      (Real.exp (-eta))⁻¹ := by
    field_simp [hden, hexp_ne]
  rw [h2, ← Real.exp_neg, neg_neg]

private lemma adjustedOR_eq_exp (eta_cov beta x1 x2 : ℝ) :
    adjustedOR eta_cov beta x1 x2 = Real.exp (beta * (x2 - x1)) := by
  unfold adjustedOR hierLogitProb
  rw [odds_logisticProb, odds_logisticProb, ← Real.exp_sub]
  congr 1
  ring

theorem solution_logistic_biomarker_separation : TargetLogisticBiomarkerSeparation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eta
    obtain ⟨hpos, hlt1⟩ := logisticProb_bounds eta
    have hodds := odds_logisticProb eta
    refine ⟨hpos, hlt1, hodds, ?_⟩
    rw [hodds, Real.log_exp]
  · intro eta_cov beta x1 x2
    refine ⟨adjustedOR_eq_exp eta_cov beta x1 x2, ?_⟩
    intro hbeta hx
    rw [adjustedOR_eq_exp]
    have hmul : 0 < beta * (x2 - x1) := mul_pos hbeta (sub_pos.mpr hx)
    refine ⟨Real.one_lt_exp_iff.mpr hmul, ?_⟩
    unfold hierLogitProb logisticProb
    have he1 : 0 < Real.exp (-(eta_cov + beta * x1)) := Real.exp_pos _
    have he2 : 0 < Real.exp (-(eta_cov + beta * x2)) := Real.exp_pos _
    have hlt_exp : Real.exp (-(eta_cov + beta * x2)) < Real.exp (-(eta_cov + beta * x1)) := by
      apply Real.exp_lt_exp.mpr
      linarith
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · intro eta_cov beta x
    dsimp only
    set p := hierLogitProb eta_cov beta x
    have hderiv : HasDerivAt (fun u : ℝ => hierLogitProb eta_cov beta u) (beta * p * (1 - p)) x := by
      unfold hierLogitProb logisticProb
      have hlin : HasDerivAt (fun u : ℝ => -(eta_cov + beta * u)) (-beta) x := by
        have hfun : (fun u : ℝ => -(eta_cov + beta * u)) = (fun u : ℝ => -eta_cov + (-beta) * u) :=
          funext fun u => by ring
        rw [hfun]
        have h1 : HasDerivAt (fun u : ℝ => -eta_cov + (-beta) * u) (0 + (-beta) * 1) x :=
          (hasDerivAt_const x (-eta_cov)).add ((hasDerivAt_id x).const_mul (-beta))
        exact h1.congr_deriv (by ring)
      have hden : HasDerivAt (fun u : ℝ => 1 + Real.exp (-(eta_cov + beta * u)))
          (0 + Real.exp (-(eta_cov + beta * x)) * (-beta)) x :=
        (hasDerivAt_const x (1 : ℝ)).add hlin.exp
      have hden_ne : 1 + Real.exp (-(eta_cov + beta * x)) ≠ 0 := by
        have := Real.exp_pos (-(eta_cov + beta * x))
        linarith
      have hq := (hasDerivAt_const x (1 : ℝ)).div hden hden_ne
      refine hq.congr_deriv ?_
      simp only [p, hierLogitProb, logisticProb]
      field_simp [hden_ne]
      ring
    refine ⟨hderiv, ?_⟩
    intro hbeta
    obtain ⟨hp_pos, hp_lt1⟩ := logisticProb_bounds (eta_cov + beta * x)
    have hdiff_id : beta / 4 - beta * p * (1 - p) = beta * (p - 1 / 2) ^ 2 := by ring
    refine ⟨mul_pos (mul_pos hbeta hp_pos) (sub_pos.mpr hp_lt1), ?_, ?_⟩
    · have hsq : 0 ≤ beta * (p - 1 / 2) ^ 2 := mul_nonneg (le_of_lt hbeta) (sq_nonneg _)
      linarith
    · constructor
      · intro heq
        have hmul0 : beta * (p - 1 / 2) ^ 2 = 0 := by linarith
        have hsq0 : (p - 1 / 2) ^ 2 = 0 := (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hbeta)
        have hp_half : p = 1 / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        have hden_ne : 1 + Real.exp (-(eta_cov + beta * x)) ≠ 0 := by
          have := Real.exp_pos (-(eta_cov + beta * x))
          linarith
        have hp_def : 1 / (1 + Real.exp (-(eta_cov + beta * x))) = 1 / 2 := hp_half
        have hexp1 : Real.exp (-(eta_cov + beta * x)) = 1 := by
          have : 1 + Real.exp (-(eta_cov + beta * x)) = 2 := by
            field_simp [hden_ne] at hp_def
            linarith
          linarith
        have hneg0 : -(eta_cov + beta * x) = 0 :=
          Real.exp_injective (by rw [hexp1, Real.exp_zero])
        linarith
      · intro hzero
        have hp_half : p = 1 / 2 := by
          change logisticProb (eta_cov + beta * x) = 1 / 2
          rw [hzero]
          unfold logisticProb
          norm_num
        rw [hp_half]
        ring
  · intro eta_cov beta x tau hbeta htau0 htau1
    set eta := eta_cov + beta * x
    have h1mtau : 0 < 1 - tau := sub_pos.mpr htau1
    have hden_pos : 0 < 1 + Real.exp (-eta) := by
      have := Real.exp_pos (-eta)
      linarith
    have htau_div_pos : 0 < tau / (1 - tau) := div_pos htau0 h1mtau
    have hstep1 : tau < logisticProb eta ↔ tau / (1 - tau) < Real.exp eta := by
      unfold logisticProb
      constructor
      · intro hlt
        have h1 : tau * (1 + Real.exp (-eta)) < 1 := (lt_div_iff₀ hden_pos).mp hlt
        have h2 : tau * Real.exp (-eta) < 1 - tau := by linarith
        have h3 : tau / (1 - tau) < (Real.exp (-eta))⁻¹ := by
          rw [div_lt_iff₀ h1mtau]
          have hpos_inv : 0 < (Real.exp (-eta))⁻¹ := inv_pos.mpr (Real.exp_pos _)
          have := mul_lt_mul_of_pos_right h2 hpos_inv
          have hne : Real.exp (-eta) ≠ 0 := ne_of_gt (Real.exp_pos _)
          have hsimp : tau * Real.exp (-eta) * (Real.exp (-eta))⁻¹ = tau := by
            field_simp [hne]
          linarith
        rwa [← Real.exp_neg, neg_neg] at h3
      · intro hlt
        have h1 : tau < Real.exp eta * (1 - tau) := (div_lt_iff₀ h1mtau).mp hlt
        have hpos_neg : 0 < Real.exp (-eta) := Real.exp_pos _
        have hmul := mul_lt_mul_of_pos_right h1 hpos_neg
        have hcancel : Real.exp eta * (1 - tau) * Real.exp (-eta) = 1 - tau := by
          calc Real.exp eta * (1 - tau) * Real.exp (-eta)
              = (1 - tau) * (Real.exp eta * Real.exp (-eta)) := by ring
            _ = (1 - tau) * Real.exp (eta + -eta) := by rw [← Real.exp_add]
            _ = 1 - tau := by rw [add_neg_cancel, Real.exp_zero, mul_one]
        rw [hcancel] at hmul
        have h2 : tau * (1 + Real.exp (-eta)) < 1 := by linarith
        exact (lt_div_iff₀ hden_pos).mpr h2
    have hstep2 : tau / (1 - tau) < Real.exp eta ↔ Real.log (tau / (1 - tau)) < eta := by
      constructor
      · intro h
        have := Real.log_lt_log htau_div_pos h
        rwa [Real.log_exp] at this
      · intro h
        have := Real.exp_lt_exp.mpr h
        rwa [Real.exp_log htau_div_pos] at this
    have hstep3 : Real.log (tau / (1 - tau)) < eta_cov + beta * x ↔
        (Real.log (tau / (1 - tau)) - eta_cov) / beta < x := by
      rw [div_lt_iff₀ hbeta]
      constructor <;> intro h <;> linarith
    exact hstep1.trans (hstep2.trans hstep3)
  · intro eta_cov beta s1 s2 hs1 hs2
    rw [adjustedOR_eq_exp]
    unfold log10Biomarker
    rw [Real.rpow_def_of_pos (div_pos hs2 hs1), Real.log_div (ne_of_gt hs2) (ne_of_gt hs1)]
    congr 1
    ring
  · intro eta_cov beta s hs
    rw [adjustedOR_eq_exp]
    unfold log10Biomarker
    have hlog10_ne : Real.log 10 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [Real.log_mul (by norm_num) (ne_of_gt hs)]
    congr 1
    field_simp [hlog10_ne]
    ring

end BioProblems.Proofs.PatlakBBBPermeability
