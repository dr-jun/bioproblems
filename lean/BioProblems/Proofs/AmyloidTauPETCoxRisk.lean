import BioProblems.Statements.AmyloidTauPETCoxRisk

/-!
# Verified Proofs for Amyloid & Tau PET Cox Proportional-Hazards Risk Model

Machine-checked Lean 4 proofs for Ossenkoppele et al. (2022), *Nature Medicine* 28:2381–2387
(`PMC9671808`, DOI `10.1038/s41591-022-02049-x`):
1. `solution_cox_survival_risk_ordering`: Survival/cumulative-risk monotonicity, HR sensitivity
   derivative, strict ordering across all four AT PET biomarker stages (MCI and dementia), and
   50% conversion cumulative-hazard ordering.
2. `solution_log_hazard_linearity_and_wald_ci`: Log-hazard linearity, covariate-adjusted
   reference-group invariance, Wald CI positivity/geometric-mean symmetry, and formal
   impossibility + exact correction (`81/1598 ≈ 0.0507`) for the Table 2 `80+` dementia `A+T-`
   CI erratum (`0.90 (0.50–15.98)`).
3. `solution_competing_risk_conversion_bounds`: Exact constant-hazard and general time-varying
   competing-risk conversion conservation, integration-by-parts decomposition, two-sided sandwich
   bounds against naive Cox risk, asymptotic lifetime ceiling, and strict AT-stage ordering
   preservation under arbitrary shared competing mortality.
-/

namespace BioProblems.Proofs.AmyloidTauPETCoxRisk

open BioProblems.Statements.AmyloidTauPETCoxRisk
open scoped BigOperators

private lemma coxSurvival_strictAnti_of_lt_one {S0 HR1 HR2 : ℝ}
    (hS0 : 0 < S0) (hS01 : S0 < 1) (h12 : HR1 < HR2) :
    coxSurvival S0 HR2 < coxSurvival S0 HR1 := by
  unfold coxSurvival
  exact Real.rpow_lt_rpow_of_exponent_gt hS0 hS01 h12

private lemma coxCumRisk_strictMono_of_lt_one {S0 HR1 HR2 : ℝ}
    (hS0 : 0 < S0) (hS01 : S0 < 1) (h12 : HR1 < HR2) :
    coxCumRisk S0 HR1 < coxCumRisk S0 HR2 := by
  have h := coxSurvival_strictAnti_of_lt_one hS0 hS01 h12
  unfold coxCumRisk coxSurvival at *
  linarith

theorem solution_cox_survival_risk_ordering : TargetCoxSurvivalRiskOrdering := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro H0 HR
    unfold survivalFromCumHazard coxSurvival
    rw [Real.rpow_def_of_pos (Real.exp_pos (-H0)), Real.log_exp]
    congr 1
    ring
  · intro S0 HR1 HR2 hS0 hS01 hHR1 h12
    have hpos2 : 0 < coxSurvival S0 HR2 := Real.rpow_pos_of_pos hS0 HR2
    have hanti : coxSurvival S0 HR2 < coxSurvival S0 HR1 :=
      coxSurvival_strictAnti_of_lt_one hS0 hS01 h12
    have hlt1 : coxSurvival S0 HR1 < 1 := by
      unfold coxSurvival
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_gt hS0 hS01 hHR1
    unfold coxCumRisk coxSurvival at *
    exact ⟨hpos2, hanti, hlt1, by linarith, by linarith, by linarith⟩
  · intro S0 HR hS0 hS01
    have hfun : (fun r => coxCumRisk S0 r) = (fun r => 1 - Real.exp (Real.log S0 * r)) := by
      funext r
      unfold coxCumRisk
      rw [Real.rpow_def_of_pos hS0]
    rw [hfun]
    have hlin : HasDerivAt (fun r : ℝ => Real.log S0 * r) (Real.log S0 * 1) HR :=
      (hasDerivAt_id HR).const_mul (Real.log S0)
    have hexp : HasDerivAt (fun r : ℝ => Real.exp (Real.log S0 * r))
        (Real.exp (Real.log S0 * HR) * (Real.log S0 * 1)) HR :=
      hlin.exp
    have hsub : HasDerivAt (fun r : ℝ => 1 - Real.exp (Real.log S0 * r))
        (0 - Real.exp (Real.log S0 * HR) * (Real.log S0 * 1)) HR :=
      (hasDerivAt_const HR (1 : ℝ)).sub hexp
    have hval : 0 - Real.exp (Real.log S0 * HR) * (Real.log S0 * 1) =
        -(S0 ^ HR * Real.log S0) := by
      rw [Real.rpow_def_of_pos hS0]
      ring
    rw [hval] at hsub
    have hlogneg : Real.log S0 < 0 := Real.log_neg hS0 hS01
    have hrpowpos : 0 < S0 ^ HR := Real.rpow_pos_of_pos hS0 HR
    have hmulneg : S0 ^ HR * Real.log S0 < 0 := mul_neg_of_pos_of_neg hrpowpos hlogneg
    exact ⟨hsub, by linarith⟩
  · intro S0 hS0 hS01
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact coxSurvival_strictAnti_of_lt_one hS0 hS01 (by unfold mciHR; norm_num)
    · exact coxSurvival_strictAnti_of_lt_one hS0 hS01 (by unfold mciHR; norm_num)
    · exact coxSurvival_strictAnti_of_lt_one hS0 hS01 (by unfold mciHR; norm_num)
    · exact coxCumRisk_strictMono_of_lt_one hS0 hS01 (by unfold mciHR; norm_num)
    · exact coxCumRisk_strictMono_of_lt_one hS0 hS01 (by unfold mciHR; norm_num)
    · exact coxCumRisk_strictMono_of_lt_one hS0 hS01 (by unfold mciHR; norm_num)
    · exact coxCumRisk_strictMono_of_lt_one hS0 hS01 (by unfold mciHRTable2; norm_num)
    · exact coxCumRisk_strictMono_of_lt_one hS0 hS01 (by unfold mciHRTable2; norm_num)
    · exact coxCumRisk_strictMono_of_lt_one hS0 hS01 (by unfold mciHRTable2; norm_num)
    · exact coxCumRisk_strictMono_of_lt_one hS0 hS01 (by unfold dementiaHRTable2; norm_num)
    · exact coxCumRisk_strictMono_of_lt_one hS0 hS01 (by unfold dementiaHRTable2; norm_num)
    · exact coxCumRisk_strictMono_of_lt_one hS0 hS01 (by unfold dementiaHRTable2; norm_num)
  · intro HR hHR
    unfold survivalFromCumHazard medianCumHazard
    have hHRne : HR ≠ 0 := ne_of_gt hHR
    have harg : -HR * (Real.log 2 / HR) = -Real.log 2 := by
      field_simp [hHRne]
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    unfold medianCumHazard mciHR
    refine ⟨?_, ?_, ?_⟩
    · exact div_lt_div_of_pos_left hlog2 (by norm_num) (by norm_num)
    · exact div_lt_div_of_pos_left hlog2 (by norm_num) (by norm_num)
    · exact div_lt_div_of_pos_left hlog2 (by norm_num) (by norm_num)

private lemma waldCI_product (betaHat se z : ℝ) :
    waldCILower betaHat se z * waldCIUpper betaHat se z = (Real.exp betaHat) ^ 2 := by
  unfold waldCILower waldCIUpper
  rw [← Real.exp_add]
  have harg : (betaHat - z * se) + (betaHat + z * se) = betaHat + betaHat := by ring
  rw [harg, Real.exp_add, sq]

theorem solution_log_hazard_linearity_and_wald_ci : TargetLogHazardLinearityAndWaldCI := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d h0 beta x t hh0
    unfold coxHazard coxHR
    have hexp : 0 < Real.exp (linearPredictor beta x) := Real.exp_pos _
    refine ⟨mul_pos hh0 hexp, ?_⟩
    rw [Real.log_mul (ne_of_gt hh0) (ne_of_gt hexp), Real.log_exp]
  · intro d beta x y a b
    unfold linearPredictor
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  · intro d h0 beta x1 x2 z t hh0
    have hadd1 : linearPredictor beta (fun i => x1 i + z i) =
        linearPredictor beta x1 + linearPredictor beta z := by
      unfold linearPredictor
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    have hadd2 : linearPredictor beta (fun i => x2 i + z i) =
        linearPredictor beta x2 + linearPredictor beta z := by
      unfold linearPredictor
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    have hsub : linearPredictor beta (fun i => x2 i - x1 i) =
        linearPredictor beta x2 - linearPredictor beta x1 := by
      unfold linearPredictor
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    have h0ne : h0 t ≠ 0 := ne_of_gt hh0
    have hzne : Real.exp (linearPredictor beta z) ≠ 0 := ne_of_gt (Real.exp_pos _)
    constructor
    · unfold coxHazard coxHR
      rw [hadd1, hadd2, Real.exp_add, Real.exp_add]
      field_simp [h0ne, hzne]
    · unfold coxHR
      rw [hsub, Real.exp_sub]
  · intro betaHat se z hse hz
    have hmargin : 0 < z * se := mul_pos hz hse
    have hprod := waldCI_product betaHat se z
    refine ⟨Real.exp_pos _, ?_, ?_, hprod, ?_, ?_, ?_⟩
    · unfold waldCILower
      exact Real.exp_lt_exp.mpr (by linarith)
    · unfold waldCIUpper
      exact Real.exp_lt_exp.mpr (by linarith)
    · rw [hprod, Real.sqrt_sq (le_of_lt (Real.exp_pos betaHat))]
    · unfold waldCILower waldCIUpper
      rw [Real.log_exp, Real.log_exp]
      ring
    · unfold waldCILower
      rw [Real.one_lt_exp_iff]
      constructor <;> intro h <;> linarith
  · rintro ⟨betaHat, se, z, _, _, hHR, hL, hU⟩
    have hprod := waldCI_product betaHat se z
    have hHR_le : Real.exp betaHat ≤ 905 / 1000 := by
      have := (abs_le.mp hHR).2
      linarith
    have hHR_pos : 0 < Real.exp betaHat := Real.exp_pos betaHat
    have hL_ge : 495 / 1000 ≤ waldCILower betaHat se z := by
      have := (abs_le.mp hL).1
      linarith
    have hU_ge : 15975 / 1000 ≤ waldCIUpper betaHat se z := by
      have := (abs_le.mp hU).1
      linarith
    nlinarith
  · intro betaHat se z hHR hU
    have hprod := waldCI_product betaHat se z
    rw [hHR, hU] at hprod
    have hL : waldCILower betaHat se z = 81 / 1598 := by linarith
    refine ⟨hL, ?_, ?_⟩
    · rw [hL]; norm_num
    · rw [hL]; norm_num

private lemma cumHazard_bounds {F f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hF0 : F 0 = 0)
    (hderiv : ∀ u ∈ Set.Icc 0 t, HasDerivAt F (f u) u)
    (hcont : ContinuousOn f (Set.Icc 0 t))
    (hnonneg : ∀ u ∈ Set.Icc 0 t, 0 ≤ f u) :
    ∀ u ∈ Set.Icc 0 t, 0 ≤ F u ∧ F u ≤ F t := by
  intro u hu
  have hsub1 : Set.Icc 0 u ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hu.2
  have hsub2 : Set.Icc u t ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_left hu.1
  have hint1 : IntervalIntegrable f MeasureTheory.volume 0 u :=
    (hcont.mono hsub1).intervalIntegrable_of_Icc hu.1
  have hint2 : IntervalIntegrable f MeasureTheory.volume u t :=
    (hcont.mono hsub2).intervalIntegrable_of_Icc hu.2
  have hftc1 : ∫ s in (0 : ℝ)..u, f s = F u - F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hint1
    intro s hs
    rw [Set.uIcc_of_le hu.1] at hs
    exact hderiv s (hsub1 hs)
  have hftc2 : ∫ s in u..t, f s = F t - F u := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hint2
    intro s hs
    rw [Set.uIcc_of_le hu.2] at hs
    exact hderiv s (hsub2 hs)
  have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..u, f s :=
    intervalIntegral.integral_nonneg hu.1 (fun s hs => hnonneg s (hsub1 hs))
  have hnn2 : 0 ≤ ∫ s in u..t, f s :=
    intervalIntegral.integral_nonneg hu.2 (fun s hs => hnonneg s (hsub2 hs))
  have _ := ht
  constructor <;> linarith

private lemma generalCompeting_props
    {cumH0 cumDeath h0 deathRate : ℝ → ℝ} {HR t : ℝ}
    (ht : 0 ≤ t) (hHR : 0 < HR)
    (hH0_zero : cumH0 0 = 0) (hD_zero : cumDeath 0 = 0)
    (hH0_deriv : ∀ u ∈ Set.Icc 0 t, HasDerivAt cumH0 (h0 u) u)
    (hD_deriv : ∀ u ∈ Set.Icc 0 t, HasDerivAt cumDeath (deathRate u) u)
    (hh0_cont : ContinuousOn h0 (Set.Icc 0 t))
    (hD_cont : ContinuousOn deathRate (Set.Icc 0 t))
    (hh0_nonneg : ∀ u ∈ Set.Icc 0 t, 0 ≤ h0 u)
    (hD_nonneg : ∀ u ∈ Set.Icc 0 t, 0 ≤ deathRate u) :
    (generalCompetingCIF cumH0 cumDeath h0 HR t +
      generalCompetingMortCIF cumH0 cumDeath deathRate HR t +
      Real.exp (-(HR * cumH0 t + cumDeath t)) = 1) ∧
    (generalCompetingCIF cumH0 cumDeath h0 HR t =
      Real.exp (-cumDeath t) * (1 - Real.exp (-HR * cumH0 t)) +
        ∫ u in (0 : ℝ)..t, (1 - Real.exp (-HR * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u) ∧
    (Real.exp (-cumDeath t) * (1 - Real.exp (-HR * cumH0 t)) ≤
      generalCompetingCIF cumH0 cumDeath h0 HR t) ∧
    (generalCompetingCIF cumH0 cumDeath h0 HR t ≤ 1 - Real.exp (-HR * cumH0 t)) := by
  have hH0_cont : ContinuousOn cumH0 (Set.Icc 0 t) :=
    fun u hu => (hH0_deriv u hu).continuousAt.continuousWithinAt
  have hCD_cont : ContinuousOn cumDeath (Set.Icc 0 t) :=
    fun u hu => (hD_deriv u hu).continuousAt.continuousWithinAt
  have hH0_bds := cumHazard_bounds ht hH0_zero hH0_deriv hh0_cont hh0_nonneg
  have hCD_bds := cumHazard_bounds ht hD_zero hD_deriv hD_cont hD_nonneg
  have hexpAll_cont : ContinuousOn (fun u => Real.exp (-(HR * cumH0 u + cumDeath u))) (Set.Icc 0 t) :=
    ((continuousOn_const.mul hH0_cont).add hCD_cont).neg.rexp
  have hcif1_cont : ContinuousOn (fun u => Real.exp (-(HR * cumH0 u + cumDeath u)) * (HR * h0 u))
      (Set.Icc 0 t) :=
    hexpAll_cont.mul (continuousOn_const.mul hh0_cont)
  have hcif2_cont : ContinuousOn (fun u => Real.exp (-(HR * cumH0 u + cumDeath u)) * deathRate u)
      (Set.Icc 0 t) :=
    hexpAll_cont.mul hD_cont
  have hibp_cont : ContinuousOn
      (fun u => (1 - Real.exp (-HR * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u) (Set.Icc 0 t) :=
    ((continuousOn_const.sub ((continuousOn_const.mul hH0_cont).rexp)).mul
      (hCD_cont.neg.rexp)).mul hD_cont
  have hint1 : IntervalIntegrable (fun u => Real.exp (-(HR * cumH0 u + cumDeath u)) * (HR * h0 u))
      MeasureTheory.volume 0 t := hcif1_cont.intervalIntegrable_of_Icc ht
  have hint2 : IntervalIntegrable (fun u => Real.exp (-(HR * cumH0 u + cumDeath u)) * deathRate u)
      MeasureTheory.volume 0 t := hcif2_cont.intervalIntegrable_of_Icc ht
  have hint_ibp : IntervalIntegrable
      (fun u => (1 - Real.exp (-HR * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u)
      MeasureTheory.volume 0 t := hibp_cont.intervalIntegrable_of_Icc ht
  -- (1) Conservation law via FTC on F(u) = -exp(-(HR * cumH0 u + cumDeath u))
  have hcons : generalCompetingCIF cumH0 cumDeath h0 HR t +
      generalCompetingMortCIF cumH0 cumDeath deathRate HR t +
      Real.exp (-(HR * cumH0 t + cumDeath t)) = 1 := by
    unfold generalCompetingCIF generalCompetingMortCIF
    rw [← intervalIntegral.integral_add hint1 hint2]
    have hftc : ∫ u in (0 : ℝ)..t,
        (Real.exp (-(HR * cumH0 u + cumDeath u)) * (HR * h0 u) +
         Real.exp (-(HR * cumH0 u + cumDeath u)) * deathRate u) =
        (-Real.exp (-(HR * cumH0 t + cumDeath t))) - (-Real.exp (-(HR * cumH0 0 + cumDeath 0))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => -Real.exp (-(HR * cumH0 s + cumDeath s))) ?_ (hint1.add hint2)
      intro u hu
      rw [Set.uIcc_of_le ht] at hu
      have hd1 : HasDerivAt (fun s => HR * cumH0 s + cumDeath s) (HR * h0 u + deathRate u) u :=
        ((hH0_deriv u hu).const_mul HR).add (hD_deriv u hu)
      have hd2 : HasDerivAt (fun s => -(HR * cumH0 s + cumDeath s)) (-(HR * h0 u + deathRate u)) u :=
        hd1.neg
      have hd3 : HasDerivAt (fun s => -Real.exp (-(HR * cumH0 s + cumDeath s)))
          (-(Real.exp (-(HR * cumH0 u + cumDeath u)) * (-(HR * h0 u + deathRate u)))) u :=
        hd2.exp.neg
      have hval : -(Real.exp (-(HR * cumH0 u + cumDeath u)) * (-(HR * h0 u + deathRate u))) =
          Real.exp (-(HR * cumH0 u + cumDeath u)) * (HR * h0 u) +
          Real.exp (-(HR * cumH0 u + cumDeath u)) * deathRate u := by ring
      rwa [hval] at hd3
    rw [hftc, hH0_zero, hD_zero]
    simp
  -- (2) Integration-by-parts identity via FTC on G(u) = exp(-cumDeath u) * (1 - exp(-HR * cumH0 u))
  have hibp : generalCompetingCIF cumH0 cumDeath h0 HR t =
      Real.exp (-cumDeath t) * (1 - Real.exp (-HR * cumH0 t)) +
        ∫ u in (0 : ℝ)..t, (1 - Real.exp (-HR * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u := by
    have hftc : ∫ u in (0 : ℝ)..t,
        (Real.exp (-(HR * cumH0 u + cumDeath u)) * (HR * h0 u) -
         (1 - Real.exp (-HR * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u) =
        Real.exp (-cumDeath t) * (1 - Real.exp (-HR * cumH0 t)) -
        Real.exp (-cumDeath 0) * (1 - Real.exp (-HR * cumH0 0)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => Real.exp (-cumDeath s) * (1 - Real.exp (-HR * cumH0 s))) ?_ (hint1.sub hint_ibp)
      intro u hu
      rw [Set.uIcc_of_le ht] at hu
      have hS2 : HasDerivAt (fun s => Real.exp (-cumDeath s))
          (Real.exp (-cumDeath u) * (-deathRate u)) u :=
        (hD_deriv u hu).neg.exp
      have hF1 : HasDerivAt (fun s => 1 - Real.exp (-HR * cumH0 s))
          (0 - Real.exp (-HR * cumH0 u) * (-HR * h0 u)) u :=
        (hasDerivAt_const u (1 : ℝ)).sub ((hH0_deriv u hu).const_mul (-HR)).exp
      have hmul := hS2.mul hF1
      have hval : (Real.exp (-cumDeath u) * (-deathRate u)) * (1 - Real.exp (-HR * cumH0 u)) +
          Real.exp (-cumDeath u) * (0 - Real.exp (-HR * cumH0 u) * (-HR * h0 u)) =
          Real.exp (-(HR * cumH0 u + cumDeath u)) * (HR * h0 u) -
          (1 - Real.exp (-HR * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u := by
        have hexp_comb : Real.exp (-cumDeath u) * Real.exp (-HR * cumH0 u) =
            Real.exp (-(HR * cumH0 u + cumDeath u)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← hexp_comb]
        ring
      rwa [hval] at hmul
    rw [intervalIntegral.integral_sub hint1 hint_ibp] at hftc
    rw [hH0_zero, hD_zero] at hftc
    simp only [mul_zero, neg_zero, Real.exp_zero, sub_self, mul_zero, sub_zero] at hftc
    unfold generalCompetingCIF
    linarith
  -- (3) Lower sandwich bound from non-negativity of the IBP integral term
  have hlower : Real.exp (-cumDeath t) * (1 - Real.exp (-HR * cumH0 t)) ≤
      generalCompetingCIF cumH0 cumDeath h0 HR t := by
    rw [hibp]
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..t,
        (1 - Real.exp (-HR * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u := by
      refine intervalIntegral.integral_nonneg ht ?_
      intro u hu
      have hHnn : 0 ≤ cumH0 u := (hH0_bds u hu).1
      have hexp_le : Real.exp (-HR * cumH0 u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        nlinarith
      exact mul_nonneg (mul_nonneg (by linarith) (le_of_lt (Real.exp_pos _))) (hD_nonneg u hu)
    linarith
  -- (4) Upper sandwich bound against naive Cox risk 1 - exp(-HR * cumH0 t)
  have hupper : generalCompetingCIF cumH0 cumDeath h0 HR t ≤ 1 - Real.exp (-HR * cumH0 t) := by
    have hnaive_cont : ContinuousOn (fun u => Real.exp (-HR * cumH0 u) * (HR * h0 u)) (Set.Icc 0 t) :=
      ((continuousOn_const.mul hH0_cont).rexp).mul (continuousOn_const.mul hh0_cont)
    have hnaive_int : IntervalIntegrable (fun u => Real.exp (-HR * cumH0 u) * (HR * h0 u))
        MeasureTheory.volume 0 t := hnaive_cont.intervalIntegrable_of_Icc ht
    have hnaive_ftc : ∫ u in (0 : ℝ)..t, Real.exp (-HR * cumH0 u) * (HR * h0 u) =
        1 - Real.exp (-HR * cumH0 t) := by
      have hftc : ∫ u in (0 : ℝ)..t, Real.exp (-HR * cumH0 u) * (HR * h0 u) =
          (-Real.exp (-HR * cumH0 t)) - (-Real.exp (-HR * cumH0 0)) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s => -Real.exp (-HR * cumH0 s)) ?_ hnaive_int
        intro u hu
        rw [Set.uIcc_of_le ht] at hu
        have hd : HasDerivAt (fun s => -Real.exp (-HR * cumH0 s))
            (-(Real.exp (-HR * cumH0 u) * (-HR * h0 u))) u :=
          ((hH0_deriv u hu).const_mul (-HR)).exp.neg
        have hval : -(Real.exp (-HR * cumH0 u) * (-HR * h0 u)) =
            Real.exp (-HR * cumH0 u) * (HR * h0 u) := by ring
        rwa [hval] at hd
      rw [hftc, hH0_zero]
      simp
      ring
    unfold generalCompetingCIF
    rw [← hnaive_ftc]
    refine intervalIntegral.integral_mono_on ht hint1 hnaive_int ?_
    intro u hu
    have hDnn : 0 ≤ cumDeath u := (hCD_bds u hu).1
    have hexp_le : Real.exp (-(HR * cumH0 u + cumDeath u)) ≤ Real.exp (-HR * cumH0 u) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_right hexp_le (mul_nonneg (le_of_lt hHR) (hh0_nonneg u hu))
  exact ⟨hcons, hibp, hlower, hupper⟩

private lemma generalCompetingCIF_strictMono_HR
    {cumH0 cumDeath h0 deathRate : ℝ → ℝ} {HR1 HR2 t : ℝ}
    (ht : 0 ≤ t) (hHR1 : 0 < HR1) (h12 : HR1 < HR2)
    (hH0_zero : cumH0 0 = 0) (hD_zero : cumDeath 0 = 0)
    (hH0_deriv : ∀ u ∈ Set.Icc 0 t, HasDerivAt cumH0 (h0 u) u)
    (hD_deriv : ∀ u ∈ Set.Icc 0 t, HasDerivAt cumDeath (deathRate u) u)
    (hh0_cont : ContinuousOn h0 (Set.Icc 0 t))
    (hD_cont : ContinuousOn deathRate (Set.Icc 0 t))
    (hh0_nonneg : ∀ u ∈ Set.Icc 0 t, 0 ≤ h0 u)
    (hD_nonneg : ∀ u ∈ Set.Icc 0 t, 0 ≤ deathRate u)
    (hH0_pos : 0 < cumH0 t) :
    generalCompetingCIF cumH0 cumDeath h0 HR1 t <
      generalCompetingCIF cumH0 cumDeath h0 HR2 t := by
  have hHR2 : 0 < HR2 := lt_trans hHR1 h12
  have hp1 := generalCompeting_props ht hHR1 hH0_zero hD_zero hH0_deriv hD_deriv
    hh0_cont hD_cont hh0_nonneg hD_nonneg
  have hp2 := generalCompeting_props ht hHR2 hH0_zero hD_zero hH0_deriv hD_deriv
    hh0_cont hD_cont hh0_nonneg hD_nonneg
  rw [hp1.2.1, hp2.2.1]
  have hH0_cont : ContinuousOn cumH0 (Set.Icc 0 t) :=
    fun u hu => (hH0_deriv u hu).continuousAt.continuousWithinAt
  have hCD_cont : ContinuousOn cumDeath (Set.Icc 0 t) :=
    fun u hu => (hD_deriv u hu).continuousAt.continuousWithinAt
  have hH0_bds := cumHazard_bounds ht hH0_zero hH0_deriv hh0_cont hh0_nonneg
  have hbd_lt : Real.exp (-cumDeath t) * (1 - Real.exp (-HR1 * cumH0 t)) <
      Real.exp (-cumDeath t) * (1 - Real.exp (-HR2 * cumH0 t)) := by
    have hexp_lt : Real.exp (-HR2 * cumH0 t) < Real.exp (-HR1 * cumH0 t) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
  have hint_le :
      ∫ u in (0 : ℝ)..t, (1 - Real.exp (-HR1 * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u ≤
      ∫ u in (0 : ℝ)..t, (1 - Real.exp (-HR2 * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u := by
    have hi1 : IntervalIntegrable
        (fun u => (1 - Real.exp (-HR1 * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u)
        MeasureTheory.volume 0 t :=
      (((continuousOn_const.sub ((continuousOn_const.mul hH0_cont).rexp)).mul
        (hCD_cont.neg.rexp)).mul hD_cont).intervalIntegrable_of_Icc ht
    have hi2 : IntervalIntegrable
        (fun u => (1 - Real.exp (-HR2 * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u)
        MeasureTheory.volume 0 t :=
      (((continuousOn_const.sub ((continuousOn_const.mul hH0_cont).rexp)).mul
        (hCD_cont.neg.rexp)).mul hD_cont).intervalIntegrable_of_Icc ht
    refine intervalIntegral.integral_mono_on ht hi1 hi2 ?_
    intro u hu
    have hHnn : 0 ≤ cumH0 u := (hH0_bds u hu).1
    have hexp_le : Real.exp (-HR2 * cumH0 u) ≤ Real.exp (-HR1 * cumH0 u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hfac : 0 ≤ Real.exp (-cumDeath u) * deathRate u :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (hD_nonneg u hu)
    have hrew1 : (1 - Real.exp (-HR1 * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u =
        (1 - Real.exp (-HR1 * cumH0 u)) * (Real.exp (-cumDeath u) * deathRate u) := by ring
    have hrew2 : (1 - Real.exp (-HR2 * cumH0 u)) * Real.exp (-cumDeath u) * deathRate u =
        (1 - Real.exp (-HR2 * cumH0 u)) * (Real.exp (-cumDeath u) * deathRate u) := by ring
    rw [hrew1, hrew2]
    exact mul_le_mul_of_nonneg_right (by linarith) hfac
  linarith

private lemma generalCompetingCIF_const (h1 h2 t : ℝ) (hsum : h1 + h2 ≠ 0) :
    generalCompetingCIF (fun u => u) (fun u => h2 * u) (fun _ => 1) h1 t =
      competingRiskCIF h1 h2 t := by
  unfold generalCompetingCIF competingRiskCIF
  have hint : IntervalIntegrable (fun u => Real.exp (-(h1 * u + h2 * u)) * (h1 * 1))
      MeasureTheory.volume 0 t := by
    have hcont : Continuous (fun u : ℝ => Real.exp (-(h1 * u + h2 * u)) * (h1 * 1)) := by
      fun_prop
    exact hcont.intervalIntegrable 0 t
  have hftc : ∫ u in (0 : ℝ)..t, Real.exp (-(h1 * u + h2 * u)) * (h1 * 1) =
      (-(h1 / (h1 + h2)) * Real.exp (-(h1 + h2) * t)) -
      (-(h1 / (h1 + h2)) * Real.exp (-(h1 + h2) * 0)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s => -(h1 / (h1 + h2)) * Real.exp (-(h1 + h2) * s)) ?_ hint
    intro u _
    have hd1 : HasDerivAt (fun s : ℝ => -(h1 + h2) * s) (-(h1 + h2) * 1) u :=
      (hasDerivAt_id u).const_mul (-(h1 + h2))
    have hd2 : HasDerivAt (fun s : ℝ => -(h1 / (h1 + h2)) * Real.exp (-(h1 + h2) * s))
        (-(h1 / (h1 + h2)) * (Real.exp (-(h1 + h2) * u) * (-(h1 + h2) * 1))) u :=
      hd1.exp.const_mul (-(h1 / (h1 + h2)))
    have harg : -(h1 + h2) * u = -(h1 * u + h2 * u) := by ring
    have hval : -(h1 / (h1 + h2)) * (Real.exp (-(h1 + h2) * u) * (-(h1 + h2) * 1)) =
        Real.exp (-(h1 * u + h2 * u)) * (h1 * 1) := by
      rw [harg]
      field_simp [hsum]
    rwa [hval] at hd2
  rw [hftc]
  simp
  ring

theorem solution_competing_risk_conversion_bounds : TargetCompetingRiskConversionBounds := by
  refine ⟨?_, ?_, ?_⟩
  · intro h1 h2 t hh1 hh2 ht
    have hsum_pos : 0 < h1 + h2 := by linarith
    have hsum_ne : h1 + h2 ≠ 0 := ne_of_gt hsum_pos
    -- Conservation
    have hcons : competingRiskCIF h1 h2 t + competingMortalityCIF h1 h2 t +
        Real.exp (-(h1 + h2) * t) = 1 := by
      unfold competingRiskCIF competingMortalityCIF
      field_simp [hsum_ne]
      ring
    -- Strict lower sandwich bound via strictly increasing auxiliary function k(u)
    have hlower : Real.exp (-h2 * t) * (1 - Real.exp (-h1 * t)) < competingRiskCIF h1 h2 t := by
      let k : ℝ → ℝ := fun u =>
        h1 - (h1 + h2) * Real.exp (-h2 * u) + h2 * Real.exp (-(h1 + h2) * u)
      have hk_deriv : ∀ u : ℝ, HasDerivAt k
          (h2 * (h1 + h2) * Real.exp (-h2 * u) * (1 - Real.exp (-h1 * u))) u := by
        intro u
        have hd1 : HasDerivAt (fun s : ℝ => (h1 + h2) * Real.exp (-h2 * s))
            ((h1 + h2) * (Real.exp (-h2 * u) * (-h2 * 1))) u :=
          ((hasDerivAt_id u).const_mul (-h2)).exp.const_mul (h1 + h2)
        have hd2 : HasDerivAt (fun s : ℝ => h2 * Real.exp (-(h1 + h2) * s))
            (h2 * (Real.exp (-(h1 + h2) * u) * (-(h1 + h2) * 1))) u :=
          ((hasDerivAt_id u).const_mul (-(h1 + h2))).exp.const_mul h2
        have hdk := ((hasDerivAt_const u h1).sub hd1).add hd2
        have hval : 0 - (h1 + h2) * (Real.exp (-h2 * u) * (-h2 * 1)) +
            h2 * (Real.exp (-(h1 + h2) * u) * (-(h1 + h2) * 1)) =
            h2 * (h1 + h2) * Real.exp (-h2 * u) * (1 - Real.exp (-h1 * u)) := by
          have hexp_split : Real.exp (-(h1 + h2) * u) = Real.exp (-h2 * u) * Real.exp (-h1 * u) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp_split]
          ring
        rwa [hval] at hdk
      have hk_mono : StrictMonoOn k (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
        · exact fun u _ => (hk_deriv u).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Ici] at hu
          have hu_pos : 0 < u := hu
          rw [(hk_deriv u).deriv]
          have hexp_lt : Real.exp (-h1 * u) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
          exact mul_pos (mul_pos (mul_pos hh2 hsum_pos) (Real.exp_pos _)) (by linarith)
      have hk_pos : 0 < k t := by
        have hk0 : k 0 = 0 := by simp [k]
        rw [← hk0]
        exact hk_mono (le_refl (0 : ℝ)) (le_of_lt ht) ht
      have hk_eq : k t = h1 * (1 - Real.exp (-(h1 + h2) * t)) -
          (h1 + h2) * (Real.exp (-h2 * t) * (1 - Real.exp (-h1 * t))) := by
        have hexp_split : Real.exp (-(h1 + h2) * t) = Real.exp (-h2 * t) * Real.exp (-h1 * t) := by
          rw [← Real.exp_add]
          congr 1
          ring
        dsimp only [k]
        rw [hexp_split]
        ring
      have hmul_lt : (h1 + h2) * (Real.exp (-h2 * t) * (1 - Real.exp (-h1 * t))) <
          h1 * (1 - Real.exp (-(h1 + h2) * t)) := by linarith
      unfold competingRiskCIF
      rw [div_mul_eq_mul_div, lt_div_iff₀ hsum_pos]
      linarith
    -- Strict upper sandwich bound via strictly increasing auxiliary function g(u)
    have hupper : competingRiskCIF h1 h2 t < 1 - Real.exp (-h1 * t) := by
      let g : ℝ → ℝ := fun u =>
        (h1 + h2) * (1 - Real.exp (-h1 * u)) - h1 * (1 - Real.exp (-(h1 + h2) * u))
      have hg_deriv : ∀ u : ℝ, HasDerivAt g
          (h1 * (h1 + h2) * Real.exp (-h1 * u) * (1 - Real.exp (-h2 * u))) u := by
        intro u
        have hd1 : HasDerivAt (fun s : ℝ => (h1 + h2) * (1 - Real.exp (-h1 * s)))
            ((h1 + h2) * (0 - Real.exp (-h1 * u) * (-h1 * 1))) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul (-h1)).exp).const_mul (h1 + h2)
        have hd2 : HasDerivAt (fun s : ℝ => h1 * (1 - Real.exp (-(h1 + h2) * s)))
            (h1 * (0 - Real.exp (-(h1 + h2) * u) * (-(h1 + h2) * 1))) u :=
          ((hasDerivAt_const u (1 : ℝ)).sub
            ((hasDerivAt_id u).const_mul (-(h1 + h2))).exp).const_mul h1
        have hdg := hd1.sub hd2
        have hval : (h1 + h2) * (0 - Real.exp (-h1 * u) * (-h1 * 1)) -
            h1 * (0 - Real.exp (-(h1 + h2) * u) * (-(h1 + h2) * 1)) =
            h1 * (h1 + h2) * Real.exp (-h1 * u) * (1 - Real.exp (-h2 * u)) := by
          have hexp_split : Real.exp (-(h1 + h2) * u) = Real.exp (-h1 * u) * Real.exp (-h2 * u) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hexp_split]
          ring
        rwa [hval] at hdg
      have hg_mono : StrictMonoOn g (Set.Ici 0) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
        · exact fun u _ => (hg_deriv u).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Ici] at hu
          have hu_pos : 0 < u := hu
          rw [(hg_deriv u).deriv]
          have hexp_lt : Real.exp (-h2 * u) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
          exact mul_pos (mul_pos (mul_pos hh1 hsum_pos) (Real.exp_pos _)) (by linarith)
      have hg_pos : 0 < g t := by
        have hg0 : g 0 = 0 := by simp [g]
        rw [← hg0]
        exact hg_mono (le_refl (0 : ℝ)) (le_of_lt ht) ht
      have hmul_lt : h1 * (1 - Real.exp (-(h1 + h2) * t)) < (h1 + h2) * (1 - Real.exp (-h1 * t)) := by
        dsimp only [g] at hg_pos
        linarith
      unfold competingRiskCIF
      rw [div_mul_eq_mul_div, div_lt_iff₀ hsum_pos]
      linarith
    -- Asymptotic lifetime-risk ceiling
    have hceil1 : competingRiskCIF h1 h2 t < h1 / (h1 + h2) := by
      unfold competingRiskCIF
      have hratio_pos : 0 < h1 / (h1 + h2) := div_pos hh1 hsum_pos
      have hexp_pos : 0 < Real.exp (-(h1 + h2) * t) := Real.exp_pos _
      nlinarith
    have hceil2 : h1 / (h1 + h2) < 1 := (div_lt_one hsum_pos).mpr (by linarith)
    exact ⟨hcons, hlower, hupper, hceil1, hceil2⟩
  · intro h1a h1b h2 t hh1a h12 hh2 ht
    have hsumA : h1a + h2 ≠ 0 := by linarith
    have hsumB : h1b + h2 ≠ 0 := by linarith
    rw [← generalCompetingCIF_const h1a h2 t hsumA, ← generalCompetingCIF_const h1b h2 t hsumB]
    refine generalCompetingCIF_strictMono_HR (le_of_lt ht) hh1a h12 rfl (by ring) ?_ ?_
      continuousOn_const continuousOn_const (fun _ _ => by norm_num) (fun _ _ => le_of_lt hh2) ht
    · intro u _
      exact hasDerivAt_id u
    · intro u _
      simpa using (hasDerivAt_id u).const_mul h2
  · intro cumH0 cumDeath h0 deathRate HR1 HR2 t ht hHR1 h12 hH0_zero hD_zero
      hH0_deriv hD_deriv hh0_cont hD_cont hh0_nonneg hD_nonneg
    have hprops := generalCompeting_props ht hHR1 hH0_zero hD_zero hH0_deriv hD_deriv
      hh0_cont hD_cont hh0_nonneg hD_nonneg
    refine ⟨hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2, ?_⟩
    intro hH0_pos
    exact generalCompetingCIF_strictMono_HR ht hHR1 h12 hH0_zero hD_zero
      hH0_deriv hD_deriv hh0_cont hD_cont hh0_nonneg hD_nonneg hH0_pos

end BioProblems.Proofs.AmyloidTauPETCoxRisk
