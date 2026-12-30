import BioProblems.Statements.AbetaProtofilamentBindingFreeEnergy

/-!
# Proofs for Efficient and Accurate Binding Free Energy Calculation of Aβ9-40 Protofilament Propagation

Complete machine-checked Lean 4 proofs for Christina V. Frost, Nadine Schwierz, and
Martin Zacharias (2025), *Proteins* 93(8):1393–1408 (DOI:10.1002/prot.26683,
PMID:38481374, PMC12260347).
-/

namespace BioProblems.AbetaProtofilamentBindingFreeEnergy

open MeasureTheory

/-! ## Theorem 1: Woo–Roux Thermodynamic Cycle Closure & Invariance -/

private lemma wooRoux_cycle_closure (c : WooRouxCycle) (hc : c.Valid) :
    wooRouxBindEq1 c.dGBindRestr c.dGOBulk c.dGCBulk c.dGASite c.dGOSite c.dGCSite =
      c.dGBindExact := by
  rcases hc with ⟨_, hC0, hZs0, hZsc, hZsco, hZscoa, hZb0, hZbc, hZoB, hS⟩
  unfold wooRouxBindEq1 WooRouxCycle.dGBindRestr WooRouxCycle.dGOBulk WooRouxCycle.dGCBulk
    WooRouxCycle.dGASite WooRouxCycle.dGOSite WooRouxCycle.dGCSite WooRouxCycle.dGBindExact
    WooRouxCycle.IStar
  have hS_ne : c.SStar ≠ 0 := ne_of_gt hS
  have hZoB_ne : c.ZoBulk ≠ 0 := ne_of_gt hZoB
  have hZbc_ne : c.ZBulkC ≠ 0 := ne_of_gt hZbc
  have hZb0_ne : c.ZBulk0 ≠ 0 := ne_of_gt hZb0
  have hZs0_ne : c.ZSite0 ≠ 0 := ne_of_gt hZs0
  have hZsc_ne : c.ZSiteC ≠ 0 := ne_of_gt hZsc
  have hZsco_ne : c.ZSiteCO ≠ 0 := ne_of_gt hZsco
  have hZscoa_ne : c.ZSiteCOA ≠ 0 := ne_of_gt hZscoa
  have hC0_ne : c.C0 ≠ 0 := ne_of_gt hC0
  have harg :
      c.ZSiteCOA / (c.SStar * c.ZoBulk * c.ZBulkC) * c.SStar * c.C0 =
        (c.ZSiteCOA * c.C0) / (c.ZoBulk * c.ZBulkC) := by
    field_simp [hS_ne, hZoB_ne, hZbc_ne]
  rw [harg]
  have h1 : Real.log ((c.ZSiteCOA * c.C0) / (c.ZoBulk * c.ZBulkC)) =
      Real.log c.ZSiteCOA + Real.log c.C0 - (Real.log c.ZoBulk + Real.log c.ZBulkC) := by
    rw [Real.log_div (mul_ne_zero hZscoa_ne hC0_ne) (mul_ne_zero hZoB_ne hZbc_ne),
        Real.log_mul hZscoa_ne hC0_ne, Real.log_mul hZoB_ne hZbc_ne]
  have h2 : Real.log (c.ZBulkC / c.ZBulk0) = Real.log c.ZBulkC - Real.log c.ZBulk0 :=
    Real.log_div hZbc_ne hZb0_ne
  have h3 : Real.log (c.ZSiteCOA / c.ZSiteCO) = Real.log c.ZSiteCOA - Real.log c.ZSiteCO :=
    Real.log_div hZscoa_ne hZsco_ne
  have h4 : Real.log (c.ZSiteCO / c.ZSiteC) = Real.log c.ZSiteCO - Real.log c.ZSiteC :=
    Real.log_div hZsco_ne hZsc_ne
  have h5 : Real.log (c.ZSiteC / c.ZSite0) = Real.log c.ZSiteC - Real.log c.ZSite0 :=
    Real.log_div hZsc_ne hZs0_ne
  have h6 : Real.log ((c.ZSite0 / c.ZBulk0) * c.C0) =
      Real.log c.ZSite0 - Real.log c.ZBulk0 + Real.log c.C0 := by
    rw [Real.log_mul (div_ne_zero hZs0_ne hZb0_ne) hC0_ne, Real.log_div hZs0_ne hZb0_ne]
  rw [h1, h2, h3, h4, h5, h6]
  ring

theorem solution_woo_roux_thermodynamic_cycle_invariance :
    StatementWooRouxThermodynamicCycleInvariance := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact wooRoux_cycle_closure
  · intro c1 c2 hc1 hc2 hbeta hC0 hZs0 hZb0
    rw [wooRoux_cycle_closure c1 hc1, wooRoux_cycle_closure c2 hc2]
    unfold WooRouxCycle.dGBindExact
    rw [hbeta, hC0, hZs0, hZb0]
  · intro beta a b rStar1 rStar2 omega shift W hbeta hr1 hr2
    constructor
    · unfold sepPMFIntegral
      refine intervalIntegral.integral_congr ?_
      intro r _
      simp only [add_sub_add_right_eq_sub]
    · intro hW
      unfold sepPMFIntegral
      have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
      have hr1_ne : rStar1 ≠ 0 := ne_of_gt hr1
      have hr2_ne : rStar2 ≠ 0 := ne_of_gt hr2
      have hratio_pos : 0 < rStar2 / rStar1 := div_pos hr2 hr1
      have hexp_fac :
          Real.exp (-beta * (W rStar1 - W rStar2)) = (rStar1 / rStar2) ^ 2 := by
        rw [hW]
        have h1 : -beta * ((2 / beta) * Real.log (rStar2 / rStar1)) =
            (-2 : ℝ) * Real.log (rStar2 / rStar1) := by
          field_simp [hbeta_ne]
        rw [h1]
        have h2 : (-2 : ℝ) * Real.log (rStar2 / rStar1) =
            Real.log ((rStar1 / rStar2) ^ 2) := by
          rw [Real.log_pow, Real.log_div hr1_ne hr2_ne, Real.log_div hr2_ne hr1_ne]
          push_cast
          ring
        rw [h2, Real.exp_log (by positivity)]
      have hfun :
          (fun r => Real.exp (-beta * (W r - W rStar2))) =
            fun r => (rStar1 / rStar2) ^ 2 * Real.exp (-beta * (W r - W rStar1)) := by
        ext r
        have hsplit :
            -beta * (W r - W rStar2) =
              -beta * (W rStar1 - W rStar2) + -beta * (W r - W rStar1) := by ring
        rw [hsplit, Real.exp_add, hexp_fac]
      rw [hfun, intervalIntegral.integral_const_mul]
      field_simp [hr2_ne]
  · intro c V1 V2 hc hV1 hV2 hC0
    rcases hc with ⟨_, _, hZs0, _, _, _, hZb0, _, _, _⟩
    dsimp only
    unfold WooRouxCycle.dGBindExact
    simp only [hC0]
    have hZs0_ne : c.ZSite0 ≠ 0 := ne_of_gt hZs0
    have hZb0_ne : c.ZBulk0 ≠ 0 := ne_of_gt hZb0
    have hV1_ne : V1 ≠ 0 := ne_of_gt hV1
    have hV2_ne : V2 ≠ 0 := ne_of_gt hV2
    have h1 : Real.log (c.ZSite0 / c.ZBulk0 * (1 / V2)) =
        Real.log (c.ZSite0 / c.ZBulk0) - Real.log V2 := by
      rw [Real.log_mul (div_ne_zero hZs0_ne hZb0_ne) (div_ne_zero one_ne_zero hV2_ne),
          Real.log_div one_ne_zero hV2_ne, Real.log_one]
      ring
    have h2 : Real.log (c.ZSite0 / c.ZBulk0 * (1 / V1)) =
        Real.log (c.ZSite0 / c.ZBulk0) - Real.log V1 := by
      rw [Real.log_mul (div_ne_zero hZs0_ne hZb0_ne) (div_ne_zero one_ne_zero hV1_ne),
          Real.log_div one_ne_zero hV1_ne, Real.log_one]
      ring
    have h3 : Real.log (V2 / V1) = Real.log V2 - Real.log V1 := Real.log_div hV2_ne hV1_ne
    rw [h1, h2, h3]
    ring
  · unfold wooRouxBindEq1
    norm_num

/-! ## Shared Gaussian & Angular Integral Lemmas (Theorems 2 & 3) -/

private lemma integral_gaussian_shift (c x0 : ℝ) :
    (∫ z : ℝ, Real.exp (-c * (z - x0) ^ 2)) = Real.sqrt (Real.pi / c) := by
  have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun z : ℝ => Real.exp (-c * z ^ 2)) x0
  exact hshift.trans (integral_gaussian c)

private lemma integrable_gaussian_shift {c : ℝ} (hc : 0 < c) (x0 : ℝ) :
    Integrable (fun z : ℝ => Real.exp (-c * (z - x0) ^ 2)) volume := by
  have h := integrable_exp_neg_mul_sq hc
  exact h.comp_sub_right x0

private lemma harmonic_complete_square {beta kW kc mu z0 : ℝ}
    (hkW : 0 < kW) (hkc : 0 ≤ kc) (z : ℝ) :
    -beta * (harmonicConfPMF kW mu z + confRestraintPot kc z0 z) =
      (-(beta / 2) * (kW * kc / (kW + kc)) * (mu - z0) ^ 2) +
        (-(beta * (kW + kc) / 2) * (z - (kW * mu + kc * z0) / (kW + kc)) ^ 2) := by
  unfold harmonicConfPMF confRestraintPot
  have hsum_ne : kW + kc ≠ 0 := ne_of_gt (by linarith)
  field_simp [hsum_ne]
  ring

private lemma confFreeEnergyPrintedEq5_gaussian {beta kW kc mu z0 : ℝ}
    (hbeta : 0 < beta) (hkW : 0 < kW) (hkc : 0 ≤ kc) :
    confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu) (confRestraintPot kc z0) =
      Real.sqrt (kW / (kW + kc)) *
        Real.exp (-(beta / 2) * (kW * kc / (kW + kc)) * (mu - z0) ^ 2) := by
  unfold confFreeEnergyPrintedEq5
  have hsum_pos : 0 < kW + kc := by linarith
  have hnum_fun :
      (fun z : ℝ => Real.exp (-beta * (harmonicConfPMF kW mu z + confRestraintPot kc z0 z))) =
        fun z : ℝ =>
          Real.exp (-(beta / 2) * (kW * kc / (kW + kc)) * (mu - z0) ^ 2) *
            Real.exp (-(beta * (kW + kc) / 2) * (z - (kW * mu + kc * z0) / (kW + kc)) ^ 2) := by
    ext z
    rw [harmonic_complete_square hkW hkc z, Real.exp_add]
  have hden_fun :
      (fun z : ℝ => Real.exp (-beta * harmonicConfPMF kW mu z)) =
        fun z : ℝ => Real.exp (-(beta * kW / 2) * (z - mu) ^ 2) := by
    ext z
    unfold harmonicConfPMF
    congr 1
    ring
  rw [hnum_fun, hden_fun, MeasureTheory.integral_const_mul,
      integral_gaussian_shift, integral_gaussian_shift]
  have hnum_arg : Real.pi / (beta * (kW + kc) / 2) = (2 * Real.pi / beta) / (kW + kc) := by
    field_simp [ne_of_gt hbeta, ne_of_gt hsum_pos]
  have hden_arg : Real.pi / (beta * kW / 2) = (2 * Real.pi / beta) / kW := by
    field_simp [ne_of_gt hbeta, ne_of_gt hkW]
  rw [hnum_arg, hden_arg]
  have hC_pos : 0 < 2 * Real.pi / beta := by positivity
  rw [Real.sqrt_div (le_of_lt hC_pos), Real.sqrt_div (le_of_lt hC_pos),
      Real.sqrt_div (le_of_lt hkW)]
  have hsqrtC_ne : Real.sqrt (2 * Real.pi / beta) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hC_pos)
  have hsqrtW_ne : Real.sqrt kW ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hkW)
  have hsqrtS_ne : Real.sqrt (kW + kc) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hsum_pos)
  field_simp [hsqrtC_ne, hsqrtW_ne, hsqrtS_ne]

private lemma confFreeEnergyExact_gaussian {beta kW kc mu z0 : ℝ}
    (hbeta : 0 < beta) (hkW : 0 < kW) (hkc : 0 ≤ kc) :
    confFreeEnergyExact beta (harmonicConfPMF kW mu) (confRestraintPot kc z0) =
      confFreeEnergyGaussianClosed beta kW kc mu z0 := by
  unfold confFreeEnergyExact confFreeEnergyGaussianClosed
  rw [confFreeEnergyPrintedEq5_gaussian hbeta hkW hkc]
  have hsum_pos : 0 < kW + kc := by linarith
  have hsqrt_pos : 0 < Real.sqrt (kW / (kW + kc)) := Real.sqrt_pos.mpr (div_pos hkW hsum_pos)
  rw [Real.log_mul (ne_of_gt hsqrt_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp, Real.log_sqrt
      (le_of_lt (div_pos hkW hsum_pos))]
  have hlog_inv : Real.log (kW / (kW + kc)) = -Real.log (1 + kc / kW) := by
    have h1 : 1 + kc / kW = (kW + kc) / kW := by
      field_simp [ne_of_gt hkW]
    rw [h1, Real.log_div (ne_of_gt hkW) (ne_of_gt hsum_pos),
        Real.log_div (ne_of_gt hsum_pos) (ne_of_gt hkW)]
    ring
  rw [hlog_inv]
  have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
  field_simp [hbeta_ne]
  ring

private lemma axialSurfaceArea_factor (rStar beta ka th0 ph0 : ℝ) :
    axialSurfaceArea rStar beta ka th0 ph0 =
      rStar ^ 2 * polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0 := by
  unfold axialSurfaceArea polarGaussInt azimGaussInt axialRestraintPot
  have hinner : ∀ th : ℝ,
      (∫ ph in (0 : ℝ)..(2 * Real.pi),
        Real.exp (-beta * ((1 / 2 : ℝ) * ka * ((th - th0) ^ 2 + (ph - ph0) ^ 2)))) =
      Real.exp (-(beta * ka / 2) * (th - th0) ^ 2) *
        ∫ ph in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ka / 2) * (ph - ph0) ^ 2) := by
    intro th
    have hf : (fun ph : ℝ =>
        Real.exp (-beta * ((1 / 2 : ℝ) * ka * ((th - th0) ^ 2 + (ph - ph0) ^ 2)))) =
        fun ph : ℝ =>
          Real.exp (-(beta * ka / 2) * (th - th0) ^ 2) *
            Real.exp (-(beta * ka / 2) * (ph - ph0) ^ 2) := by
      ext ph
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hf, intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  have houter :
      (∫ th in (0 : ℝ)..Real.pi,
        Real.sin th *
          (Real.exp (-(beta * ka / 2) * (th - th0) ^ 2) *
            ∫ ph in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ka / 2) * (ph - ph0) ^ 2))) =
      (∫ th in (0 : ℝ)..Real.pi, Real.sin th * Real.exp (-(beta * ka / 2) * (th - th0) ^ 2)) *
        ∫ ph in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ka / 2) * (ph - ph0) ^ 2) := by
    have hmul : (fun th : ℝ =>
        Real.sin th *
          (Real.exp (-(beta * ka / 2) * (th - th0) ^ 2) *
            ∫ ph in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ka / 2) * (ph - ph0) ^ 2))) =
        fun th : ℝ =>
          (Real.sin th * Real.exp (-(beta * ka / 2) * (th - th0) ^ 2)) *
            ∫ ph in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ka / 2) * (ph - ph0) ^ 2) := by
      ext th
      ring
    rw [hmul, intervalIntegral.integral_mul_const]
  rw [houter]
  ring

private lemma orientBulkPrintedEq8_factor (beta ko1 ko2 th0 ph0 ps0 : ℝ) :
    orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 =
      (1 / (8 * Real.pi ^ 2)) *
        polarGaussInt (beta * ko1 / 2) th0 *
        azimGaussInt (beta * ko1 / 2) ph0 *
        azimGaussInt (beta * ko2 / 2) ps0 := by
  unfold orientBulkPrintedEq8 polarGaussInt azimGaussInt orientRestraintPot
  have hps : ∀ th ph : ℝ,
      (∫ ps in (0 : ℝ)..(2 * Real.pi),
        Real.sin th *
          Real.exp (-beta *
            ((1 / 2 : ℝ) * ko1 * ((th - th0) ^ 2 + (ph - ph0) ^ 2) +
              (1 / 2 : ℝ) * ko2 * (ps - ps0) ^ 2))) =
      (Real.sin th * Real.exp (-(beta * ko1 / 2) * (th - th0) ^ 2) *
        Real.exp (-(beta * ko1 / 2) * (ph - ph0) ^ 2)) *
          ∫ ps in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ko2 / 2) * (ps - ps0) ^ 2) := by
    intro th ph
    have hf : (fun ps : ℝ =>
        Real.sin th *
          Real.exp (-beta *
            ((1 / 2 : ℝ) * ko1 * ((th - th0) ^ 2 + (ph - ph0) ^ 2) +
              (1 / 2 : ℝ) * ko2 * (ps - ps0) ^ 2))) =
        fun ps : ℝ =>
          (Real.sin th * Real.exp (-(beta * ko1 / 2) * (th - th0) ^ 2) *
            Real.exp (-(beta * ko1 / 2) * (ph - ph0) ^ 2)) *
            Real.exp (-(beta * ko2 / 2) * (ps - ps0) ^ 2) := by
      ext ps
      have hprod :
          Real.sin th * Real.exp (-(beta * ko1 / 2) * (th - th0) ^ 2) *
              Real.exp (-(beta * ko1 / 2) * (ph - ph0) ^ 2) *
              Real.exp (-(beta * ko2 / 2) * (ps - ps0) ^ 2) =
            Real.sin th *
              ((Real.exp (-(beta * ko1 / 2) * (th - th0) ^ 2) *
                Real.exp (-(beta * ko1 / 2) * (ph - ph0) ^ 2)) *
                Real.exp (-(beta * ko2 / 2) * (ps - ps0) ^ 2)) := by ring
      rw [hprod, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring
    rw [hf, intervalIntegral.integral_const_mul]
  simp_rw [hps]
  have hph : ∀ th : ℝ,
      (∫ ph in (0 : ℝ)..(2 * Real.pi),
        Real.sin th * Real.exp (-(beta * ko1 / 2) * (th - th0) ^ 2) *
          Real.exp (-(beta * ko1 / 2) * (ph - ph0) ^ 2) *
          ∫ ps in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ko2 / 2) * (ps - ps0) ^ 2)) =
      (Real.sin th * Real.exp (-(beta * ko1 / 2) * (th - th0) ^ 2)) *
        ((∫ ph in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ko1 / 2) * (ph - ph0) ^ 2)) *
          (∫ ps in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ko2 / 2) * (ps - ps0) ^ 2))) := by
    intro th
    have hf : (fun ph : ℝ =>
        Real.sin th * Real.exp (-(beta * ko1 / 2) * (th - th0) ^ 2) *
          Real.exp (-(beta * ko1 / 2) * (ph - ph0) ^ 2) *
          ∫ ps in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ko2 / 2) * (ps - ps0) ^ 2)) =
        fun ph : ℝ =>
          (Real.sin th * Real.exp (-(beta * ko1 / 2) * (th - th0) ^ 2)) *
            (Real.exp (-(beta * ko1 / 2) * (ph - ph0) ^ 2) *
              ∫ ps in (0 : ℝ)..(2 * Real.pi), Real.exp (-(beta * ko2 / 2) * (ps - ps0) ^ 2)) := by
      ext ph
      ring
    rw [hf, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  simp_rw [hph]
  rw [intervalIntegral.integral_mul_const]
  ring

private lemma polarGaussInt_zero (th0 : ℝ) : polarGaussInt 0 th0 = 2 := by
  unfold polarGaussInt
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, integral_sin, Real.cos_zero, Real.cos_pi]
  norm_num

private lemma azimGaussInt_zero (ph0 : ℝ) : azimGaussInt 0 ph0 = 2 * Real.pi := by
  unfold azimGaussInt
  simp only [neg_zero, zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero, mul_one]

private lemma polarGaussInt_pos (c th0 : ℝ) : 0 < polarGaussInt c th0 := by
  unfold polarGaussInt
  have hcont : ContinuousOn (fun th => Real.sin th * Real.exp (-c * (th - th0) ^ 2))
      (Set.Icc 0 Real.pi) := by
    fun_prop
  have hnn : ∀ th ∈ Set.Ioc (0 : ℝ) Real.pi,
      0 ≤ Real.sin th * Real.exp (-c * (th - th0) ^ 2) := by
    intro th hth
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hth.1) hth.2)
      (le_of_lt (Real.exp_pos _))
  refine intervalIntegral.integral_pos Real.pi_pos hcont hnn ⟨Real.pi / 2, ?_, ?_⟩
  · constructor <;> linarith [Real.pi_pos]
  · rw [Real.sin_pi_div_two, one_mul]
    exact Real.exp_pos _

private lemma azimGaussInt_pos (c ph0 : ℝ) : 0 < azimGaussInt c ph0 := by
  unfold azimGaussInt
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have hcont : ContinuousOn (fun ph => Real.exp (-c * (ph - ph0) ^ 2))
      (Set.Icc 0 (2 * Real.pi)) := by
    fun_prop
  have hnn : ∀ ph ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), 0 ≤ Real.exp (-c * (ph - ph0) ^ 2) :=
    fun _ _ => le_of_lt (Real.exp_pos _)
  refine intervalIntegral.integral_pos h2pi hcont hnn ⟨0, ?_, Real.exp_pos _⟩
  exact ⟨le_refl 0, le_of_lt h2pi⟩

private lemma polarGaussInt_strictAnti {c1 c2 : ℝ} (hc : c1 < c2) (th0 : ℝ) :
    polarGaussInt c2 th0 < polarGaussInt c1 th0 := by
  unfold polarGaussInt
  have h1 : IntervalIntegrable (fun th => Real.sin th * Real.exp (-c1 * (th - th0) ^ 2))
      volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  have h2 : IntervalIntegrable (fun th => Real.sin th * Real.exp (-c2 * (th - th0) ^ 2))
      volume 0 Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  have hsub :
      (∫ th in (0 : ℝ)..Real.pi, Real.sin th * Real.exp (-c1 * (th - th0) ^ 2)) -
        (∫ th in (0 : ℝ)..Real.pi, Real.sin th * Real.exp (-c2 * (th - th0) ^ 2)) =
      ∫ th in (0 : ℝ)..Real.pi,
        (Real.sin th * Real.exp (-c1 * (th - th0) ^ 2) -
          Real.sin th * Real.exp (-c2 * (th - th0) ^ 2)) :=
    (intervalIntegral.integral_sub h1 h2).symm
  suffices hpos :
      0 < ∫ th in (0 : ℝ)..Real.pi,
        (Real.sin th * Real.exp (-c1 * (th - th0) ^ 2) -
          Real.sin th * Real.exp (-c2 * (th - th0) ^ 2)) by
    linarith
  have hcont : ContinuousOn (fun th =>
      Real.sin th * Real.exp (-c1 * (th - th0) ^ 2) -
        Real.sin th * Real.exp (-c2 * (th - th0) ^ 2)) (Set.Icc 0 Real.pi) := by
    fun_prop
  have hnn : ∀ th ∈ Set.Ioc (0 : ℝ) Real.pi,
      0 ≤ Real.sin th * Real.exp (-c1 * (th - th0) ^ 2) -
        Real.sin th * Real.exp (-c2 * (th - th0) ^ 2) := by
    intro th hth
    have hsin : 0 ≤ Real.sin th := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hth.1) hth.2
    have hexp : Real.exp (-c2 * (th - th0) ^ 2) ≤ Real.exp (-c1 * (th - th0) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (th - th0)]
    nlinarith
  refine intervalIntegral.integral_pos Real.pi_pos hcont hnn ?_
  by_cases hth : th0 = Real.pi / 2
  · refine ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hsin_pos : 0 < Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four]
      positivity
    have hsq_pos : 0 < (Real.pi / 4 - th0) ^ 2 := by
      rw [hth]
      have : (Real.pi / 4 - Real.pi / 2) ^ 2 = (Real.pi / 4) ^ 2 := by ring
      rw [this]
      positivity
    have hexp_lt : Real.exp (-c2 * (Real.pi / 4 - th0) ^ 2) <
        Real.exp (-c1 * (Real.pi / 4 - th0) ^ 2) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    nlinarith
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hsin_pos : 0 < Real.sin (Real.pi / 2) := by
      rw [Real.sin_pi_div_two]
      norm_num
    have hsq_pos : 0 < (Real.pi / 2 - th0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hth))
    have hexp_lt : Real.exp (-c2 * (Real.pi / 2 - th0) ^ 2) <
        Real.exp (-c1 * (Real.pi / 2 - th0) ^ 2) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    nlinarith

private lemma azimGaussInt_strictAnti {c1 c2 : ℝ} (hc : c1 < c2) (ph0 : ℝ) :
    azimGaussInt c2 ph0 < azimGaussInt c1 ph0 := by
  unfold azimGaussInt
  have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.pi_pos]
  have h1 : IntervalIntegrable (fun ph => Real.exp (-c1 * (ph - ph0) ^ 2))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have h2 : IntervalIntegrable (fun ph => Real.exp (-c2 * (ph - ph0) ^ 2))
      volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hsub :
      (∫ ph in (0 : ℝ)..(2 * Real.pi), Real.exp (-c1 * (ph - ph0) ^ 2)) -
        (∫ ph in (0 : ℝ)..(2 * Real.pi), Real.exp (-c2 * (ph - ph0) ^ 2)) =
      ∫ ph in (0 : ℝ)..(2 * Real.pi),
        (Real.exp (-c1 * (ph - ph0) ^ 2) - Real.exp (-c2 * (ph - ph0) ^ 2)) :=
    (intervalIntegral.integral_sub h1 h2).symm
  suffices hpos :
      0 < ∫ ph in (0 : ℝ)..(2 * Real.pi),
        (Real.exp (-c1 * (ph - ph0) ^ 2) - Real.exp (-c2 * (ph - ph0) ^ 2)) by
    linarith
  have hcont : ContinuousOn (fun ph =>
      Real.exp (-c1 * (ph - ph0) ^ 2) - Real.exp (-c2 * (ph - ph0) ^ 2))
      (Set.Icc 0 (2 * Real.pi)) := by
    fun_prop
  have hnn : ∀ ph ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
      0 ≤ Real.exp (-c1 * (ph - ph0) ^ 2) - Real.exp (-c2 * (ph - ph0) ^ 2) := by
    intro ph _
    have hexp : Real.exp (-c2 * (ph - ph0) ^ 2) ≤ Real.exp (-c1 * (ph - ph0) ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (ph - ph0)]
    linarith
  refine intervalIntegral.integral_pos h2pi hcont hnn ?_
  by_cases hph : ph0 = Real.pi
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hsq_pos : 0 < (Real.pi / 2 - ph0) ^ 2 := by
      rw [hph]
      have : (Real.pi / 2 - Real.pi) ^ 2 = (Real.pi / 2) ^ 2 := by ring
      rw [this]
      positivity
    have hexp_lt : Real.exp (-c2 * (Real.pi / 2 - ph0) ^ 2) <
        Real.exp (-c1 * (Real.pi / 2 - ph0) ^ 2) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    linarith
  · refine ⟨Real.pi, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    have hsq_pos : 0 < (Real.pi - ph0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hph))
    have hexp_lt : Real.exp (-c2 * (Real.pi - ph0) ^ 2) <
        Real.exp (-c1 * (Real.pi - ph0) ^ 2) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    linarith

private lemma polarGaussInt_le_two {c : ℝ} (hc : 0 ≤ c) (th0 : ℝ) :
    polarGaussInt c th0 ≤ 2 := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · exact le_of_eq (polarGaussInt_zero th0)
  · exact le_of_lt (by simpa [polarGaussInt_zero] using polarGaussInt_strictAnti hpos th0)

private lemma azimGaussInt_le_two_pi {c : ℝ} (hc : 0 ≤ c) (ph0 : ℝ) :
    azimGaussInt c ph0 ≤ 2 * Real.pi := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · exact le_of_eq (azimGaussInt_zero ph0)
  · exact le_of_lt (by simpa [azimGaussInt_zero] using azimGaussInt_strictAnti hpos ph0)

private lemma interval_gaussian_lt_full {c a b x0 : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    (∫ x in a..b, Real.exp (-c * (x - x0) ^ 2)) < Real.sqrt (Real.pi / c) := by
  let f : ℝ → ℝ := fun x => Real.exp (-c * (x - x0) ^ 2)
  have hint : Integrable f volume := integrable_gaussian_shift hc x0
  have hfull : (∫ x : ℝ, f x) = Real.sqrt (Real.pi / c) := integral_gaussian_shift c x0
  have hsplit : (∫ x in Set.Ioc a b, f x) + (∫ x in (Set.Ioc a b)ᶜ, f x) = ∫ x : ℝ, f x :=
    MeasureTheory.integral_add_compl measurableSet_Ioc hint
  have hsub : Set.Ioc b (b + 1) ⊆ (Set.Ioc a b)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_le]
    right
    exact hx.1
  have htail_ge : (∫ x in Set.Ioc b (b + 1), f x) ≤ ∫ x in (Set.Ioc a b)ᶜ, f x := by
    refine MeasureTheory.setIntegral_mono_set hint.integrableOn ?_ hsub.eventuallyLE
    exact Filter.Eventually.of_forall (fun x => le_of_lt (Real.exp_pos _))
  have htail_pos : 0 < ∫ x in Set.Ioc b (b + 1), f x := by
    rw [← intervalIntegral.integral_of_le (by linarith : b ≤ b + 1)]
    refine intervalIntegral.integral_pos (by linarith : b < b + 1)
      (by fun_prop : ContinuousOn f (Set.Icc b (b + 1)))
      (fun x _ => le_of_lt (Real.exp_pos _))
      ⟨b, ⟨le_refl b, by linarith⟩, Real.exp_pos _⟩
  rw [intervalIntegral.integral_of_le hab]
  linarith

private lemma polarGaussInt_lt_sqrt {c : ℝ} (hc : 0 < c) (th0 : ℝ) :
    polarGaussInt c th0 < Real.sqrt (Real.pi / c) := by
  unfold polarGaussInt
  have hle :
      (∫ th in (0 : ℝ)..Real.pi, Real.sin th * Real.exp (-c * (th - th0) ^ 2)) ≤
        ∫ th in (0 : ℝ)..Real.pi, Real.exp (-c * (th - th0) ^ 2) := by
    refine intervalIntegral.integral_mono_on (le_of_lt Real.pi_pos)
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi) ?_
    intro th _
    have hsin : Real.sin th ≤ 1 := Real.sin_le_one th
    nlinarith [Real.exp_pos (-c * (th - th0) ^ 2)]
  exact lt_of_le_of_lt hle (interval_gaussian_lt_full hc (le_of_lt Real.pi_pos))

private lemma azimGaussInt_lt_sqrt {c : ℝ} (hc : 0 < c) (ph0 : ℝ) :
    azimGaussInt c ph0 < Real.sqrt (Real.pi / c) :=
  interval_gaussian_lt_full hc (by linarith [Real.pi_pos])

/-! ## Theorem 2: Verbatim Audit of Published Errata in Eq. (5) & Eq. (8) -/

theorem solution_published_errata_audit_eq5_and_eq8 :
    StatementPublishedErrataAuditEq5AndEq8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro beta kW kc mu z0 hbeta hkW hkc
    have hprinted := confFreeEnergyPrintedEq5_gaussian hbeta hkW hkc (mu := mu) (z0 := z0)
    have hexact := confFreeEnergyExact_gaussian hbeta hkW hkc (mu := mu) (z0 := z0)
    have hsum_pos : 0 < kW + kc := by linarith
    refine ⟨hprinted, hexact, ?_, ?_, ?_⟩
    · rw [hprinted]
      have hsqrt_pos : 0 < Real.sqrt (kW / (kW + kc)) :=
        Real.sqrt_pos.mpr (div_pos hkW hsum_pos)
      exact mul_pos hsqrt_pos (Real.exp_pos _)
    · rw [hprinted]
      have hrat_le : kW / (kW + kc) ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
      have hsqrt_le : Real.sqrt (kW / (kW + kc)) ≤ 1 := by
        calc Real.sqrt (kW / (kW + kc)) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hrat_le
          _ = 1 := Real.sqrt_one
      have hexp_le : Real.exp (-(beta / 2) * (kW * kc / (kW + kc)) * (mu - z0) ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnn : 0 ≤ (beta / 2) * (kW * kc / (kW + kc)) * (mu - z0) ^ 2 := by positivity
        linarith
      have hsqrt_nn : 0 ≤ Real.sqrt (kW / (kW + kc)) := Real.sqrt_nonneg _
      have hexp_nn : 0 ≤ Real.exp (-(beta / 2) * (kW * kc / (kW + kc)) * (mu - z0) ^ 2) :=
        le_of_lt (Real.exp_pos _)
      nlinarith
    · rw [hexact]
      unfold confFreeEnergyGaussianClosed
      have hlog_nn : 0 ≤ Real.log (1 + kc / kW) := Real.log_nonneg (by
        have : 0 ≤ kc / kW := div_nonneg hkc (le_of_lt hkW)
        linarith)
      have hwork_nn : 0 ≤ (1 / 2 : ℝ) * (kW * kc / (kW + kc)) * (mu - z0) ^ 2 := by positivity
      have h1 : 0 ≤ 1 / (2 * beta) * Real.log (1 + kc / kW) :=
        mul_nonneg (by positivity) hlog_nn
      linarith
  · intro beta kW mu z0 hbeta hkW
    have hprinted := confFreeEnergyPrintedEq5_gaussian hbeta hkW (le_refl 0) (mu := mu) (z0 := z0)
    have hexact := confFreeEnergyExact_gaussian hbeta hkW (le_refl 0) (mu := mu) (z0 := z0)
    constructor
    · rw [hexact]
      unfold confFreeEnergyGaussianClosed
      simp
    · rw [hprinted]
      simp [div_self (ne_of_gt hkW)]
  · intro beta kW kc1 kc2 mu z0 hbeta hkW hkc1 hkc12
    have hkc2 : 0 ≤ kc2 := le_of_lt (lt_of_le_of_lt hkc1 hkc12)
    have he1 := confFreeEnergyExact_gaussian hbeta hkW hkc1 (mu := mu) (z0 := z0)
    have he2 := confFreeEnergyExact_gaussian hbeta hkW hkc2 (mu := mu) (z0 := z0)
    have hp1 := confFreeEnergyPrintedEq5_gaussian hbeta hkW hkc1 (mu := mu) (z0 := z0)
    have hp2 := confFreeEnergyPrintedEq5_gaussian hbeta hkW hkc2 (mu := mu) (z0 := z0)
    have hG_lt :
        confFreeEnergyGaussianClosed beta kW kc1 mu z0 <
          confFreeEnergyGaussianClosed beta kW kc2 mu z0 := by
      unfold confFreeEnergyGaussianClosed
      have h1_pos : 0 < 1 + kc1 / kW := by
        have : 0 ≤ kc1 / kW := div_nonneg hkc1 (le_of_lt hkW)
        linarith
      have harg_lt : 1 + kc1 / kW < 1 + kc2 / kW := by
        have : kc1 / kW < kc2 / kW := div_lt_div_of_pos_right hkc12 hkW
        linarith
      have hlog_lt : Real.log (1 + kc1 / kW) < Real.log (1 + kc2 / kW) :=
        Real.log_lt_log h1_pos harg_lt
      have hterm1 : (1 / (2 * beta)) * Real.log (1 + kc1 / kW) <
          (1 / (2 * beta)) * Real.log (1 + kc2 / kW) :=
        mul_lt_mul_of_pos_left hlog_lt (by positivity)
      have hs1 : 0 < kW + kc1 := by linarith
      have hs2 : 0 < kW + kc2 := by linarith
      have hkeff_le : kW * kc1 / (kW + kc1) ≤ kW * kc2 / (kW + kc2) := by
        rw [div_le_div_iff₀ hs1 hs2]
        have hdiff : kW * kc2 * (kW + kc1) - kW * kc1 * (kW + kc2) = kW ^ 2 * (kc2 - kc1) := by ring
        have hnn : 0 ≤ kW ^ 2 * (kc2 - kc1) := mul_nonneg (sq_nonneg kW) (by linarith)
        linarith
      have hterm2 : (1 / 2 : ℝ) * (kW * kc1 / (kW + kc1)) * (mu - z0) ^ 2 ≤
          (1 / 2 : ℝ) * (kW * kc2 / (kW + kc2)) * (mu - z0) ^ 2 := by
        have hsq : 0 ≤ (mu - z0) ^ 2 := sq_nonneg _
        nlinarith
      linarith
    refine ⟨by rw [he1, he2]; exact hG_lt, ?_⟩
    have hR1_pos : 0 < confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu)
        (confRestraintPot kc1 z0) := by
      rw [hp1]
      exact mul_pos (Real.sqrt_pos.mpr (div_pos hkW (by linarith))) (Real.exp_pos _)
    have hR2_pos : 0 < confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu)
        (confRestraintPot kc2 z0) := by
      rw [hp2]
      exact mul_pos (Real.sqrt_pos.mpr (div_pos hkW (by linarith))) (Real.exp_pos _)
    have hlog_lt :
        Real.log (confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu)
          (confRestraintPot kc2 z0)) <
        Real.log (confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu)
          (confRestraintPot kc1 z0)) := by
      have hlt_e :
          confFreeEnergyExact beta (harmonicConfPMF kW mu) (confRestraintPot kc1 z0) <
            confFreeEnergyExact beta (harmonicConfPMF kW mu) (confRestraintPot kc2 z0) := by
        rw [he1, he2]; exact hG_lt
      unfold confFreeEnergyExact at hlt_e
      have hinv : 0 < 1 / beta := by positivity
      nlinarith
    exact (Real.log_lt_log_iff hR2_pos hR1_pos).mp hlog_lt
  · intro beta kW kc mu z0 delta hbeta hkW hkc
    have hshift_eq :
        confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu)
            (fun z => confRestraintPot kc z0 z + delta) =
          Real.exp (-beta * delta) *
            confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu) (confRestraintPot kc z0) := by
      unfold confFreeEnergyPrintedEq5
      have hf :
          (fun z : ℝ =>
            Real.exp (-beta * (harmonicConfPMF kW mu z + (confRestraintPot kc z0 z + delta)))) =
          fun z : ℝ =>
            Real.exp (-beta * delta) *
              Real.exp (-beta * (harmonicConfPMF kW mu z + confRestraintPot kc z0 z)) := by
        ext z
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hf, MeasureTheory.integral_const_mul, mul_div_assoc]
    refine ⟨hshift_eq, ?_⟩
    unfold confFreeEnergyExact
    rw [hshift_eq]
    have hR_pos : 0 < confFreeEnergyPrintedEq5 beta (harmonicConfPMF kW mu)
        (confRestraintPot kc z0) := by
      rw [confFreeEnergyPrintedEq5_gaussian hbeta hkW hkc]
      exact mul_pos (Real.sqrt_pos.mpr (div_pos hkW (by linarith))) (Real.exp_pos _)
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hR_pos), Real.log_exp]
    have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
    field_simp [hbeta_ne]
    ring
  · intro beta th0 ph0 ps0 _
    have hprinted : orientBulkPrintedEq8 beta 0 0 th0 ph0 ps0 = 1 := by
      rw [orientBulkPrintedEq8_factor]
      simp only [mul_zero, zero_div, polarGaussInt_zero, azimGaussInt_zero]
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi_ne]
      norm_num
    refine ⟨hprinted, ?_⟩
    unfold orientBulkExact
    rw [hprinted, Real.log_one, mul_zero]
  · intro beta ko1 ko2 th0 ph0 ps0 hbeta hko1 hko2
    have hfac := orientBulkPrintedEq8_factor beta ko1 ko2 th0 ph0 ps0
    have hc1 : 0 ≤ beta * ko1 / 2 := by positivity
    have hc2 : 0 ≤ beta * ko2 / 2 := by positivity
    have hp_pos : 0 < polarGaussInt (beta * ko1 / 2) th0 := polarGaussInt_pos _ _
    have ha1_pos : 0 < azimGaussInt (beta * ko1 / 2) ph0 := azimGaussInt_pos _ _
    have ha2_pos : 0 < azimGaussInt (beta * ko2 / 2) ps0 := azimGaussInt_pos _ _
    have hp_le : polarGaussInt (beta * ko1 / 2) th0 ≤ 2 := polarGaussInt_le_two hc1 th0
    have ha1_le : azimGaussInt (beta * ko1 / 2) ph0 ≤ 2 * Real.pi := azimGaussInt_le_two_pi hc1 ph0
    have ha2_le : azimGaussInt (beta * ko2 / 2) ps0 ≤ 2 * Real.pi := azimGaussInt_le_two_pi hc2 ps0
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hZ_pos : 0 < orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 := by
      rw [hfac]
      positivity
    have hZ_le : orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 ≤ 1 := by
      rw [hfac]
      have hprod1 : polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 ≤
          2 * (2 * Real.pi) :=
        mul_le_mul hp_le ha1_le (le_of_lt ha1_pos) (by norm_num)
      have hprod2 :
          polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 *
            azimGaussInt (beta * ko2 / 2) ps0 ≤ 2 * (2 * Real.pi) * (2 * Real.pi) :=
        mul_le_mul hprod1 ha2_le (le_of_lt ha2_pos) (by positivity)
      have h8pi : (1 / (8 * Real.pi ^ 2)) * (2 * (2 * Real.pi) * (2 * Real.pi)) = 1 := by
        field_simp [ne_of_gt hpi_pos]
        norm_num
      have hpref_nn : 0 ≤ 1 / (8 * Real.pi ^ 2) := by positivity
      calc (1 / (8 * Real.pi ^ 2)) * polarGaussInt (beta * ko1 / 2) th0 *
              azimGaussInt (beta * ko1 / 2) ph0 * azimGaussInt (beta * ko2 / 2) ps0
          = (1 / (8 * Real.pi ^ 2)) *
              (polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 *
                azimGaussInt (beta * ko2 / 2) ps0) := by ring
        _ ≤ (1 / (8 * Real.pi ^ 2)) * (2 * (2 * Real.pi) * (2 * Real.pi)) :=
              mul_le_mul_of_nonneg_left hprod2 hpref_nn
        _ = 1 := h8pi
    refine ⟨hZ_pos, hZ_le, ?_⟩
    intro hpos
    have hZ_lt : orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 < 1 := by
      rw [hfac]
      have h8pi : (1 / (8 * Real.pi ^ 2)) * (2 * (2 * Real.pi) * (2 * Real.pi)) = 1 := by
        field_simp [ne_of_gt hpi_pos]
        norm_num
      have hprod_lt :
          polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 *
            azimGaussInt (beta * ko2 / 2) ps0 < 2 * (2 * Real.pi) * (2 * Real.pi) := by
        rcases hpos with h1 | h2
        · have hc1_pos : 0 < beta * ko1 / 2 := by positivity
          have hp_lt : polarGaussInt (beta * ko1 / 2) th0 < 2 := by
            simpa [polarGaussInt_zero] using polarGaussInt_strictAnti hc1_pos th0
          have hstep1 : polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 <
              2 * (2 * Real.pi) := by
            calc polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0
                < 2 * azimGaussInt (beta * ko1 / 2) ph0 :=
                  mul_lt_mul_of_pos_right hp_lt ha1_pos
              _ ≤ 2 * (2 * Real.pi) := mul_le_mul_of_nonneg_left ha1_le (by norm_num)
          calc polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 *
                  azimGaussInt (beta * ko2 / 2) ps0
              < 2 * (2 * Real.pi) * azimGaussInt (beta * ko2 / 2) ps0 :=
                mul_lt_mul_of_pos_right hstep1 ha2_pos
            _ ≤ 2 * (2 * Real.pi) * (2 * Real.pi) :=
                mul_le_mul_of_nonneg_left ha2_le (by positivity)
        · have hc2_pos : 0 < beta * ko2 / 2 := by positivity
          have ha2_lt : azimGaussInt (beta * ko2 / 2) ps0 < 2 * Real.pi := by
            simpa [azimGaussInt_zero] using azimGaussInt_strictAnti hc2_pos ps0
          have hstep1 : polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 ≤
              2 * (2 * Real.pi) :=
            mul_le_mul hp_le ha1_le (le_of_lt ha1_pos) (by norm_num)
          calc polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 *
                  azimGaussInt (beta * ko2 / 2) ps0
              < polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 *
                  (2 * Real.pi) :=
                mul_lt_mul_of_pos_left ha2_lt (mul_pos hp_pos ha1_pos)
            _ ≤ 2 * (2 * Real.pi) * (2 * Real.pi) :=
                mul_le_mul_of_nonneg_right hstep1 (by positivity)
      calc (1 / (8 * Real.pi ^ 2)) * polarGaussInt (beta * ko1 / 2) th0 *
              azimGaussInt (beta * ko1 / 2) ph0 * azimGaussInt (beta * ko2 / 2) ps0
          = (1 / (8 * Real.pi ^ 2)) *
              (polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 *
                azimGaussInt (beta * ko2 / 2) ps0) := by ring
        _ < (1 / (8 * Real.pi ^ 2)) * (2 * (2 * Real.pi) * (2 * Real.pi)) :=
              mul_lt_mul_of_pos_left hprod_lt (by positivity)
        _ = 1 := h8pi
    refine ⟨hZ_lt, ?_⟩
    unfold orientBulkExact
    have hlog_neg : Real.log (orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0) < 0 :=
      Real.log_neg hZ_pos hZ_lt
    have hinv_pos : 0 < 1 / beta := by positivity
    nlinarith

/-! ## Theorem 3: Bulk Angular Integrals & Sharp Gaussian Bounds -/

theorem solution_bulk_angular_integrals_and_gaussian_bounds :
    StatementBulkAngularIntegralsAndGaussianBounds := by
  refine ⟨axialSurfaceArea_factor, orientBulkPrintedEq8_factor, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro rStar lam beta ka th0 ph0
    constructor
    · rw [axialSurfaceArea_factor]
      simp only [mul_zero, zero_div, polarGaussInt_zero, azimGaussInt_zero]
      ring
    · rw [axialSurfaceArea_factor, axialSurfaceArea_factor]
      ring
  · intro rStar beta ka th0 ph0 hr hbeta hka
    rw [axialSurfaceArea_factor]
    have hc : 0 < beta * ka / 2 := by positivity
    have hp_pos : 0 < polarGaussInt (beta * ka / 2) th0 := polarGaussInt_pos _ _
    have ha_pos : 0 < azimGaussInt (beta * ka / 2) ph0 := azimGaussInt_pos _ _
    have hp_lt2 : polarGaussInt (beta * ka / 2) th0 < 2 := by
      simpa [polarGaussInt_zero] using polarGaussInt_strictAnti hc th0
    have ha_lt2pi : azimGaussInt (beta * ka / 2) ph0 < 2 * Real.pi := by
      simpa [azimGaussInt_zero] using azimGaussInt_strictAnti hc ph0
    have hp_gauss : polarGaussInt (beta * ka / 2) th0 < Real.sqrt (Real.pi / (beta * ka / 2)) :=
      polarGaussInt_lt_sqrt hc th0
    have ha_gauss : azimGaussInt (beta * ka / 2) ph0 < Real.sqrt (Real.pi / (beta * ka / 2)) :=
      azimGaussInt_lt_sqrt hc ph0
    have hS_pos : 0 < rStar ^ 2 * polarGaussInt (beta * ka / 2) th0 *
        azimGaussInt (beta * ka / 2) ph0 := by positivity
    have hS_lt_sphere :
        rStar ^ 2 * polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0 <
          4 * Real.pi * rStar ^ 2 := by
      have hprod : polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0 <
          4 * Real.pi := by
        calc polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0
            < 2 * azimGaussInt (beta * ka / 2) ph0 := mul_lt_mul_of_pos_right hp_lt2 ha_pos
          _ < 2 * (2 * Real.pi) := mul_lt_mul_of_pos_left ha_lt2pi (by norm_num)
          _ = 4 * Real.pi := by ring
      have hr2 : 0 < rStar ^ 2 := by positivity
      calc rStar ^ 2 * polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0
          = rStar ^ 2 * (polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0) := by
            ring
        _ < rStar ^ 2 * (4 * Real.pi) := mul_lt_mul_of_pos_left hprod hr2
        _ = 4 * Real.pi * rStar ^ 2 := by ring
    have hS_lt_gauss :
        rStar ^ 2 * polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0 <
          2 * Real.pi * rStar ^ 2 / (beta * ka) := by
      have hprod : polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0 <
          2 * Real.pi / (beta * ka) := by
        have hsq_eq : Real.sqrt (Real.pi / (beta * ka / 2)) *
            Real.sqrt (Real.pi / (beta * ka / 2)) = 2 * Real.pi / (beta * ka) := by
          rw [Real.mul_self_sqrt (by positivity)]
          field_simp [ne_of_gt hbeta, ne_of_gt hka]
        calc polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0
            < Real.sqrt (Real.pi / (beta * ka / 2)) * azimGaussInt (beta * ka / 2) ph0 :=
              mul_lt_mul_of_pos_right hp_gauss ha_pos
          _ < Real.sqrt (Real.pi / (beta * ka / 2)) * Real.sqrt (Real.pi / (beta * ka / 2)) :=
              mul_lt_mul_of_pos_left ha_gauss (Real.sqrt_pos.mpr (by positivity))
          _ = 2 * Real.pi / (beta * ka) := hsq_eq
      have hr2 : 0 < rStar ^ 2 := by positivity
      calc rStar ^ 2 * polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0
          = rStar ^ 2 * (polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0) := by
            ring
        _ < rStar ^ 2 * (2 * Real.pi / (beta * ka)) := mul_lt_mul_of_pos_left hprod hr2
        _ = 2 * Real.pi * rStar ^ 2 / (beta * ka) := by ring
    refine ⟨hS_pos, hS_lt_sphere, hS_lt_gauss, ?_⟩
    have h4pi_pos : 0 < 4 * Real.pi * rStar ^ 2 := by positivity
    have hratio_lt :
        (rStar ^ 2 * polarGaussInt (beta * ka / 2) th0 * azimGaussInt (beta * ka / 2) ph0) /
            (4 * Real.pi * rStar ^ 2) <
          (2 * beta * ka)⁻¹ := by
      have hrhs : (2 * Real.pi * rStar ^ 2 / (beta * ka)) / (4 * Real.pi * rStar ^ 2) =
          (2 * beta * ka)⁻¹ := by
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt hr, ne_of_gt hbeta, ne_of_gt hka]
        ring
      rw [← hrhs]
      exact div_lt_div_of_pos_right hS_lt_gauss h4pi_pos
    have hlog_lt :
        Real.log ((rStar ^ 2 * polarGaussInt (beta * ka / 2) th0 *
            azimGaussInt (beta * ka / 2) ph0) / (4 * Real.pi * rStar ^ 2)) <
          -Real.log (2 * beta * ka) := by
      rw [← Real.log_inv]
      exact Real.log_lt_log (div_pos hS_pos h4pi_pos) hratio_lt
    have hinv_pos : 0 < 1 / beta := by positivity
    nlinarith
  · intro beta ko1 ko2 th0 ph0 ps0 hbeta hko1 hko2
    have hfac := orientBulkPrintedEq8_factor beta ko1 ko2 th0 ph0 ps0
    have hc1 : 0 < beta * ko1 / 2 := by positivity
    have hc2 : 0 < beta * ko2 / 2 := by positivity
    have hp_pos : 0 < polarGaussInt (beta * ko1 / 2) th0 := polarGaussInt_pos _ _
    have ha1_pos : 0 < azimGaussInt (beta * ko1 / 2) ph0 := azimGaussInt_pos _ _
    have ha2_pos : 0 < azimGaussInt (beta * ko2 / 2) ps0 := azimGaussInt_pos _ _
    have hZ_pos : 0 < orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 := by
      rw [hfac]
      positivity
    have hp_g : polarGaussInt (beta * ko1 / 2) th0 < Real.sqrt (Real.pi / (beta * ko1 / 2)) :=
      polarGaussInt_lt_sqrt hc1 th0
    have ha1_g : azimGaussInt (beta * ko1 / 2) ph0 < Real.sqrt (Real.pi / (beta * ko1 / 2)) :=
      azimGaussInt_lt_sqrt hc1 ph0
    have ha2_g : azimGaussInt (beta * ko2 / 2) ps0 < Real.sqrt (Real.pi / (beta * ko2 / 2)) :=
      azimGaussInt_lt_sqrt hc2 ps0
    have hbound_eq :
        (1 / (8 * Real.pi ^ 2)) *
          (Real.sqrt (Real.pi / (beta * ko1 / 2)) * Real.sqrt (Real.pi / (beta * ko1 / 2)) *
            Real.sqrt (Real.pi / (beta * ko2 / 2))) =
        1 / (2 * Real.sqrt (2 * Real.pi) * beta * Real.sqrt beta * ko1 * Real.sqrt ko2) := by
      have hsq1 : Real.sqrt (Real.pi / (beta * ko1 / 2)) *
          Real.sqrt (Real.pi / (beta * ko1 / 2)) = 2 * Real.pi / (beta * ko1) := by
        rw [Real.mul_self_sqrt (by positivity)]
        field_simp [ne_of_gt hbeta, ne_of_gt hko1]
      have hsq2 : Real.sqrt (Real.pi / (beta * ko2 / 2)) =
          Real.sqrt (2 * Real.pi) / (Real.sqrt beta * Real.sqrt ko2) := by
        have harg : Real.pi / (beta * ko2 / 2) = (2 * Real.pi) / (beta * ko2) := by
          field_simp [ne_of_gt hbeta, ne_of_gt hko2]
        rw [harg, Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hbeta)]
      rw [hsq1, hsq2]
      have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      have hs2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hsb_ne : Real.sqrt beta ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hbeta)
      have hsk2_ne : Real.sqrt ko2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hko2)
      field_simp [hpi_ne, hs2pi_ne, hsb_ne, hsk2_ne, ne_of_gt hbeta, ne_of_gt hko1]
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hZ_lt :
        orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0 <
          1 / (2 * Real.sqrt (2 * Real.pi) * beta * Real.sqrt beta * ko1 * Real.sqrt ko2) := by
      rw [hfac, ← hbound_eq]
      have h12 :
          polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 <
            Real.sqrt (Real.pi / (beta * ko1 / 2)) * Real.sqrt (Real.pi / (beta * ko1 / 2)) := by
        calc polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0
            < Real.sqrt (Real.pi / (beta * ko1 / 2)) * azimGaussInt (beta * ko1 / 2) ph0 :=
              mul_lt_mul_of_pos_right hp_g ha1_pos
          _ < Real.sqrt (Real.pi / (beta * ko1 / 2)) * Real.sqrt (Real.pi / (beta * ko1 / 2)) :=
              mul_lt_mul_of_pos_left ha1_g (Real.sqrt_pos.mpr (by positivity))
      have h123 :
          polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 *
            azimGaussInt (beta * ko2 / 2) ps0 <
          Real.sqrt (Real.pi / (beta * ko1 / 2)) * Real.sqrt (Real.pi / (beta * ko1 / 2)) *
            Real.sqrt (Real.pi / (beta * ko2 / 2)) := by
        calc polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 *
                azimGaussInt (beta * ko2 / 2) ps0
            < Real.sqrt (Real.pi / (beta * ko1 / 2)) * Real.sqrt (Real.pi / (beta * ko1 / 2)) *
                azimGaussInt (beta * ko2 / 2) ps0 :=
              mul_lt_mul_of_pos_right h12 ha2_pos
          _ < Real.sqrt (Real.pi / (beta * ko1 / 2)) * Real.sqrt (Real.pi / (beta * ko1 / 2)) *
                Real.sqrt (Real.pi / (beta * ko2 / 2)) :=
              mul_lt_mul_of_pos_left ha2_g (by positivity)
      calc (1 / (8 * Real.pi ^ 2)) * polarGaussInt (beta * ko1 / 2) th0 *
              azimGaussInt (beta * ko1 / 2) ph0 * azimGaussInt (beta * ko2 / 2) ps0
          = (1 / (8 * Real.pi ^ 2)) *
              (polarGaussInt (beta * ko1 / 2) th0 * azimGaussInt (beta * ko1 / 2) ph0 *
                azimGaussInt (beta * ko2 / 2) ps0) := by ring
        _ < (1 / (8 * Real.pi ^ 2)) *
              (Real.sqrt (Real.pi / (beta * ko1 / 2)) * Real.sqrt (Real.pi / (beta * ko1 / 2)) *
                Real.sqrt (Real.pi / (beta * ko2 / 2))) :=
              mul_lt_mul_of_pos_left h123 (by positivity)
    refine ⟨hZ_pos, hZ_lt, ?_⟩
    unfold orientBulkExact
    set D := 2 * Real.sqrt (2 * Real.pi) * beta * Real.sqrt beta * ko1 * Real.sqrt ko2
    have hD_pos : 0 < D := by positivity
    have hlog_lt : Real.log (orientBulkPrintedEq8 beta ko1 ko2 th0 ph0 ps0) < -Real.log D := by
      rw [← Real.log_inv, ← one_div]
      exact Real.log_lt_log hZ_pos hZ_lt
    have hinv_pos : 0 < 1 / beta := by positivity
    nlinarith
  · intro rStar beta ka1 ka2 th0 ph0 hr hbeta _ hka12
    rw [axialSurfaceArea_factor, axialSurfaceArea_factor]
    have hc_lt : beta * ka1 / 2 < beta * ka2 / 2 := by nlinarith
    have hp_lt := polarGaussInt_strictAnti hc_lt th0
    have ha_lt := azimGaussInt_strictAnti hc_lt ph0
    have hp2_pos := polarGaussInt_pos (beta * ka2 / 2) th0
    have ha2_pos := azimGaussInt_pos (beta * ka2 / 2) ph0
    have ha1_pos := azimGaussInt_pos (beta * ka1 / 2) ph0
    have hprod :
        polarGaussInt (beta * ka2 / 2) th0 * azimGaussInt (beta * ka2 / 2) ph0 <
          polarGaussInt (beta * ka1 / 2) th0 * azimGaussInt (beta * ka1 / 2) ph0 := by
      calc polarGaussInt (beta * ka2 / 2) th0 * azimGaussInt (beta * ka2 / 2) ph0
          < polarGaussInt (beta * ka1 / 2) th0 * azimGaussInt (beta * ka2 / 2) ph0 :=
            mul_lt_mul_of_pos_right hp_lt ha2_pos
        _ < polarGaussInt (beta * ka1 / 2) th0 * azimGaussInt (beta * ka1 / 2) ph0 :=
            mul_lt_mul_of_pos_left ha_lt (lt_trans hp2_pos hp_lt)
    have hr2 : 0 < rStar ^ 2 := by positivity
    calc rStar ^ 2 * polarGaussInt (beta * ka2 / 2) th0 * azimGaussInt (beta * ka2 / 2) ph0
        = rStar ^ 2 * (polarGaussInt (beta * ka2 / 2) th0 * azimGaussInt (beta * ka2 / 2) ph0) := by
          ring
      _ < rStar ^ 2 * (polarGaussInt (beta * ka1 / 2) th0 * azimGaussInt (beta * ka1 / 2) ph0) :=
          mul_lt_mul_of_pos_left hprod hr2
      _ = rStar ^ 2 * polarGaussInt (beta * ka1 / 2) th0 * azimGaussInt (beta * ka1 / 2) ph0 := by
          ring
  · intro beta ko1a ko1b ko2 th0 ph0 ps0 hbeta _ h12 _
    unfold orientBulkExact
    have hc_lt : beta * ko1a / 2 < beta * ko1b / 2 := by nlinarith
    have hp_lt := polarGaussInt_strictAnti hc_lt th0
    have ha_lt := azimGaussInt_strictAnti hc_lt ph0
    have hp_b_pos := polarGaussInt_pos (beta * ko1b / 2) th0
    have ha_b_pos := azimGaussInt_pos (beta * ko1b / 2) ph0
    have ha2_pos := azimGaussInt_pos (beta * ko2 / 2) ps0
    have hZb_pos : 0 < orientBulkPrintedEq8 beta ko1b ko2 th0 ph0 ps0 := by
      rw [orientBulkPrintedEq8_factor]
      positivity
    have hZ_lt :
        orientBulkPrintedEq8 beta ko1b ko2 th0 ph0 ps0 <
          orientBulkPrintedEq8 beta ko1a ko2 th0 ph0 ps0 := by
      rw [orientBulkPrintedEq8_factor, orientBulkPrintedEq8_factor]
      have hprod :
          polarGaussInt (beta * ko1b / 2) th0 * azimGaussInt (beta * ko1b / 2) ph0 <
            polarGaussInt (beta * ko1a / 2) th0 * azimGaussInt (beta * ko1a / 2) ph0 := by
        calc polarGaussInt (beta * ko1b / 2) th0 * azimGaussInt (beta * ko1b / 2) ph0
            < polarGaussInt (beta * ko1a / 2) th0 * azimGaussInt (beta * ko1b / 2) ph0 :=
              mul_lt_mul_of_pos_right hp_lt ha_b_pos
          _ < polarGaussInt (beta * ko1a / 2) th0 * azimGaussInt (beta * ko1a / 2) ph0 :=
              mul_lt_mul_of_pos_left ha_lt (lt_trans hp_b_pos hp_lt)
      have hpref : 0 < (1 / (8 * Real.pi ^ 2)) * azimGaussInt (beta * ko2 / 2) ps0 := by positivity
      calc (1 / (8 * Real.pi ^ 2)) * polarGaussInt (beta * ko1b / 2) th0 *
              azimGaussInt (beta * ko1b / 2) ph0 * azimGaussInt (beta * ko2 / 2) ps0
          = ((1 / (8 * Real.pi ^ 2)) * azimGaussInt (beta * ko2 / 2) ps0) *
              (polarGaussInt (beta * ko1b / 2) th0 * azimGaussInt (beta * ko1b / 2) ph0) := by ring
        _ < ((1 / (8 * Real.pi ^ 2)) * azimGaussInt (beta * ko2 / 2) ps0) *
              (polarGaussInt (beta * ko1a / 2) th0 * azimGaussInt (beta * ko1a / 2) ph0) :=
              mul_lt_mul_of_pos_left hprod hpref
        _ = (1 / (8 * Real.pi ^ 2)) * polarGaussInt (beta * ko1a / 2) th0 *
              azimGaussInt (beta * ko1a / 2) ph0 * azimGaussInt (beta * ko2 / 2) ps0 := by ring
    have hlog_lt := Real.log_lt_log hZb_pos hZ_lt
    have hinv_pos : 0 < 1 / beta := by positivity
    nlinarith
  · intro beta ko1 ko2a ko2b th0 ph0 ps0 hbeta _ _ h2ab
    unfold orientBulkExact
    have hc_lt : beta * ko2a / 2 < beta * ko2b / 2 := by nlinarith
    have ha2_lt := azimGaussInt_strictAnti hc_lt ps0
    have hp_pos := polarGaussInt_pos (beta * ko1 / 2) th0
    have ha1_pos := azimGaussInt_pos (beta * ko1 / 2) ph0
    have ha2_b_pos := azimGaussInt_pos (beta * ko2b / 2) ps0
    have hZb_pos : 0 < orientBulkPrintedEq8 beta ko1 ko2b th0 ph0 ps0 := by
      rw [orientBulkPrintedEq8_factor]
      positivity
    have hZ_lt :
        orientBulkPrintedEq8 beta ko1 ko2b th0 ph0 ps0 <
          orientBulkPrintedEq8 beta ko1 ko2a th0 ph0 ps0 := by
      rw [orientBulkPrintedEq8_factor, orientBulkPrintedEq8_factor]
      have hpref : 0 < (1 / (8 * Real.pi ^ 2)) * polarGaussInt (beta * ko1 / 2) th0 *
          azimGaussInt (beta * ko1 / 2) ph0 := by positivity
      exact mul_lt_mul_of_pos_left ha2_lt hpref
    have hlog_lt := Real.log_lt_log hZb_pos hZ_lt
    have hinv_pos : 0 < 1 / beta := by positivity
    nlinarith

/-! ## Theorem 4: Bidirectional FEP, Multi-Step Telescoping, Gibbs–Bogoliubov & TI Concavity -/

private lemma fin_sum_pos {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} (hf : ∀ i, 0 < f i) :
    0 < ∑ i : Fin n, f i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ => hf i) hne

private lemma reweightedWeights_pos {n : ℕ} (beta : ℝ) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (u : Fin n → ℝ) (i : Fin n) :
    0 < reweightedWeights beta w u i :=
  mul_pos (hw i) (Real.exp_pos _)

private lemma fep_antisymm {n : ℕ} (hn : 0 < n) {beta : ℝ} {w u : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) :
    fepFreeEnergy beta (reweightedWeights beta w u) (fun i => -u i) =
      -fepFreeEnergy beta w u := by
  unfold fepFreeEnergy reweightedWeights
  have hcancel :
      (∑ i : Fin n, w i * Real.exp (-beta * u i) * Real.exp (-beta * -u i)) =
        ∑ i : Fin n, w i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [mul_assoc, ← Real.exp_add]
    have h0 : -beta * u i + -beta * -u i = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  rw [hcancel]
  have hZ0 : 0 < ∑ i : Fin n, w i := fin_sum_pos hn hw
  have hZ1 : 0 < ∑ i : Fin n, w i * Real.exp (-beta * u i) :=
    fin_sum_pos hn (fun i => mul_pos (hw i) (Real.exp_pos _))
  rw [Real.log_div (ne_of_gt hZ0) (ne_of_gt hZ1), Real.log_div (ne_of_gt hZ1) (ne_of_gt hZ0)]
  ring

private lemma fep_upper_gibbs_bogoliubov {n : ℕ} (hn : 0 < n) {beta : ℝ} (hbeta : 0 < beta)
    {w u : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    fepFreeEnergy beta w u ≤ boltzmannMean w u := by
  unfold fepFreeEnergy boltzmannMean
  set Z0 := ∑ i : Fin n, w i
  set Z1 := ∑ i : Fin n, w i * Real.exp (-beta * u i)
  set mu := (∑ i : Fin n, w i * u i) / Z0
  have hZ0 : 0 < Z0 := fin_sum_pos hn hw
  have hZ1 : 0 < Z1 := fin_sum_pos hn (fun i => mul_pos (hw i) (Real.exp_pos _))
  have hcenter : ∑ i : Fin n, w i * (u i - mu) = 0 := by
    have h1 : (∑ i : Fin n, w i * (u i - mu)) =
        (∑ i : Fin n, w i * u i) - mu * Z0 := by
      calc ∑ i : Fin n, w i * (u i - mu)
          = ∑ i : Fin n, (w i * u i - w i * mu) := Finset.sum_congr rfl (fun i _ => by ring)
        _ = (∑ i : Fin n, w i * u i) - ∑ i : Fin n, w i * mu := Finset.sum_sub_distrib _ _
        _ = (∑ i : Fin n, w i * u i) - (∑ i : Fin n, w i) * mu := by rw [← Finset.sum_mul]
        _ = (∑ i : Fin n, w i * u i) - mu * Z0 := by ring
    rw [h1]
    simp only [mu]
    field_simp [ne_of_gt hZ0]
    ring
  have hsum_le : Z0 ≤ Real.exp (beta * mu) * Z1 := by
    have hterm : ∀ i : Fin n,
        w i * (1 + -beta * (u i - mu)) ≤ w i * Real.exp (-beta * (u i - mu)) := by
      intro i
      have hexp := Real.add_one_le_exp (-beta * (u i - mu))
      exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (hw i))
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    have hlhs : (∑ i : Fin n, w i * (1 + -beta * (u i - mu))) = Z0 := by
      calc ∑ i : Fin n, w i * (1 + -beta * (u i - mu))
          = ∑ i : Fin n, (w i + (-beta) * (w i * (u i - mu))) :=
            Finset.sum_congr rfl (fun i _ => by ring)
        _ = (∑ i : Fin n, w i) + (-beta) * ∑ i : Fin n, w i * (u i - mu) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = Z0 := by rw [hcenter]; ring
    have hrhs : (∑ i : Fin n, w i * Real.exp (-beta * (u i - mu))) =
        Real.exp (beta * mu) * Z1 := by
      calc ∑ i : Fin n, w i * Real.exp (-beta * (u i - mu))
          = ∑ i : Fin n, Real.exp (beta * mu) * (w i * Real.exp (-beta * u i)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            have harg : -beta * (u i - mu) = beta * mu + -beta * u i := by ring
            rw [harg, Real.exp_add]
            ring
        _ = Real.exp (beta * mu) * Z1 := by rw [← Finset.mul_sum]
    linarith
  have hratio : Real.exp (-beta * mu) ≤ Z1 / Z0 := by
    rw [le_div_iff₀ hZ0]
    have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt (Real.exp_pos (-beta * mu)))
    have hcancel : Real.exp (-beta * mu) * (Real.exp (beta * mu) * Z1) = Z1 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -beta * mu + beta * mu = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hratio
  rw [Real.log_exp] at hlog
  have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
  have h1 : -(1 / beta) * Real.log (Z1 / Z0) ≤ -(1 / beta) * (-beta * mu) := by
    have hinv : 0 < 1 / beta := by positivity
    nlinarith
  have h2 : -(1 / beta) * (-beta * mu) = mu := by field_simp [hbeta_ne]
  linarith

private lemma fep_upper_gibbs_bogoliubov_strict {n : ℕ} (hn : 0 < n) {beta : ℝ} (hbeta : 0 < beta)
    {w u : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hnc : ∃ i j : Fin n, u i ≠ u j) :
    fepFreeEnergy beta w u < boltzmannMean w u := by
  unfold fepFreeEnergy boltzmannMean
  set Z0 := ∑ i : Fin n, w i
  set Z1 := ∑ i : Fin n, w i * Real.exp (-beta * u i)
  set mu := (∑ i : Fin n, w i * u i) / Z0
  have hZ0 : 0 < Z0 := fin_sum_pos hn hw
  have hZ1 : 0 < Z1 := fin_sum_pos hn (fun i => mul_pos (hw i) (Real.exp_pos _))
  have hex_k : ∃ k : Fin n, u k ≠ mu := by
    by_contra hall
    push Not at hall
    rcases hnc with ⟨i, j, hij⟩
    exact hij (by rw [hall i, hall j])
  rcases hex_k with ⟨k, hk⟩
  have hcenter : ∑ i : Fin n, w i * (u i - mu) = 0 := by
    have h1 : (∑ i : Fin n, w i * (u i - mu)) =
        (∑ i : Fin n, w i * u i) - mu * Z0 := by
      calc ∑ i : Fin n, w i * (u i - mu)
          = ∑ i : Fin n, (w i * u i - w i * mu) := Finset.sum_congr rfl (fun i _ => by ring)
        _ = (∑ i : Fin n, w i * u i) - ∑ i : Fin n, w i * mu := Finset.sum_sub_distrib _ _
        _ = (∑ i : Fin n, w i * u i) - (∑ i : Fin n, w i) * mu := by rw [← Finset.sum_mul]
        _ = (∑ i : Fin n, w i * u i) - mu * Z0 := by ring
    rw [h1]
    simp only [mu]
    field_simp [ne_of_gt hZ0]
    ring
  have hsum_lt : Z0 < Real.exp (beta * mu) * Z1 := by
    have hlt := Finset.sum_lt_sum
      (f := fun i : Fin n => w i * (1 + -beta * (u i - mu)))
      (g := fun i : Fin n => w i * Real.exp (-beta * (u i - mu)))
      (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-beta * (u i - mu))])
        (le_of_lt (hw i)))
      ⟨k, Finset.mem_univ k, by
        have harg_ne : -beta * (u k - mu) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hbeta)) (sub_ne_zero.mpr hk)
        exact mul_lt_mul_of_pos_left (by linarith [Real.add_one_lt_exp harg_ne]) (hw k)⟩
    have hlhs : (∑ i : Fin n, w i * (1 + -beta * (u i - mu))) = Z0 := by
      calc ∑ i : Fin n, w i * (1 + -beta * (u i - mu))
          = ∑ i : Fin n, (w i + (-beta) * (w i * (u i - mu))) :=
            Finset.sum_congr rfl (fun i _ => by ring)
        _ = (∑ i : Fin n, w i) + (-beta) * ∑ i : Fin n, w i * (u i - mu) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = Z0 := by rw [hcenter]; ring
    have hrhs : (∑ i : Fin n, w i * Real.exp (-beta * (u i - mu))) =
        Real.exp (beta * mu) * Z1 := by
      calc ∑ i : Fin n, w i * Real.exp (-beta * (u i - mu))
          = ∑ i : Fin n, Real.exp (beta * mu) * (w i * Real.exp (-beta * u i)) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            have harg : -beta * (u i - mu) = beta * mu + -beta * u i := by ring
            rw [harg, Real.exp_add]
            ring
        _ = Real.exp (beta * mu) * Z1 := by rw [← Finset.mul_sum]
    linarith
  have hratio : Real.exp (-beta * mu) < Z1 / Z0 := by
    rw [lt_div_iff₀ hZ0]
    have hmul := mul_lt_mul_of_pos_left hsum_lt (Real.exp_pos (-beta * mu))
    have hcancel : Real.exp (-beta * mu) * (Real.exp (beta * mu) * Z1) = Z1 := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -beta * mu + beta * mu = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos _) hratio
  rw [Real.log_exp] at hlog
  have hbeta_ne : beta ≠ 0 := ne_of_gt hbeta
  have h1 : -(1 / beta) * Real.log (Z1 / Z0) < -(1 / beta) * (-beta * mu) := by
    have hinv : 0 < 1 / beta := by positivity
    nlinarith
  have h2 : -(1 / beta) * (-beta * mu) = mu := by field_simp [hbeta_ne]
  linarith

theorem solution_fep_zwanzig_gibbs_bogoliubov_bounds :
    StatementFEPZwanzigGibbsBogoliubovBounds := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n beta w u hn _ hw
    exact fep_antisymm hn hw
  · intro n M beta w V hn _ hw hV0
    induction M with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      unfold fepFreeEnergy
      have hZ : (∑ i : Fin n, w i * Real.exp (-beta * V (Fin.last 0) i)) = ∑ i : Fin n, w i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have h0 : Fin.last 0 = (0 : Fin 1) := rfl
        rw [h0, hV0 i, mul_zero, Real.exp_zero, mul_one]
      have hZ_pos : 0 < ∑ i : Fin n, w i := fin_sum_pos hn hw
      rw [hZ, div_self (ne_of_gt hZ_pos), Real.log_one, mul_zero]
    | succ M ih =>
      rw [Fin.sum_univ_castSucc]
      have ih' := ih (fun k => V k.castSucc) hV0
      have hcast_eq :
          (∑ i : Fin M,
            fepFreeEnergy beta (reweightedWeights beta w (V i.castSucc.castSucc))
              (fun j => V i.castSucc.succ j - V i.castSucc.castSucc j)) =
          fepFreeEnergy beta w (V (Fin.last M).castSucc) := by
        rw [← ih']
        refine Finset.sum_congr rfl ?_
        intro i _
        have hsc : i.castSucc.succ = i.succ.castSucc := Fin.succ_castSucc i
        rw [hsc]
      rw [hcast_eq]
      unfold fepFreeEnergy reweightedWeights
      have hZ0 : 0 < ∑ i : Fin n, w i := fin_sum_pos hn hw
      have hZM : 0 < ∑ i : Fin n, w i * Real.exp (-beta * V (Fin.last M).castSucc i) :=
        fin_sum_pos hn (fun i => mul_pos (hw i) (Real.exp_pos _))
      have hZlast : 0 < ∑ i : Fin n, w i * Real.exp (-beta * V (Fin.last (M + 1)) i) :=
        fin_sum_pos hn (fun i => mul_pos (hw i) (Real.exp_pos _))
      have hnum_eq :
          (∑ i : Fin n, w i * Real.exp (-beta * V (Fin.last M).castSucc i) *
            Real.exp (-beta * (V (Fin.last M).succ i - V (Fin.last M).castSucc i))) =
          ∑ i : Fin n, w i * Real.exp (-beta * V (Fin.last (M + 1)) i) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [mul_assoc, ← Real.exp_add]
        have harg :
            -beta * V (Fin.last M).castSucc i +
              -beta * (V (Fin.last M).succ i - V (Fin.last M).castSucc i) =
            -beta * V (Fin.last (M + 1)) i := by
          have hs : (Fin.last M).succ = Fin.last (M + 1) := by ext; simp
          rw [hs]
          ring
        rw [harg]
      rw [hnum_eq, Real.log_div (ne_of_gt hZM) (ne_of_gt hZ0),
          Real.log_div (ne_of_gt hZlast) (ne_of_gt hZM),
          Real.log_div (ne_of_gt hZlast) (ne_of_gt hZ0)]
      ring
  · intro n beta w u hn hbeta hw
    have hupper := fep_upper_gibbs_bogoliubov hn hbeta hw (u := u)
    have hlower : boltzmannMean (reweightedWeights beta w u) u ≤ fepFreeEnergy beta w u := by
      have hw' : ∀ i, 0 < reweightedWeights beta w u i := reweightedWeights_pos beta hw u
      have hrev := fep_upper_gibbs_bogoliubov hn hbeta hw' (u := fun i => -u i)
      rw [fep_antisymm hn hw] at hrev
      have hmean_neg :
          boltzmannMean (reweightedWeights beta w u) (fun i => -u i) =
            -boltzmannMean (reweightedWeights beta w u) u := by
        unfold boltzmannMean
        have hsum : (∑ i : Fin n, reweightedWeights beta w u i * -u i) =
            -(∑ i : Fin n, reweightedWeights beta w u i * u i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsum, neg_div]
      linarith
    refine ⟨hlower, hupper, ?_, ?_⟩
    · constructor
      · intro heq i j
        by_contra hij
        have hlt := fep_upper_gibbs_bogoliubov_strict hn hbeta hw ⟨i, j, hij⟩
        linarith
      · intro hconst
        set c := u ⟨0, hn⟩
        have huc : ∀ i : Fin n, u i = c := fun i => hconst i ⟨0, hn⟩
        unfold fepFreeEnergy boltzmannMean
        have hZ0 : 0 < ∑ i : Fin n, w i := fin_sum_pos hn hw
        have h1 : (∑ i : Fin n, w i * Real.exp (-beta * u i)) =
            (∑ i : Fin n, w i) * Real.exp (-beta * c) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => by rw [huc i])
        have h2 : (∑ i : Fin n, w i * u i) = (∑ i : Fin n, w i) * c := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => by rw [huc i])
        rw [h1, h2, mul_div_cancel_left₀ _ (ne_of_gt hZ0), mul_div_cancel_left₀ _ (ne_of_gt hZ0),
            Real.log_exp]
        field_simp [ne_of_gt hbeta]
    · intro hnc
      have hup_lt := fep_upper_gibbs_bogoliubov_strict hn hbeta hw hnc
      have hw' : ∀ i, 0 < reweightedWeights beta w u i := reweightedWeights_pos beta hw u
      have hnc_neg : ∃ i j : Fin n, -u i ≠ -u j := by
        rcases hnc with ⟨i, j, hij⟩
        exact ⟨i, j, fun h => hij (neg_inj.mp h)⟩
      have hrev_lt := fep_upper_gibbs_bogoliubov_strict hn hbeta hw' hnc_neg
      rw [fep_antisymm hn hw] at hrev_lt
      have hmean_neg :
          boltzmannMean (reweightedWeights beta w u) (fun i => -u i) =
            -boltzmannMean (reweightedWeights beta w u) u := by
        unfold boltzmannMean
        have hsum : (∑ i : Fin n, reweightedWeights beta w u i * -u i) =
            -(∑ i : Fin n, reweightedWeights beta w u i * u i) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsum, neg_div]
      exact ⟨by linarith, hup_lt⟩
  · intro n beta w u v hn hbeta hw
    have hZ0 : 0 < ∑ i : Fin n, w i := fin_sum_pos hn hw
    have hZu : 0 < ∑ i : Fin n, w i * Real.exp (-beta * u i) :=
      fin_sum_pos hn (fun i => mul_pos (hw i) (Real.exp_pos _))
    have hZv : 0 < ∑ i : Fin n, w i * Real.exp (-beta * v i) :=
      fin_sum_pos hn (fun i => mul_pos (hw i) (Real.exp_pos _))
    refine ⟨?_, ?_, ?_⟩
    · intro hu_nn
      unfold fepFreeEnergy
      have hle : (∑ i : Fin n, w i * Real.exp (-beta * u i)) ≤ ∑ i : Fin n, w i := by
        refine Finset.sum_le_sum ?_
        intro i _
        have hexp : Real.exp (-beta * u i) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          nlinarith [hu_nn i]
        nlinarith [hw i]
      have hdiv_le : (∑ i : Fin n, w i * Real.exp (-beta * u i)) / (∑ i : Fin n, w i) ≤ 1 :=
        (div_le_one hZ0).mpr hle
      have hlog_le : Real.log ((∑ i : Fin n, w i * Real.exp (-beta * u i)) /
          (∑ i : Fin n, w i)) ≤ 0 :=
        Real.log_nonpos (le_of_lt (div_pos hZu hZ0)) hdiv_le
      have hinv : 0 < 1 / beta := by positivity
      nlinarith
    · intro huv
      unfold fepFreeEnergy
      have hle : (∑ i : Fin n, w i * Real.exp (-beta * v i)) ≤
          ∑ i : Fin n, w i * Real.exp (-beta * u i) := by
        refine Finset.sum_le_sum ?_
        intro i _
        have hexp : Real.exp (-beta * v i) ≤ Real.exp (-beta * u i) :=
          Real.exp_le_exp.mpr (by nlinarith [huv i])
        exact mul_le_mul_of_nonneg_left hexp (le_of_lt (hw i))
      have hlog := Real.log_le_log (div_pos hZv hZ0) (div_le_div_of_nonneg_right hle (le_of_lt hZ0))
      have hinv : 0 < 1 / beta := by positivity
      nlinarith
    · intro huv ⟨j, hj⟩
      unfold fepFreeEnergy
      have hlt : (∑ i : Fin n, w i * Real.exp (-beta * v i)) <
          ∑ i : Fin n, w i * Real.exp (-beta * u i) := by
        refine Finset.sum_lt_sum
          (fun i _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [huv i])) (le_of_lt (hw i)))
          ⟨j, Finset.mem_univ j,
            mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (hw j)⟩
      have hlog := Real.log_lt_log (div_pos hZv hZ0) (div_lt_div_of_pos_right hlt hZ0)
      have hinv : 0 < 1 / beta := by positivity
      nlinarith
  · intro n beta lam w u hn hbeta hw
    let Z : ℝ → ℝ := fun t => ∑ i : Fin n, w i * Real.exp (-beta * (t * u i))
    let N : ℝ → ℝ := fun t => ∑ i : Fin n, w i * Real.exp (-beta * (t * u i)) * u i
    let S2 : ℝ → ℝ := fun t => ∑ i : Fin n, w i * Real.exp (-beta * (t * u i)) * (u i) ^ 2
    have hZ0 : 0 < ∑ i : Fin n, w i := fin_sum_pos hn hw
    have hZ_pos : 0 < Z lam := fin_sum_pos hn (fun i => mul_pos (hw i) (Real.exp_pos _))
    have hZ_deriv : HasDerivAt Z (-beta * N lam) lam := by
      have hterm : ∀ i : Fin n,
          HasDerivAt (fun t => w i * Real.exp (-beta * (t * u i)))
            (-beta * (w i * Real.exp (-beta * (lam * u i)) * u i)) lam := by
        intro i
        have hlin : HasDerivAt (fun t : ℝ => -beta * (t * u i)) (-beta * (1 * u i)) lam :=
          ((hasDerivAt_id lam).mul_const (u i)).const_mul (-beta)
        exact (hlin.exp.const_mul (w i)).congr_deriv (by ring)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
      exact hsum.congr_deriv (by rw [← Finset.mul_sum])
    have hN_deriv : HasDerivAt N (-beta * S2 lam) lam := by
      have hterm : ∀ i : Fin n,
          HasDerivAt (fun t => w i * Real.exp (-beta * (t * u i)) * u i)
            (-beta * (w i * Real.exp (-beta * (lam * u i)) * (u i) ^ 2)) lam := by
        intro i
        have hlin : HasDerivAt (fun t : ℝ => -beta * (t * u i)) (-beta * (1 * u i)) lam :=
          ((hasDerivAt_id lam).mul_const (u i)).const_mul (-beta)
        exact ((hlin.exp.const_mul (w i)).mul_const (u i)).congr_deriv (by ring)
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
      exact hsum.congr_deriv (by rw [← Finset.mul_sum])
    refine ⟨?_, ?_, ?_⟩
    · have hdiv_d : HasDerivAt (fun t => Z t / ∑ i : Fin n, w i)
          ((-beta * N lam) / ∑ i : Fin n, w i) lam :=
        hZ_deriv.div_const _
      have hlog_d : HasDerivAt (fun t => Real.log (Z t / ∑ i : Fin n, w i))
          (((-beta * N lam) / ∑ i : Fin n, w i) / (Z lam / ∑ i : Fin n, w i)) lam :=
        hdiv_d.log (ne_of_gt (div_pos hZ_pos hZ0))
      have hG_d := hlog_d.const_mul (-(1 / beta))
      refine hG_d.congr_deriv ?_
      unfold boltzmannMean reweightedWeights
      change -(1 / beta) * (((-beta * N lam) / ∑ i : Fin n, w i) / (Z lam / ∑ i : Fin n, w i)) =
        (N lam) / (Z lam)
      field_simp [ne_of_gt hbeta, ne_of_gt hZ0, ne_of_gt hZ_pos]
    · have hq_d := hN_deriv.div hZ_deriv (ne_of_gt hZ_pos)
      have hmean_eq :
          (fun t => boltzmannMean (reweightedWeights beta w (fun i => t * u i)) u) =
            fun t => N t / Z t := rfl
      rw [hmean_eq]
      refine hq_d.congr_deriv ?_
      unfold boltzmannVar boltzmannMean reweightedWeights
      set mu := N lam / Z lam
      have hvar_expand :
          (∑ i : Fin n, w i * Real.exp (-beta * (lam * u i)) * (u i - mu) ^ 2) =
            S2 lam - mu ^ 2 * Z lam := by
        calc ∑ i : Fin n, w i * Real.exp (-beta * (lam * u i)) * (u i - mu) ^ 2
            = ∑ i : Fin n,
                (w i * Real.exp (-beta * (lam * u i)) * (u i) ^ 2 -
                  2 * mu * (w i * Real.exp (-beta * (lam * u i)) * u i) +
                  mu ^ 2 * (w i * Real.exp (-beta * (lam * u i)))) :=
              Finset.sum_congr rfl (fun i _ => by ring)
          _ = S2 lam - 2 * mu * N lam + mu ^ 2 * Z lam := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.mul_sum, ← Finset.mul_sum]
          _ = S2 lam - mu ^ 2 * Z lam := by
              have hN : N lam = mu * Z lam := by
                simp only [mu]
                field_simp [ne_of_gt hZ_pos]
              rw [hN]
              ring
      change ((-beta * S2 lam) * Z lam - N lam * (-beta * N lam)) / Z lam ^ 2 =
        -beta * ((∑ i : Fin n, w i * Real.exp (-beta * (lam * u i)) * (u i - mu) ^ 2) / Z lam)
      rw [hvar_expand]
      simp only [mu]
      field_simp [ne_of_gt hZ_pos]
      ring
    · unfold boltzmannVar boltzmannMean
      refine div_nonneg (Finset.sum_nonneg ?_) (le_of_lt hZ_pos)
      intro i _
      exact mul_nonneg (le_of_lt (reweightedWeights_pos beta hw _ i)) (sq_nonneg _)

/-! ## Theorem 5: Conformational dRMSD Metric & SE(3) Invariance + Error Propagation -/

theorem solution_drmsd_metric_invariance_and_error_propagation :
    StatementDRMSDMetricInvarianceAndErrorPropagation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N M pairs coords d0 R t kc z0
    have hdist : ∀ n : Fin N,
        pairDist (R (coords (pairs n).1) + t) (R (coords (pairs n).2) + t) =
          pairDist (coords (pairs n).1) (coords (pairs n).2) := by
      intro n
      unfold pairDist
      have hsub : (R (coords (pairs n).1) + t) - (R (coords (pairs n).2) + t) =
          R (coords (pairs n).1 - coords (pairs n).2) := by
        rw [add_sub_add_right_eq_sub, ← map_sub]
      rw [hsub, R.norm_map]
    have hdrmsd :
        drmsdOfAtoms pairs (fun k => R (coords k) + t) d0 = drmsdOfAtoms pairs coords d0 := by
      unfold drmsdOfAtoms
      congr 1
      ext n
      exact hdist n
    exact ⟨hdrmsd, by rw [hdrmsd]⟩
  · intro N d d1 d2 hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hsum_nn : ∀ a b : Fin N → ℝ, 0 ≤ ∑ n : Fin N, (a n - b n) ^ 2 :=
      fun a b => Finset.sum_nonneg (fun n _ => sq_nonneg _)
    refine ⟨Real.sqrt_nonneg _, ?_, ?_, ?_, ?_, ?_⟩
    · unfold drmsdCoord
      rw [Real.sqrt_eq_zero (mul_nonneg (by positivity) (hsum_nn d d1))]
      constructor
      · intro h0
        have hsum0 : ∑ n : Fin N, (d n - d1 n) ^ 2 = 0 := by
          rcases mul_eq_zero.mp h0 with hinv | hs
          · exact absurd hinv (ne_of_gt (by positivity))
          · exact hs
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun n _ => sq_nonneg (d n - d1 n))).mp hsum0
        ext n
        have hn0 : (d n - d1 n) ^ 2 = 0 := hall n (Finset.mem_univ n)
        linarith [sq_eq_zero_iff.mp hn0]
      · intro heq
        subst heq
        simp
    · unfold drmsdCoord
      congr 2
      refine Finset.sum_congr rfl (fun n _ => by ring)
    · unfold drmsdCoord
      set A := ∑ n : Fin N, (d n - d1 n) ^ 2
      set B := ∑ n : Fin N, (d1 n - d2 n) ^ 2
      set C := ∑ n : Fin N, (d n - d2 n) ^ 2
      have hA : 0 ≤ A := hsum_nn d d1
      have hB : 0 ≤ B := hsum_nn d1 d2
      have hCS : (∑ n : Fin N, (d n - d1 n) * (d1 n - d2 n)) ^ 2 ≤ A * B :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n => d n - d1 n) (fun n => d1 n - d2 n)
      have hcross : ∑ n : Fin N, (d n - d1 n) * (d1 n - d2 n) ≤ Real.sqrt (A * B) := by
        calc ∑ n : Fin N, (d n - d1 n) * (d1 n - d2 n)
            ≤ |∑ n : Fin N, (d n - d1 n) * (d1 n - d2 n)| := le_abs_self _
          _ = Real.sqrt ((∑ n : Fin N, (d n - d1 n) * (d1 n - d2 n)) ^ 2) :=
              (Real.sqrt_sq_eq_abs _).symm
          _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hCS
      have hC_expand : C = A + 2 * (∑ n : Fin N, (d n - d1 n) * (d1 n - d2 n)) + B := by
        calc C = ∑ n : Fin N, ((d n - d1 n) + (d1 n - d2 n)) ^ 2 :=
              Finset.sum_congr rfl (fun n _ => by ring)
          _ = ∑ n : Fin N, ((d n - d1 n) ^ 2 + 2 * ((d n - d1 n) * (d1 n - d2 n)) +
                (d1 n - d2 n) ^ 2) :=
              Finset.sum_congr rfl (fun n _ => by ring)
          _ = A + 2 * (∑ n : Fin N, (d n - d1 n) * (d1 n - d2 n)) + B := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hC_le : C ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
        have hsq : (Real.sqrt A + Real.sqrt B) ^ 2 = A + 2 * Real.sqrt (A * B) + B := by
          rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sqrt_mul hA]
          ring
        linarith
      have hdiv_le : (1 / (N : ℝ)) * C ≤ (Real.sqrt ((1 / (N : ℝ)) * A) +
          Real.sqrt ((1 / (N : ℝ)) * B)) ^ 2 := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have hfac :
            (Real.sqrt (1 / (N : ℝ)) * Real.sqrt A + Real.sqrt (1 / (N : ℝ)) * Real.sqrt B) ^ 2 =
              (1 / (N : ℝ)) * (Real.sqrt A + Real.sqrt B) ^ 2 := by
          have : Real.sqrt (1 / (N : ℝ)) * Real.sqrt A + Real.sqrt (1 / (N : ℝ)) * Real.sqrt B =
              Real.sqrt (1 / (N : ℝ)) * (Real.sqrt A + Real.sqrt B) := by ring
          rw [this, mul_pow, Real.sq_sqrt (by positivity)]
        rw [hfac]
        exact mul_le_mul_of_nonneg_left hC_le (by positivity)
      calc Real.sqrt ((1 / (N : ℝ)) * C)
          ≤ Real.sqrt ((Real.sqrt ((1 / (N : ℝ)) * A) + Real.sqrt ((1 / (N : ℝ)) * B)) ^ 2) :=
            Real.sqrt_le_sqrt hdiv_le
        _ = Real.sqrt ((1 / (N : ℝ)) * A) + Real.sqrt ((1 / (N : ℝ)) * B) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · intro n0
      unfold drmsdCoord
      have hsingle : (d n0 - d1 n0) ^ 2 ≤ ∑ n : Fin N, (d n - d1 n) ^ 2 :=
        Finset.single_le_sum (fun n _ => sq_nonneg (d n - d1 n)) (Finset.mem_univ n0)
      have hdiv : (d n0 - d1 n0) ^ 2 / (N : ℝ) ≤ (1 / (N : ℝ)) * ∑ n : Fin N, (d n - d1 n) ^ 2 := by
        rw [one_div, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right hsingle (le_of_lt hN_pos)
      calc |d n0 - d1 n0| / Real.sqrt (N : ℝ)
          = Real.sqrt ((d n0 - d1 n0) ^ 2) / Real.sqrt (N : ℝ) := by rw [Real.sqrt_sq_eq_abs]
        _ = Real.sqrt ((d n0 - d1 n0) ^ 2 / (N : ℝ)) :=
            (Real.sqrt_div (sq_nonneg _) (N : ℝ)).symm
        _ ≤ Real.sqrt ((1 / (N : ℝ)) * ∑ n : Fin N, (d n - d1 n) ^ 2) :=
            Real.sqrt_le_sqrt hdiv
    · intro B hB hbd
      unfold drmsdCoord
      have hsum_le : (∑ n : Fin N, (d n - d1 n) ^ 2) ≤ (N : ℝ) * B ^ 2 := by
        calc ∑ n : Fin N, (d n - d1 n) ^ 2
            ≤ ∑ _n : Fin N, B ^ 2 := by
              refine Finset.sum_le_sum ?_
              intro n _
              have habs := hbd n
              have hsq : |d n - d1 n| ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (d n - d1 n)]
              simpa [sq_abs] using hsq
          _ = (N : ℝ) * B ^ 2 := by simp
      have hmul_le : (1 / (N : ℝ)) * ∑ n : Fin N, (d n - d1 n) ^ 2 ≤ B ^ 2 := by
        have h1 : (1 / (N : ℝ)) * ((N : ℝ) * B ^ 2) = B ^ 2 := by
          field_simp [ne_of_gt hN_pos]
        calc (1 / (N : ℝ)) * ∑ n : Fin N, (d n - d1 n) ^ 2
            ≤ (1 / (N : ℝ)) * ((N : ℝ) * B ^ 2) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = B ^ 2 := h1
      calc Real.sqrt ((1 / (N : ℝ)) * ∑ n : Fin N, (d n - d1 n) ^ 2)
          ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt hmul_le
        _ = B := Real.sqrt_sq hB
  · intro x y dx dy
    unfold pairDist
    have h1 := abs_norm_sub_norm_le ((x + dx) - (y + dy)) (x - y)
    have h2 : ((x + dx) - (y + dy)) - (x - y) = dx - dy := by abel
    rw [h2] at h1
    exact le_trans h1 (norm_sub_le dx dy)
  · intro N kc d d0 hN
    unfold confRestraintPot drmsdCoord
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hnn : 0 ≤ (1 / (N : ℝ)) * ∑ n : Fin N, (d n - d0 n) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun n _ => sq_nonneg _))
    rw [sub_zero, Real.sq_sqrt hnn, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  · intro m sigma deriv hm hsig
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    let a : Fin m → ℝ := fun i => |deriv i| * sigma i
    have ha_nn : ∀ i : Fin m, 0 ≤ a i := fun i => mul_nonneg (abs_nonneg _) (hsig i)
    have ha_sq : ∀ i : Fin m, sigma i ^ 2 * deriv i ^ 2 = a i ^ 2 := by
      intro i
      simp only [a, mul_pow, sq_abs]
      ring
    have hgauss_eq : gaussianErrorProp sigma deriv = Real.sqrt (∑ i : Fin m, a i ^ 2) := by
      unfold gaussianErrorProp
      congr 1
      exact Finset.sum_congr rfl (fun i _ => ha_sq i)
    have hmax_eq : maxErrorAccum sigma deriv = ∑ i : Fin m, a i := rfl
    have hsum_a_nn : 0 ≤ ∑ i : Fin m, a i := Finset.sum_nonneg (fun i _ => ha_nn i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hgauss_eq, hmax_eq]
      have hCS : (∑ i : Fin m, (1 : ℝ) * a i) ^ 2 ≤
          (∑ _i : Fin m, (1 : ℝ) ^ 2) * (∑ i : Fin m, a i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) a
      have hCS' : (∑ i : Fin m, a i) ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, a i ^ 2 := by
        simpa using hCS
      have hdiv : (∑ i : Fin m, a i) ^ 2 / (m : ℝ) ≤ ∑ i : Fin m, a i ^ 2 :=
        (div_le_iff₀ hm_pos).mpr (by linarith)
      calc (∑ i : Fin m, a i) / Real.sqrt (m : ℝ)
          = Real.sqrt ((∑ i : Fin m, a i) ^ 2) / Real.sqrt (m : ℝ) := by
            rw [Real.sqrt_sq hsum_a_nn]
        _ = Real.sqrt ((∑ i : Fin m, a i) ^ 2 / (m : ℝ)) :=
            (Real.sqrt_div (sq_nonneg _) (m : ℝ)).symm
        _ ≤ Real.sqrt (∑ i : Fin m, a i ^ 2) := Real.sqrt_le_sqrt hdiv
    · rw [hgauss_eq, hmax_eq]
      have hsq_le : (∑ i : Fin m, a i ^ 2) ≤ (∑ i : Fin m, a i) ^ 2 := by
        calc ∑ i : Fin m, a i ^ 2
            ≤ ∑ i : Fin m, a i * (∑ j : Fin m, a j) := by
              refine Finset.sum_le_sum ?_
              intro i _
              have hle : a i ≤ ∑ j : Fin m, a j :=
                Finset.single_le_sum (fun j _ => ha_nn j) (Finset.mem_univ i)
              nlinarith [ha_nn i]
          _ = (∑ i : Fin m, a i) ^ 2 := by rw [← Finset.sum_mul, sq]
      calc Real.sqrt (∑ i : Fin m, a i ^ 2)
          ≤ Real.sqrt ((∑ i : Fin m, a i) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = ∑ i : Fin m, a i := Real.sqrt_sq hsum_a_nn
    · rintro ⟨i, j, hij, hai, haj⟩
      rw [hgauss_eq, hmax_eq]
      have hpair_le : a i + a j ≤ ∑ k : Fin m, a k := by
        have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => ha_nn k)
        simpa [Finset.sum_pair hij] using hle
      have hsq_lt : (∑ k : Fin m, a k ^ 2) < (∑ k : Fin m, a k) ^ 2 := by
        calc ∑ k : Fin m, a k ^ 2
            < ∑ k : Fin m, a k * (∑ l : Fin m, a l) := by
              refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ i, ?_⟩
              · intro k _
                have hle : a k ≤ ∑ l : Fin m, a l :=
                  Finset.single_le_sum (fun l _ => ha_nn l) (Finset.mem_univ k)
                nlinarith [ha_nn k]
              · have hlt : a i < ∑ l : Fin m, a l := by linarith
                nlinarith
          _ = (∑ k : Fin m, a k) ^ 2 := by rw [← Finset.sum_mul, sq]
      calc Real.sqrt (∑ k : Fin m, a k ^ 2)
          < Real.sqrt ((∑ k : Fin m, a k) ^ 2) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _)) hsq_lt
        _ = ∑ k : Fin m, a k := Real.sqrt_sq hsum_a_nn
    · intro hpm
      constructor
      · unfold gaussianErrorProp
        congr 1
        refine Finset.sum_congr rfl ?_
        intro i _
        rcases hpm i with h | h <;> rw [h] <;> ring
      · unfold maxErrorAccum
        refine Finset.sum_congr rfl ?_
        intro i _
        rcases hpm i with h | h <;> simp [h]
  · intro m s dx sigLo sigHi hs hdx
    constructor
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum ?_
      intro i _
      rcases hs i with h | h
      · simp only [h, ↓reduceIte, one_mul]
        exact (hdx i).1
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [h, hne, ↓reduceIte]
        linarith [(hdx i).2]
    · refine Finset.sum_le_sum ?_
      intro i _
      rcases hs i with h | h
      · simp only [h, ↓reduceIte, one_mul]
        exact (hdx i).2
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [h, hne, ↓reduceIte]
        linarith [(hdx i).1]
  · dsimp only
    have hv : ∀ (a b c d e f : ℝ),
        (![a, b, c, d, e, f] : Fin 6 → ℝ) 0 = a ∧
        (![a, b, c, d, e, f] : Fin 6 → ℝ) 1 = b ∧
        (![a, b, c, d, e, f] : Fin 6 → ℝ) 2 = c ∧
        (![a, b, c, d, e, f] : Fin 6 → ℝ) 3 = d ∧
        (![a, b, c, d, e, f] : Fin 6 → ℝ) 4 = e ∧
        (![a, b, c, d, e, f] : Fin 6 → ℝ) 5 = f :=
      fun _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hd := hv 1 (-1) (-1) (-1) 1 1
    have hu := hv 1.34 0.13 0.31 0.06 0 0.7
    have hl := hv 1.34 0.13 0.31 0.06 0 1.4
    have hup_val :
        gaussianErrorProp ![1.34, 0.13, 0.31, 0.06, 0, 0.7] ![1, -1, -1, -1, 1, 1] =
          Real.sqrt (24022 / 10000) := by
      unfold gaussianErrorProp
      rw [Fin.sum_univ_six, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2,
          hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
      congr 1
      norm_num
    have hlo_val :
        gaussianErrorProp ![1.34, 0.13, 0.31, 0.06, 0, 1.4] ![1, -1, -1, -1, 1, 1] =
          Real.sqrt (38722 / 10000) := by
      unfold gaussianErrorProp
      rw [Fin.sum_univ_six, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2,
          hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
      congr 1
      norm_num
    refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hup_val, Real.lt_sqrt (by norm_num)]
      norm_num
    · rw [hup_val, Real.sqrt_lt' (by norm_num)]
      norm_num
    · unfold maxErrorAccum
      rw [Fin.sum_univ_six, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2,
          hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
      norm_num
    · rw [hlo_val, Real.lt_sqrt (by norm_num)]
      norm_num
    · rw [hlo_val, Real.sqrt_lt' (by norm_num)]
      norm_num
    · unfold maxErrorAccum
      rw [Fin.sum_univ_six, hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2,
          hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
      norm_num

end BioProblems.AbetaProtofilamentBindingFreeEnergy
