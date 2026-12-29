import BioProblems.Statements.ColoredNoiseSublinearRNNDynamics

/-!
# Proofs for Dynamics of Random Recurrent Neural Networks: Colored Noise and Sublinear Activations

Complete machine-checked Lean 4 proofs for Mato, Rigatuso, and Torroba (2026),
arXiv:2610.31575.
-/

namespace BioProblems.ColoredNoiseSublinearRNNDynamics

theorem solution_colored_noise_and_pade_activation :
    StatementNoiseAndPadeActivation := by
  constructor
  · intro sigmaN tauN hs ht
    refine ⟨by positivity, by ring⟩
  · intro beta p phi hp0 hp1
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold padeAct
      have hsq : (-phi) ^ 2 = phi ^ 2 := neg_sq phi
      rw [hsq]
      ring
    · unfold padeAct; simp
    · unfold padeAct
      have hbase_ge : 1 ≤ 1 + beta ^ 2 * phi ^ 2 := by nlinarith [sq_nonneg (beta * phi)]
      have hbase_pos : 0 < 1 + beta ^ 2 * phi ^ 2 := by linarith
      have hexp_le : -(1 - p) / 2 ≤ 0 := by linarith
      have hrpow_pos : 0 ≤ (1 + beta ^ 2 * phi ^ 2) ^ (-(1 - p) / 2) :=
        le_of_lt (Real.rpow_pos_of_pos hbase_pos _)
      have hrpow_le : (1 + beta ^ 2 * phi ^ 2) ^ (-(1 - p) / 2) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hbase_ge hexp_le
      rw [abs_mul, abs_of_nonneg hrpow_pos]
      nlinarith [abs_nonneg phi]
    · unfold padeAct
      norm_num

theorem solution_weak_disorder_threshold_splitting :
    StatementWeakDisorderThresholdSplitting := by
  refine ⟨?_, ?_, ?_⟩
  · intro q f3 f5
    refine ⟨-(1 / 24) * f3 ^ 3 - (1 / 4) * f3 * f5 +
        (1 / 24) * f3 ^ 4 * q - (1 / 96) * f3 ^ 2 * f5 * q - (1 / 32) * f5 ^ 2 * q,
      (1 / 8) * f3 ^ 3 - (1 / 4) * f3 * f5 +
        (7 / 72) * f3 ^ 4 * q + (1 / 32) * f3 ^ 2 * f5 * q - (1 / 32) * f5 ^ 2 * q, ?_, ?_⟩
    · unfold vDiffPoly lam2C1Poly; ring
    · unfold vDiffPoly lam2C2Poly; ring
  · intro q f3 f5 hf3 hq
    unfold lam2C1Poly lam2C2Poly
    have hpos : 0 < (1 / 3 : ℝ) * f3 ^ 2 * q ^ 2 := by positivity
    constructor
    · linarith
    · ring
  · intro D0 tau f3 hD0 htau hf3
    have hne : D0 ^ 2 / (tau ^ 2 * f3 ^ 2) ≠ 0 := by positivity
    field_simp [hne]

private lemma hasDerivAt_inv_cosh (kappa t : ℝ) :
    HasDerivAt (fun s => (Real.cosh (kappa * s))⁻¹)
      (-kappa * Real.sinh (kappa * t) / (Real.cosh (kappa * t)) ^ 2) t := by
  have h1 : HasDerivAt (fun s => kappa * s) kappa t := by
    simpa using (hasDerivAt_id t).const_mul kappa
  have h2 := h1.cosh
  have hcne : Real.cosh (kappa * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have h3 := h2.inv hcne
  change HasDerivAt (fun s => (Real.cosh (kappa * s))⁻¹) _ t at h3
  convert h3 using 1
  ring

private lemma hasDerivAt_sinh_div_cosh_sq (kappa t : ℝ) :
    HasDerivAt (fun s => Real.sinh (kappa * s) / (Real.cosh (kappa * s)) ^ 2)
      (kappa * (2 / (Real.cosh (kappa * t)) ^ 3 - 1 / Real.cosh (kappa * t))) t := by
  have h1 : HasDerivAt (fun s => kappa * s) kappa t := by
    simpa using (hasDerivAt_id t).const_mul kappa
  have hs := h1.sinh
  have hc := h1.cosh
  have hcsq : HasDerivAt (fun s => (Real.cosh (kappa * s)) ^ 2)
      (2 * Real.cosh (kappa * t) * (Real.sinh (kappa * t) * kappa)) t := by
    have hp := hc.pow 2
    change HasDerivAt (fun s => (Real.cosh (kappa * s)) ^ 2) _ t at hp
    convert hp using 1
    ring
  have hcne : Real.cosh (kappa * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hq := hs.div hcsq (pow_ne_zero 2 hcne)
  change HasDerivAt (fun s => Real.sinh (kappa * s) / (Real.cosh (kappa * s)) ^ 2) _ t at hq
  convert hq using 1
  have hcs : Real.cosh (kappa * t) ^ 2 - Real.sinh (kappa * t) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (kappa * t)
  have hs2 : Real.sinh (kappa * t) ^ 2 = Real.cosh (kappa * t) ^ 2 - 1 := by linarith
  field_simp [hcne]
  rw [hs2]
  ring

private lemma hasDerivAt_inv_cosh_cube (kappa t : ℝ) :
    HasDerivAt (fun s => (Real.cosh (kappa * s))⁻¹ ^ 3)
      (-3 * kappa * Real.sinh (kappa * t) / (Real.cosh (kappa * t)) ^ 4) t := by
  have h1 := (hasDerivAt_inv_cosh kappa t).pow 3
  change HasDerivAt (fun s => (Real.cosh (kappa * s))⁻¹ ^ 3) _ t at h1
  have hcne : Real.cosh (kappa * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  convert h1 using 1
  simp only [Nat.cast_ofNat, inv_pow]
  field_simp [hcne]

private lemma hasDerivAt_inv_cosh_sq (kappa t : ℝ) :
    HasDerivAt (fun s => (Real.cosh (kappa * s))⁻¹ ^ 2)
      (-2 * kappa * Real.sinh (kappa * t) / (Real.cosh (kappa * t)) ^ 3) t := by
  have h1 := (hasDerivAt_inv_cosh kappa t).pow 2
  change HasDerivAt (fun s => (Real.cosh (kappa * s))⁻¹ ^ 2) _ t at h1
  have hcne : Real.cosh (kappa * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  convert h1 using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hcne]

private lemma hasDerivAt_sinh_div_cosh_cube (kappa t : ℝ) :
    HasDerivAt (fun s => Real.sinh (kappa * s) / (Real.cosh (kappa * s)) ^ 3)
      (kappa * (3 / (Real.cosh (kappa * t)) ^ 4 - 2 / (Real.cosh (kappa * t)) ^ 2)) t := by
  have h1 : HasDerivAt (fun s => kappa * s) kappa t := by
    simpa using (hasDerivAt_id t).const_mul kappa
  have hs := h1.sinh
  have hc := h1.cosh
  have hccube : HasDerivAt (fun s => (Real.cosh (kappa * s)) ^ 3)
      (3 * (Real.cosh (kappa * t)) ^ 2 * (Real.sinh (kappa * t) * kappa)) t := by
    have hp := hc.pow 3
    change HasDerivAt (fun s => (Real.cosh (kappa * s)) ^ 3) _ t at hp
    convert hp using 1
    ring
  have hcne : Real.cosh (kappa * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hq := hs.div hccube (pow_ne_zero 3 hcne)
  change HasDerivAt (fun s => Real.sinh (kappa * s) / (Real.cosh (kappa * s)) ^ 3) _ t at hq
  convert hq using 1
  have hcs : Real.cosh (kappa * t) ^ 2 - Real.sinh (kappa * t) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (kappa * t)
  have hs2 : Real.sinh (kappa * t) ^ 2 = Real.cosh (kappa * t) ^ 2 - 1 := by linarith
  field_simp [hcne]
  rw [hs2]
  ring

theorem solution_poschl_teller_soliton_and_bound_state :
    StatementPoschlTellerSoliton := by
  intro tau kappa lam3 t htau hkappa hlam3
  set A := Real.sqrt (2 * kappa ^ 2 / lam3) with hA_def
  have hAsq : A ^ 2 = 2 * kappa ^ 2 / lam3 := Real.sq_sqrt (by positivity)
  have hsol_eq : solitonC kappa lam3 = fun s => A * (Real.cosh (kappa * s))⁻¹ := by
    ext s
    simp [solitonC, hA_def, div_eq_mul_inv]
  have hd1_fn : deriv (solitonC kappa lam3) =
      fun s => (-A * kappa) * (Real.sinh (kappa * s) / (Real.cosh (kappa * s)) ^ 2) := by
    ext s
    rw [hsol_eq]
    have h := (hasDerivAt_inv_cosh kappa s).const_mul A
    rw [h.deriv]
    ring
  have hd2_fn : deriv (deriv (solitonC kappa lam3)) =
      fun s => (A * kappa ^ 2) * ((Real.cosh (kappa * s))⁻¹ - 2 * (Real.cosh (kappa * s))⁻¹ ^ 3) := by
    ext s
    rw [hd1_fn]
    have h := (hasDerivAt_sinh_div_cosh_sq kappa s).const_mul (-A * kappa)
    rw [h.deriv]
    have hcne : Real.cosh (kappa * s) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    field_simp [hcne]
    ring
  have hd3_val : deriv (deriv (deriv (solitonC kappa lam3))) t =
      (A * kappa ^ 3) * (Real.sinh (kappa * t) / (Real.cosh (kappa * t)) ^ 2) *
        (6 / (Real.cosh (kappa * t)) ^ 2 - 1) := by
    rw [hd2_fn]
    have hsub := (hasDerivAt_inv_cosh kappa t).sub ((hasDerivAt_inv_cosh_cube kappa t).const_mul 2)
    have h := hsub.const_mul (A * kappa ^ 2)
    change HasDerivAt (fun s => A * kappa ^ 2 * ((Real.cosh (kappa * s))⁻¹ - 2 * (Real.cosh (kappa * s))⁻¹ ^ 3)) _ t at h
    rw [h.deriv]
    have hcne : Real.cosh (kappa * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    field_simp [hcne]
    ring
  have hpg_d1 : deriv (poschlTellerGround kappa) =
      fun s => (-2 * kappa) * (Real.sinh (kappa * s) / (Real.cosh (kappa * s)) ^ 3) := by
    ext s
    have h := hasDerivAt_inv_cosh_sq kappa s
    change deriv (fun u => (Real.cosh (kappa * u))⁻¹ ^ 2) s = _
    rw [h.deriv]
    ring
  have hpg_d2 : deriv (deriv (poschlTellerGround kappa)) t =
      kappa ^ 2 * (4 / (Real.cosh (kappa * t)) ^ 2 - 6 / (Real.cosh (kappa * t)) ^ 4) := by
    rw [hpg_d1]
    have h := (hasDerivAt_sinh_div_cosh_cube kappa t).const_mul (-2 * kappa)
    rw [h.deriv]
    have hcne : Real.cosh (kappa * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
    field_simp [hcne]
    ring
  have hcne : Real.cosh (kappa * t) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hcs : Real.cosh (kappa * t) ^ 2 - Real.sinh (kappa * t) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq (kappa * t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd2_fn, hsol_eq]
    have hlam3A : lam3 * A ^ 3 = 2 * kappa ^ 2 * A := by
      have h1 : lam3 * A ^ 2 = 2 * kappa ^ 2 := by
        rw [hAsq]; field_simp [ne_of_gt hlam3]
      calc lam3 * A ^ 3 = (lam3 * A ^ 2) * A := by ring
        _ = 2 * kappa ^ 2 * A := by rw [h1]
    have hrew :
        -(A * kappa ^ 2 * ((Real.cosh (kappa * t))⁻¹ - 2 * (Real.cosh (kappa * t))⁻¹ ^ 3)) +
          kappa ^ 2 * (A * (Real.cosh (kappa * t))⁻¹) -
          lam3 * (A * (Real.cosh (kappa * t))⁻¹) ^ 3 =
        (2 * kappa ^ 2 * A - lam3 * A ^ 3) * (Real.cosh (kappa * t))⁻¹ ^ 3 := by ring
    rw [hrew, hlam3A]; ring
  · rw [hd1_fn, hsol_eq]
    have hlam3A4 : lam3 * A ^ 4 = 2 * kappa ^ 2 * A ^ 2 := by
      have h1 : lam3 * A ^ 2 = 2 * kappa ^ 2 := by
        rw [hAsq]; field_simp [ne_of_gt hlam3]
      calc lam3 * A ^ 4 = (lam3 * A ^ 2) * A ^ 2 := by ring
        _ = 2 * kappa ^ 2 * A ^ 2 := by rw [h1]
    have hrew :
        (1 / 2) * (-A * kappa * (Real.sinh (kappa * t) / (Real.cosh (kappa * t)) ^ 2)) ^ 2 -
          (1 / 2) * kappa ^ 2 * (A * (Real.cosh (kappa * t))⁻¹) ^ 2 +
          lam3 / 4 * (A * (Real.cosh (kappa * t))⁻¹) ^ 4 =
        (1 / 2) * A ^ 2 * kappa ^ 2 *
          (Real.sinh (kappa * t) ^ 2 - Real.cosh (kappa * t) ^ 2 + 1) /
          (Real.cosh (kappa * t)) ^ 4 +
        (lam3 * A ^ 4 - 2 * kappa ^ 2 * A ^ 2) / (4 * (Real.cosh (kappa * t)) ^ 4) := by
      field_simp [hcne]; ring
    rw [hrew, hlam3A4]
    have hzero : Real.sinh (kappa * t) ^ 2 - Real.cosh (kappa * t) ^ 2 + 1 = 0 := by linarith
    rw [hzero]; ring
  · rw [hpg_d2]
    unfold poschlTellerPot poschlTellerGround
    field_simp [hcne]
    ring
  · rw [hd3_val, hd1_fn]
    unfold poschlTellerPot
    field_simp [hcne]
    ring

theorem solution_participation_dimension_and_universal_minimum :
    StatementParticipationDimension := by
  constructor
  · intro tau tauCorr lamEff omega htau hle hlam
    have htc_pos : 0 < tauCorr := lt_of_lt_of_le htau hle
    have htc_ne : tauCorr ≠ 0 := ne_of_gt htc_pos
    have hden_pos : 0 < 1 + tau ^ 2 * omega ^ 2 := by positivity
    have hden_ne : 1 + tau ^ 2 * omega ^ 2 ≠ 0 := ne_of_gt hden_pos
    have hform : dprOverN tau lamEff omega =
        ((tau ^ 2 * omega ^ 2 + tau ^ 2 / tauCorr ^ 2) / (1 + tau ^ 2 * omega ^ 2)) ^ 2 := by
      unfold dprOverN
      rw [hlam]
      congr 1
      field_simp [hden_ne, htc_ne]
      ring
    have h0 : dprOverN tau lamEff 0 = (tau / tauCorr) ^ 4 := by
      unfold dprOverN
      rw [hlam]
      field_simp [htc_ne]
      ring
    have hratio_le : tau ^ 2 / tauCorr ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos htc_pos)]
      nlinarith
    have hbase_ge : tau ^ 2 / tauCorr ^ 2 ≤
        (tau ^ 2 * omega ^ 2 + tau ^ 2 / tauCorr ^ 2) / (1 + tau ^ 2 * omega ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith [sq_nonneg (tau * omega)]
    have hbase_le : (tau ^ 2 * omega ^ 2 + tau ^ 2 / tauCorr ^ 2) / (1 + tau ^ 2 * omega ^ 2) ≤ 1 := by
      rw [div_le_one hden_pos]
      linarith
    have hbase_nonneg : 0 ≤ tau ^ 2 / tauCorr ^ 2 := by positivity
    refine ⟨hform, h0, ?_, ?_⟩
    · rw [hform]
      have hsq_eq : (tau / tauCorr) ^ 4 = (tau ^ 2 / tauCorr ^ 2) ^ 2 := by ring
      rw [hsq_eq]
      nlinarith
    · rw [hform]
      nlinarith
  · intro tau f3 D0 kappa htau hD0 hf3 htk
    rw [htk]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqabs : |f3| ^ 2 = f3 ^ 2 := sq_abs f3
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    have hrt3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [htau_ne, hrt3_ne]
    rw [hsq3, hsqabs]
    ring

theorem solution_hann_window_norm_and_schrodinger_lyapunov :
    StatementChaosCriterionAndHannNorm := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tau lamL htau hgt
    unfold schrodingerEnergy
    constructor
    · intro hE
      have h1 : (1 + lamL * tau) ^ 2 > 1 := by linarith
      have hfac : lamL * tau * (lamL * tau + 2) > 0 := by nlinarith
      have hlt : lamL * tau > 0 := by nlinarith
      nlinarith
    · intro hL
      have hlt : 0 < lamL * tau := mul_pos hL htau
      nlinarith
  · intro tau lamEff omega hpos
    unfold gammaBracket
    have hden_pos : 0 < (1 + tau ^ 2 * omega ^ 2 - lamEff ^ 2) ^ 2 := sq_pos_of_pos hpos
    have hsub : 0 ≤ (1 + tau ^ 2 * omega ^ 2) ^ 2 - (1 + tau ^ 2 * omega ^ 2 - lamEff ^ 2) ^ 2 := by
      have h1 : 1 + tau ^ 2 * omega ^ 2 - lamEff ^ 2 ≤ 1 + tau ^ 2 * omega ^ 2 := by
        nlinarith [sq_nonneg lamEff]
      nlinarith
    have hge : 1 ≤ (1 + tau ^ 2 * omega ^ 2) ^ 2 / (1 + tau ^ 2 * omega ^ 2 - lamEff ^ 2) ^ 2 := by
      rw [one_le_div hden_pos]
      linarith
    linarith
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hannWeight]
    norm_num
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    have h2 : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h1, h2, Real.cos_pi_sub, Real.cos_add_pi, Real.cos_pi_div_three]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hannWeight]
    norm_num
    have h1 : 2 * Real.pi / 4 = Real.pi / 2 := by ring
    have h2 : 2 * Real.pi * 2 / 4 = Real.pi := by ring
    have h3 : 2 * Real.pi * 3 / 4 = 3 * Real.pi / 2 := by ring
    have hcos3 : Real.cos (3 * Real.pi / 2) = 0 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    rw [h1, h2, h3, Real.cos_pi_div_two, Real.cos_pi, hcos3]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, hannWeight]
    norm_num
  · have h3 : (∑ k ∈ Finset.range 3, (hannWeight 3 k) ^ 2) = 1 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hannWeight]
      norm_num
    rw [h3]
    norm_num

end BioProblems.ColoredNoiseSublinearRNNDynamics
