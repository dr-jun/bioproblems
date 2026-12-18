import BioProblems.Statements.GeometricGraphBipartiteAffinity

/-!
# Formal Proofs for Geometric Graph-Based Deep Learning (DeepGGL)

Machine-verified Lean 4.33.1 + Mathlib proofs of all 7 theorem suites and published-equation
audits for Md Masud Rana, Farjana Tasnim Mukta & Duc D. Nguyen (2025),
*A geometric graph-based deep learning model for drug-target affinity prediction*,
BMC Bioinformatics 27:19, PMC12831358, PMID:41413775, DOI:10.1186/s12859-025-06347-2.
-/

namespace BioProblems.GeometricGraphBipartiteAffinity

noncomputable section

open Finset Filter Topology

/-! ### Helper lemmas for radial basis kernels (Eqs. 2-5) -/

private lemma rpow_div_nonneg {d eta : ℝ} (kappa : ℝ) (hd : 0 ≤ d) (heta : 0 < eta) :
    0 ≤ (d / eta) ^ kappa :=
  Real.rpow_nonneg (div_nonneg hd heta.le) kappa

private lemma hasDerivAt_phiExp {d eta kappa : ℝ} (hd : 0 < d) (heta : 0 < eta) :
    HasDerivAt (fun x => phiExp x eta kappa) (phiExpDeriv1 d eta kappa) d := by
  have hu_pos : 0 < d / eta := div_pos hd heta
  have h1 : HasDerivAt (fun x : ℝ => x / eta) (1 / eta) d := by
    simpa [one_div] using (hasDerivAt_id d).div_const eta
  have h2 := h1.rpow_const (p := kappa) (Or.inl hu_pos.ne')
  have h4 := h2.neg.exp
  exact h4.congr_deriv (by simp only [Pi.neg_apply]; unfold phiExpDeriv1; ring)

private lemma hasDerivAt_phiExpDeriv1 {d eta kappa : ℝ} (hd : 0 < d) (heta : 0 < eta) :
    HasDerivAt (fun x => phiExpDeriv1 x eta kappa) (phiExpDeriv2 d eta kappa) d := by
  have hu_pos : 0 < d / eta := div_pos hd heta
  have hdiv : HasDerivAt (fun x : ℝ => x / eta) (1 / eta) d := by
    simpa [one_div] using (hasDerivAt_id d).div_const eta
  have hpow := hdiv.rpow_const (p := kappa - 1) (Or.inl hu_pos.ne')
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-((x / eta) ^ kappa)))
      (phiExpDeriv1 d eta kappa) d := hasDerivAt_phiExp hd heta
  have hprod := (hpow.const_mul (-(kappa / eta))).mul hexp
  refine hprod.congr_deriv ?_
  unfold phiExpDeriv1 phiExpDeriv2
  have hexp_combine : (d / eta) ^ (kappa - 1) * (d / eta) ^ (kappa - 1) =
      (d / eta) ^ (kappa - 2) * (d / eta) ^ kappa := by
    rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
    congr 1; ring
  have hsub : kappa - 1 - 1 = kappa - 2 := by ring
  rw [hsub]
  calc
    -(kappa / eta) * (1 / eta * (kappa - 1) * (d / eta) ^ (kappa - 2)) *
        Real.exp (-((d / eta) ^ kappa)) +
      -(kappa / eta) * (d / eta) ^ (kappa - 1) *
        (-(kappa / eta) * (d / eta) ^ (kappa - 1) * Real.exp (-((d / eta) ^ kappa)))
      = -(kappa / eta) * (1 / eta * (kappa - 1) * (d / eta) ^ (kappa - 2)) *
          Real.exp (-((d / eta) ^ kappa)) +
        (kappa / eta) * (kappa / eta) *
          ((d / eta) ^ (kappa - 1) * (d / eta) ^ (kappa - 1)) *
          Real.exp (-((d / eta) ^ kappa)) := by ring
    _ = -(kappa / eta) * (1 / eta * (kappa - 1) * (d / eta) ^ (kappa - 2)) *
          Real.exp (-((d / eta) ^ kappa)) +
        (kappa / eta) * (kappa / eta) *
          ((d / eta) ^ (kappa - 2) * (d / eta) ^ kappa) *
          Real.exp (-((d / eta) ^ kappa)) := by rw [hexp_combine]
    _ = (kappa / eta ^ 2) * (d / eta) ^ (kappa - 2) * Real.exp (-((d / eta) ^ kappa)) *
          (kappa * (d / eta) ^ kappa - (kappa - 1)) := by ring

private lemma hasDerivAt_phiLorentz {d eta kappa : ℝ} (hd : 0 < d) (heta : 0 < eta) :
    HasDerivAt (fun x => phiLorentz x eta kappa) (phiLorentzDeriv1 d eta kappa) d := by
  have hu_pos : 0 < d / eta := div_pos hd heta
  have hdenom_pos : 0 < 1 + (d / eta) ^ kappa := by
    linarith [Real.rpow_pos_of_pos hu_pos kappa]
  have hdiv : HasDerivAt (fun x : ℝ => x / eta) (1 / eta) d := by
    simpa [one_div] using (hasDerivAt_id d).div_const eta
  have hpow := hdiv.rpow_const (p := kappa) (Or.inl hu_pos.ne')
  have hinv := (hpow.const_add 1).inv hdenom_pos.ne'
  exact hinv.congr_deriv (by unfold phiLorentzDeriv1; ring)

private lemma hasDerivAt_phiLorentzDeriv1 {d eta kappa : ℝ} (hd : 0 < d) (heta : 0 < eta) :
    HasDerivAt (fun x => phiLorentzDeriv1 x eta kappa) (phiLorentzDeriv2 d eta kappa) d := by
  have hu_pos : 0 < d / eta := div_pos hd heta
  have hdenom_pos : 0 < 1 + (d / eta) ^ kappa := by
    linarith [Real.rpow_pos_of_pos hu_pos kappa]
  have hdiv : HasDerivAt (fun x : ℝ => x / eta) (1 / eta) d := by
    simpa [one_div] using (hasDerivAt_id d).div_const eta
  have hpow1 := hdiv.rpow_const (p := kappa - 1) (Or.inl hu_pos.ne')
  have hpowk := hdiv.rpow_const (p := kappa) (Or.inl hu_pos.ne')
  have hden2 := (hpowk.const_add 1).pow 2
  have hden2_ne : (1 + (d / eta) ^ kappa) ^ 2 ≠ 0 := pow_ne_zero 2 hdenom_pos.ne'
  have hprod := (hpow1.const_mul (-(kappa / eta))).mul (hden2.inv hden2_ne)
  refine hprod.congr_deriv ?_
  unfold phiLorentzDeriv2
  have hexp_combine : (d / eta) ^ (kappa - 1) * (d / eta) ^ (kappa - 1) =
      (d / eta) ^ (kappa - 2) * (d / eta) ^ kappa := by
    rw [← Real.rpow_add hu_pos, ← Real.rpow_add hu_pos]
    congr 1; ring
  have hsub : kappa - 1 - 1 = kappa - 2 := by ring
  rw [hsub]
  simp only [Pi.inv_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hd_ne : 1 + (d / eta) ^ kappa ≠ 0 := hdenom_pos.ne'
  have heta_ne : eta ≠ 0 := heta.ne'
  field_simp [hd_ne, heta_ne]
  have hsq : ((d / eta) ^ (kappa - 1)) ^ 2 = (d / eta) ^ (kappa - 2) * (d / eta) ^ kappa := by
    rw [sq, hexp_combine]
  rw [hsq]
  ring

private lemma not_continuousAt_phiCutoff {phi : ℝ → ℝ} {c : ℝ} (hpos : 0 < phi c) :
    ¬ ContinuousAt (phiCutoff phi c) c := by
  intro hcont
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨delta, hdelta, hball⟩ := hcont (phi c / 2) (by linarith)
  have hdist : dist (c + delta / 2) c < delta := by
    rw [Real.dist_eq]
    have : c + delta / 2 - c = delta / 2 := by ring
    rw [this, abs_of_pos (by linarith)]
    linarith
  have hval := hball hdist
  have hnotle : ¬ (c + delta / 2 ≤ c) := by linarith
  have hle : c ≤ c := le_refl c
  simp only [phiCutoff, if_neg hnotle, if_pos hle, Real.dist_eq] at hval
  have habs : |0 - phi c| = phi c := by
    rw [zero_sub, abs_neg, abs_of_pos hpos]
  rw [habs] at hval
  linarith

/-! ### Theorem 1: Radial basis kernel dominance, monotonicity, range & boundary limits -/

/-- Exact analytical characterization of the DeepGGL generalized exponential and Lorentz
    radial basis kernels `Phi_E` and `Phi_L` (Eqs. 3-5): boundary values, exact range `(0, 1]`,
    strict antitonicity in distance, strict monotonicity in characteristic scale, universal
    dominance `Phi_E <= Phi_L` (strict for all `d > 0`), and limits as `d -> 0+` and `d -> infty`. -/
theorem solution_radial_kernel_dominance_and_monotonicity
    {eta kappa : ℝ} (heta : 0 < eta) (hkappa : 0 < kappa) :
    phiExp 0 eta kappa = 1 ∧
    phiLorentz 0 eta kappa = 1 ∧
    phiExp eta eta kappa = Real.exp (-1) ∧
    phiLorentz eta eta kappa = (2 : ℝ)⁻¹ ∧
    (∀ d : ℝ, 0 ≤ d → 0 < phiExp d eta kappa ∧ phiExp d eta kappa ≤ 1) ∧
    (∀ d : ℝ, 0 ≤ d → 0 < phiLorentz d eta kappa ∧ phiLorentz d eta kappa ≤ 1) ∧
    (∀ d1 d2 : ℝ, 0 ≤ d1 → d1 < d2 →
      phiExp d2 eta kappa < phiExp d1 eta kappa ∧
      phiLorentz d2 eta kappa < phiLorentz d1 eta kappa) ∧
    (∀ d eta1 eta2 : ℝ, 0 < d → 0 < eta1 → eta1 < eta2 →
      phiExp d eta1 kappa < phiExp d eta2 kappa ∧
      phiLorentz d eta1 kappa < phiLorentz d eta2 kappa) ∧
    (∀ d : ℝ, 0 ≤ d → phiExp d eta kappa ≤ phiLorentz d eta kappa) ∧
    (∀ d : ℝ, 0 < d → phiExp d eta kappa < phiLorentz d eta kappa) ∧
    Filter.Tendsto (fun d => phiExp d eta kappa) (nhdsWithin 0 (Set.Ici 0)) (nhds 1) ∧
    Filter.Tendsto (fun d => phiLorentz d eta kappa) (nhdsWithin 0 (Set.Ici 0)) (nhds 1) ∧
    Filter.Tendsto (fun d => phiExp d eta kappa) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun d => phiLorentz d eta kappa) Filter.atTop (nhds 0) := by
  have hE0 : phiExp 0 eta kappa = 1 := by
    unfold phiExp
    rw [zero_div, Real.zero_rpow hkappa.ne', neg_zero, Real.exp_zero]
  have hL0 : phiLorentz 0 eta kappa = 1 := by
    unfold phiLorentz
    rw [zero_div, Real.zero_rpow hkappa.ne', add_zero, inv_one]
  have hEe : phiExp eta eta kappa = Real.exp (-1) := by
    unfold phiExp
    rw [div_self heta.ne', Real.one_rpow]
  have hLe : phiLorentz eta eta kappa = (2 : ℝ)⁻¹ := by
    unfold phiLorentz
    rw [div_self heta.ne', Real.one_rpow]
    norm_num
  have hErange : ∀ d : ℝ, 0 ≤ d → 0 < phiExp d eta kappa ∧ phiExp d eta kappa ≤ 1 := by
    intro d hd
    refine ⟨Real.exp_pos _, ?_⟩
    unfold phiExp
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (rpow_div_nonneg kappa hd heta))
  have hLrange : ∀ d : ℝ, 0 ≤ d → 0 < phiLorentz d eta kappa ∧ phiLorentz d eta kappa ≤ 1 := by
    intro d hd
    have hu : 0 ≤ (d / eta) ^ kappa := rpow_div_nonneg kappa hd heta
    unfold phiLorentz
    refine ⟨inv_pos.mpr (by linarith), ?_⟩
    exact inv_le_one_of_one_le₀ (by linarith)
  have hanti : ∀ d1 d2 : ℝ, 0 ≤ d1 → d1 < d2 →
      phiExp d2 eta kappa < phiExp d1 eta kappa ∧
      phiLorentz d2 eta kappa < phiLorentz d1 eta kappa := by
    intro d1 d2 hd1 hlt
    have hdiv : d1 / eta < d2 / eta := div_lt_div_of_pos_right hlt heta
    have hpow : (d1 / eta) ^ kappa < (d2 / eta) ^ kappa :=
      Real.rpow_lt_rpow (div_nonneg hd1 heta.le) hdiv hkappa
    refine ⟨Real.exp_lt_exp.mpr (neg_lt_neg hpow), ?_⟩
    unfold phiLorentz
    have h1 : 0 < 1 + (d1 / eta) ^ kappa := by linarith [rpow_div_nonneg kappa hd1 heta]
    exact inv_strictAnti₀ h1 (by linarith)
  have hscale : ∀ d eta1 eta2 : ℝ, 0 < d → 0 < eta1 → eta1 < eta2 →
      phiExp d eta1 kappa < phiExp d eta2 kappa ∧
      phiLorentz d eta1 kappa < phiLorentz d eta2 kappa := by
    intro d eta1 eta2 hd he1 hlt
    have he2 : 0 < eta2 := lt_trans he1 hlt
    have hdiv : d / eta2 < d / eta1 := div_lt_div_of_pos_left hd he1 hlt
    have hpow : (d / eta2) ^ kappa < (d / eta1) ^ kappa :=
      Real.rpow_lt_rpow (div_nonneg hd.le he2.le) hdiv hkappa
    refine ⟨Real.exp_lt_exp.mpr (neg_lt_neg hpow), ?_⟩
    unfold phiLorentz
    have h1 : 0 < 1 + (d / eta2) ^ kappa := by linarith [rpow_div_nonneg kappa hd.le he2]
    exact inv_strictAnti₀ h1 (by linarith)
  have hdom_le : ∀ d : ℝ, 0 ≤ d → phiExp d eta kappa ≤ phiLorentz d eta kappa := by
    intro d hd
    have hu : 0 ≤ (d / eta) ^ kappa := rpow_div_nonneg kappa hd heta
    have hbound : 1 + (d / eta) ^ kappa ≤ Real.exp ((d / eta) ^ kappa) := by
      linarith [Real.add_one_le_exp ((d / eta) ^ kappa)]
    unfold phiExp phiLorentz
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) hbound
  have hdom_lt : ∀ d : ℝ, 0 < d → phiExp d eta kappa < phiLorentz d eta kappa := by
    intro d hd
    have hu : 0 < (d / eta) ^ kappa := Real.rpow_pos_of_pos (div_pos hd heta) kappa
    have hbound : 1 + (d / eta) ^ kappa < Real.exp ((d / eta) ^ kappa) := by
      linarith [Real.add_one_lt_exp hu.ne']
    unfold phiExp phiLorentz
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by linarith) hbound
  have hcont_pow : Continuous (fun d : ℝ => (d / eta) ^ kappa) :=
    (Real.continuous_rpow_const hkappa.le).comp (continuous_id.div_const eta)
  have hlimE0 : Filter.Tendsto (fun d => phiExp d eta kappa)
      (nhdsWithin 0 (Set.Ici 0)) (nhds 1) := by
    have hcont : Continuous (fun d : ℝ => phiExp d eta kappa) :=
      Real.continuous_exp.comp hcont_pow.neg
    have h0 := (hcont.continuousAt (x := 0)).tendsto
    rw [hE0] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlimL0 : Filter.Tendsto (fun d => phiLorentz d eta kappa)
      (nhdsWithin 0 (Set.Ici 0)) (nhds 1) := by
    have hne : (1 : ℝ) + (0 / eta) ^ kappa ≠ 0 := by
      rw [zero_div, Real.zero_rpow hkappa.ne']; norm_num
    have hcont : ContinuousAt (fun d : ℝ => phiLorentz d eta kappa) 0 :=
      (continuousAt_const.add hcont_pow.continuousAt).inv₀ hne
    have h0 := hcont.tendsto
    rw [hL0] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hpow_top : Filter.Tendsto (fun d : ℝ => (d / eta) ^ kappa) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hkappa).comp
      (Filter.Tendsto.atTop_div_const heta Filter.tendsto_id)
  have hlimEinf : Filter.Tendsto (fun d => phiExp d eta kappa) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hpow_top)
  have hlimLinf : Filter.Tendsto (fun d => phiLorentz d eta kappa) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_left Filter.atTop 1 hpow_top)
  exact ⟨hE0, hL0, hEe, hLe, hErange, hLrange, hanti, hscale, hdom_le, hdom_lt,
    hlimE0, hlimL0, hlimEinf, hlimLinf⟩

/-! ### Theorem 2: Kernel inflection geometry & Eq. (2) hard-cutoff jump discontinuity audit -/

/-- Exact first/second derivatives and convexity dichotomy of `Phi_E` and `Phi_L`, universal
    inflection ordering `0 < d_L* < d_E* < eta` for `kappa > 1`, and formal proof of Published
    Erratum 2 (the unsmoothed hard cutoff in Eq. 2 introduces a strictly positive jump
    discontinuity at every `c > 0`, losing `289/914 > 31.6%` of max Lorentz weight at `c = 5`). -/
theorem solution_kernel_inflection_and_cutoff_discontinuity :
    (∀ d eta kappa : ℝ, 0 < d → 0 < eta →
      HasDerivAt (fun x => phiExp x eta kappa) (phiExpDeriv1 d eta kappa) d ∧
      HasDerivAt (fun x => phiExpDeriv1 x eta kappa) (phiExpDeriv2 d eta kappa) d ∧
      HasDerivAt (fun x => phiLorentz x eta kappa) (phiLorentzDeriv1 d eta kappa) d ∧
      HasDerivAt (fun x => phiLorentzDeriv1 x eta kappa) (phiLorentzDeriv2 d eta kappa) d) ∧
    (∀ d eta kappa : ℝ, 0 < d → 0 < eta → 0 < kappa → kappa ≤ 1 →
      0 < phiExpDeriv2 d eta kappa ∧ 0 < phiLorentzDeriv2 d eta kappa) ∧
    (∀ eta kappa : ℝ, 0 < eta → 1 < kappa →
      0 < lorentzInflection eta kappa ∧
      lorentzInflection eta kappa < expInflection eta kappa ∧
      expInflection eta kappa < eta ∧
      phiExpDeriv2 (expInflection eta kappa) eta kappa = 0 ∧
      phiLorentzDeriv2 (lorentzInflection eta kappa) eta kappa = 0 ∧
      (∀ d : ℝ, 0 < d → d < expInflection eta kappa → phiExpDeriv2 d eta kappa < 0) ∧
      (∀ d : ℝ, expInflection eta kappa < d → 0 < phiExpDeriv2 d eta kappa) ∧
      (∀ d : ℝ, 0 < d → d < lorentzInflection eta kappa → phiLorentzDeriv2 d eta kappa < 0) ∧
      (∀ d : ℝ, lorentzInflection eta kappa < d → 0 < phiLorentzDeriv2 d eta kappa)) ∧
    (∀ c eta kappa : ℝ, 0 < c → 0 < eta → 0 < kappa →
      ¬ ContinuousAt (phiCutoff (fun d => phiExp d eta kappa) c) c ∧
      ¬ ContinuousAt (phiCutoff (fun d => phiLorentz d eta kappa) c) c) ∧
    (phiCutoff (fun d => phiLorentz d (17 / 5) 2) 5 5 -
      phiCutoff (fun d => phiLorentz d (17 / 5) 2) 5 (5 + 1 / 1000) = 289 / 914 ∧
      (3 : ℝ) / 10 < 289 / 914) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d eta kappa hd heta
    exact ⟨hasDerivAt_phiExp hd heta, hasDerivAt_phiExpDeriv1 hd heta,
      hasDerivAt_phiLorentz hd heta, hasDerivAt_phiLorentzDeriv1 hd heta⟩
  · intro d eta kappa hd heta hkappa hkle1
    have hu : 0 < d / eta := div_pos hd heta
    have hpowk : 0 < (d / eta) ^ kappa := Real.rpow_pos_of_pos hu kappa
    have hpow2 : 0 < (d / eta) ^ (kappa - 2) := Real.rpow_pos_of_pos hu (kappa - 2)
    have hfacE : 0 < (kappa / eta ^ 2) * (d / eta) ^ (kappa - 2) * Real.exp (-((d / eta) ^ kappa)) :=
      mul_pos (mul_pos (div_pos hkappa (sq_pos_of_pos heta)) hpow2) (Real.exp_pos _)
    have hden3 : 0 < ((1 + (d / eta) ^ kappa) ^ 3)⁻¹ :=
      inv_pos.mpr (pow_pos (by linarith) 3)
    have hfacL : 0 < (kappa / eta ^ 2) * (d / eta) ^ (kappa - 2) *
        ((1 + (d / eta) ^ kappa) ^ 3)⁻¹ :=
      mul_pos (mul_pos (div_pos hkappa (sq_pos_of_pos heta)) hpow2) hden3
    have hbrE : 0 < kappa * (d / eta) ^ kappa - (kappa - 1) := by nlinarith
    have hbrL : 0 < (kappa + 1) * (d / eta) ^ kappa - (kappa - 1) := by nlinarith
    exact ⟨mul_pos hfacE hbrE, mul_pos hfacL hbrL⟩
  · intro eta kappa heta hk1
    have hkappa : 0 < kappa := by linarith
    have hk_ne : kappa ≠ 0 := hkappa.ne'
    have hinvk : 0 < 1 / kappa := div_pos one_pos hkappa
    have hrL_pos : 0 < (kappa - 1) / (kappa + 1) := div_pos (by linarith) (by linarith)
    have hrE_pos : 0 < (kappa - 1) / kappa := div_pos (by linarith) hkappa
    have hrL_lt_rE : (kappa - 1) / (kappa + 1) < (kappa - 1) / kappa :=
      div_lt_div_of_pos_left (by linarith) hkappa (by linarith)
    have hrE_lt_1 : (kappa - 1) / kappa < 1 := (div_lt_one hkappa).mpr (by linarith)
    have hpowL_pos : 0 < ((kappa - 1) / (kappa + 1)) ^ (1 / kappa) :=
      Real.rpow_pos_of_pos hrL_pos (1 / kappa)
    have hpowL_lt_E : ((kappa - 1) / (kappa + 1)) ^ (1 / kappa) <
        ((kappa - 1) / kappa) ^ (1 / kappa) :=
      Real.rpow_lt_rpow hrL_pos.le hrL_lt_rE hinvk
    have hpowE_lt_1 : ((kappa - 1) / kappa) ^ (1 / kappa) < 1 := by
      simpa using Real.rpow_lt_rpow hrE_pos.le hrE_lt_1 hinvk
    have hdL_pos : 0 < lorentzInflection eta kappa := mul_pos heta hpowL_pos
    have hdL_lt_dE : lorentzInflection eta kappa < expInflection eta kappa :=
      mul_lt_mul_of_pos_left hpowL_lt_E heta
    have hdE_lt_eta : expInflection eta kappa < eta := by
      unfold expInflection
      nlinarith
    have hpow_dE : (expInflection eta kappa / eta) ^ kappa = (kappa - 1) / kappa := by
      unfold expInflection
      rw [mul_div_cancel_left₀ _ heta.ne', ← Real.rpow_mul hrE_pos.le, one_div_mul_cancel hk_ne,
        Real.rpow_one]
    have hpow_dL : (lorentzInflection eta kappa / eta) ^ kappa = (kappa - 1) / (kappa + 1) := by
      unfold lorentzInflection
      rw [mul_div_cancel_left₀ _ heta.ne', ← Real.rpow_mul hrL_pos.le, one_div_mul_cancel hk_ne,
        Real.rpow_one]
    have hE_zero : phiExpDeriv2 (expInflection eta kappa) eta kappa = 0 := by
      unfold phiExpDeriv2
      rw [hpow_dE, mul_div_cancel₀ _ hk_ne, sub_self, mul_zero]
    have hL_zero : phiLorentzDeriv2 (lorentzInflection eta kappa) eta kappa = 0 := by
      unfold phiLorentzDeriv2
      have hkp1_ne : kappa + 1 ≠ 0 := by linarith
      rw [hpow_dL, mul_div_cancel₀ _ hkp1_ne, sub_self, mul_zero]
    have hE_neg : ∀ d : ℝ, 0 < d → d < expInflection eta kappa → phiExpDeriv2 d eta kappa < 0 := by
      intro d hd hlt
      have hu : 0 < d / eta := div_pos hd heta
      have hfac : 0 < (kappa / eta ^ 2) * (d / eta) ^ (kappa - 2) *
          Real.exp (-((d / eta) ^ kappa)) :=
        mul_pos (mul_pos (div_pos hkappa (sq_pos_of_pos heta))
          (Real.rpow_pos_of_pos hu (kappa - 2))) (Real.exp_pos _)
      have hpow_lt : (d / eta) ^ kappa < (kappa - 1) / kappa := by
        rw [← hpow_dE]
        exact Real.rpow_lt_rpow hu.le (div_lt_div_of_pos_right hlt heta) hkappa
      have hbr : kappa * (d / eta) ^ kappa - (kappa - 1) < 0 := by
        have := (lt_div_iff₀' hkappa).mp hpow_lt
        linarith
      exact mul_neg_of_pos_of_neg hfac hbr
    have hE_pos : ∀ d : ℝ, expInflection eta kappa < d → 0 < phiExpDeriv2 d eta kappa := by
      intro d hgt
      have hdE_pos : 0 < expInflection eta kappa := lt_trans hdL_pos hdL_lt_dE
      have hd : 0 < d := lt_trans hdE_pos hgt
      have hu : 0 < d / eta := div_pos hd heta
      have hfac : 0 < (kappa / eta ^ 2) * (d / eta) ^ (kappa - 2) *
          Real.exp (-((d / eta) ^ kappa)) :=
        mul_pos (mul_pos (div_pos hkappa (sq_pos_of_pos heta))
          (Real.rpow_pos_of_pos hu (kappa - 2))) (Real.exp_pos _)
      have hpow_gt : (kappa - 1) / kappa < (d / eta) ^ kappa := by
        rw [← hpow_dE]
        exact Real.rpow_lt_rpow (div_nonneg hdE_pos.le heta.le)
          (div_lt_div_of_pos_right hgt heta) hkappa
      have hbr : 0 < kappa * (d / eta) ^ kappa - (kappa - 1) := by
        have := (div_lt_iff₀' hkappa).mp hpow_gt
        linarith
      exact mul_pos hfac hbr
    have hL_neg : ∀ d : ℝ, 0 < d → d < lorentzInflection eta kappa →
        phiLorentzDeriv2 d eta kappa < 0 := by
      intro d hd hlt
      have hu : 0 < d / eta := div_pos hd heta
      have hden3 : 0 < ((1 + (d / eta) ^ kappa) ^ 3)⁻¹ :=
        inv_pos.mpr (pow_pos (by linarith [Real.rpow_pos_of_pos hu kappa]) 3)
      have hfac : 0 < (kappa / eta ^ 2) * (d / eta) ^ (kappa - 2) *
          ((1 + (d / eta) ^ kappa) ^ 3)⁻¹ :=
        mul_pos (mul_pos (div_pos hkappa (sq_pos_of_pos heta))
          (Real.rpow_pos_of_pos hu (kappa - 2))) hden3
      have hpow_lt : (d / eta) ^ kappa < (kappa - 1) / (kappa + 1) := by
        rw [← hpow_dL]
        exact Real.rpow_lt_rpow hu.le (div_lt_div_of_pos_right hlt heta) hkappa
      have hbr : (kappa + 1) * (d / eta) ^ kappa - (kappa - 1) < 0 := by
        have := (lt_div_iff₀' (by linarith : 0 < kappa + 1)).mp hpow_lt
        linarith
      exact mul_neg_of_pos_of_neg hfac hbr
    have hL_pos : ∀ d : ℝ, lorentzInflection eta kappa < d → 0 < phiLorentzDeriv2 d eta kappa := by
      intro d hgt
      have hd : 0 < d := lt_trans hdL_pos hgt
      have hu : 0 < d / eta := div_pos hd heta
      have hden3 : 0 < ((1 + (d / eta) ^ kappa) ^ 3)⁻¹ :=
        inv_pos.mpr (pow_pos (by linarith [Real.rpow_pos_of_pos hu kappa]) 3)
      have hfac : 0 < (kappa / eta ^ 2) * (d / eta) ^ (kappa - 2) *
          ((1 + (d / eta) ^ kappa) ^ 3)⁻¹ :=
        mul_pos (mul_pos (div_pos hkappa (sq_pos_of_pos heta))
          (Real.rpow_pos_of_pos hu (kappa - 2))) hden3
      have hpow_gt : (kappa - 1) / (kappa + 1) < (d / eta) ^ kappa := by
        rw [← hpow_dL]
        exact Real.rpow_lt_rpow (div_nonneg hdL_pos.le heta.le)
          (div_lt_div_of_pos_right hgt heta) hkappa
      have hbr : 0 < (kappa + 1) * (d / eta) ^ kappa - (kappa - 1) := by
        have := (div_lt_iff₀' (by linarith : 0 < kappa + 1)).mp hpow_gt
        linarith
      exact mul_pos hfac hbr
    exact ⟨hdL_pos, hdL_lt_dE, hdE_lt_eta, hE_zero, hL_zero, hE_neg, hE_pos, hL_neg, hL_pos⟩
  · intro c eta kappa hc heta hkappa
    refine ⟨not_continuousAt_phiCutoff (Real.exp_pos _), not_continuousAt_phiCutoff ?_⟩
    unfold phiLorentz
    exact inv_pos.mpr (by linarith [rpow_div_nonneg kappa hc.le heta])
  · have hjump : phiCutoff (fun d => phiLorentz d (17 / 5) 2) 5 5 -
        phiCutoff (fun d => phiLorentz d (17 / 5) 2) 5 (5 + 1 / 1000) = 289 / 914 := by
      have hnotle : ¬ ((5 : ℝ) + 1 / 1000 ≤ 5) := by norm_num
      simp only [phiCutoff, le_refl, ↓reduceIte, if_neg hnotle, sub_zero]
      unfold phiLorentz
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact ⟨hjump, by norm_num⟩

/-! ### Theorem 3: Exact E(3) rigid-motion invariance & chirality blindness -/

private lemma euclidDist3_rigidTransform (R : Orthogonal3) (b u v : Vec3) :
    euclidDist3 (rigidTransform R b u) (rigidTransform R b v) = euclidDist3 u v := by
  unfold euclidDist3 normSq3 rigidTransform
  congr 1
  have hsub : (fun i => R.map u i + b i - (R.map v i + b i)) =
      R.map (fun i => u i - v i) := by
    rw [R.map_sub]
    ext i; ring
  rw [hsub, R.preserves_dot]

private lemma euclidDist3_comm (u v : Vec3) : euclidDist3 u v = euclidDist3 v u := by
  unfold euclidDist3 normSq3 dot3
  congr 1; ring

/-- Exact `E(3) = O(3) x| R^3` invariance of pairwise Euclidean distances and bipartite
    geometric centralities, coupled with an explicit pharmacological chirality-blindness proof:
    mirror reflection reverses 3D tetrahedral orientation (`det3 = 1 != -1`), yet opposite-handed
    `(R)` and `(S)` chiral tetrahedral enantiomers docked in a mirror-symmetric protein binding
    pocket yield identically equal ligand centralities and identical protein-centrality multisets
    (hence identical DeepGGL statistical descriptors for all 8 statistics). -/
theorem solution_e3_invariance_and_chirality_blindness :
    (∀ (R : Orthogonal3) (b u v : Vec3),
      euclidDist3 (rigidTransform R b u) (rigidTransform R b v) = euclidDist3 u v) ∧
    (∀ (nL : ℕ) (phi : ℝ → ℝ) (c : ℝ) (R : Orthogonal3) (b : Vec3)
      (rL : Fin nL → Vec3) (tL : Fin nL → ℕ) (tTarget : ℕ) (rP_i : Vec3),
      proteinCentralityCut phi c (fun j => rigidTransform R b (rL j)) tL tTarget
        (rigidTransform R b rP_i) =
      proteinCentralityCut phi c rL tL tTarget rP_i) ∧
    (∀ (nP : ℕ) (phi : ℝ → ℝ) (c : ℝ) (R : Orthogonal3) (b : Vec3)
      (rP : Fin nP → Vec3) (tP : Fin nP → ℕ) (tSource : ℕ) (rL_j : Vec3),
      ligandCentralityCut phi c (fun i => rigidTransform R b (rP i)) tP tSource
        (rigidTransform R b rL_j) =
      ligandCentralityCut phi c rP tP tSource rL_j) ∧
    (∀ u v w : Vec3, det3 (mirrorZ.map u) (mirrorZ.map v) (mirrorZ.map w) = -det3 u v w) ∧
    (∃ (rP : Fin 2 → Vec3) (tP : Fin 2 → ℕ)
      (rL_R rL_S : Fin 4 → Vec3) (tL : Fin 4 → ℕ),
      det3 (fun i => rL_R 1 i - rL_R 0 i) (fun i => rL_R 2 i - rL_R 0 i)
        (fun i => rL_R 3 i - rL_R 0 i) = 1 ∧
      det3 (fun i => rL_S 1 i - rL_S 0 i) (fun i => rL_S 2 i - rL_S 0 i)
        (fun i => rL_S 3 i - rL_S 0 i) = -1 ∧
      (∀ (phi : ℝ → ℝ) (c : ℝ) (j : Fin 4),
        ligandCentralityCut phi c rP tP 0 (rL_S j) =
        ligandCentralityCut phi c rP tP 0 (rL_R j)) ∧
      (∀ (phi : ℝ → ℝ) (c : ℝ) (tTarget : ℕ),
        proteinCentralityCut phi c rL_S tL tTarget (rP 0) =
        proteinCentralityCut phi c rL_R tL tTarget (rP 1) ∧
        proteinCentralityCut phi c rL_S tL tTarget (rP 1) =
        proteinCentralityCut phi c rL_R tL tTarget (rP 0))) := by
  refine ⟨euclidDist3_rigidTransform, ?_, ?_, ?_, ?_⟩
  · intro nL phi c R b rL tL tTarget rP_i
    unfold proteinCentralityCut
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [euclidDist3_rigidTransform]
  · intro nP phi c R b rP tP tSource rL_j
    unfold ligandCentralityCut
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [euclidDist3_rigidTransform]
  · intro u v w
    unfold det3 mirrorZ
    simp
    ring
  · let rP : Fin 2 → Vec3 := ![ ![2, 0, 1], ![2, 0, -1] ]
    let tP : Fin 2 → ℕ := ![0, 0]
    let rL_R : Fin 4 → Vec3 := ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
    let rL_S : Fin 4 → Vec3 := fun j => mirrorZ.map (rL_R j)
    let tL : Fin 4 → ℕ := ![0, 1, 2, 3]
    have hmir0 : mirrorZ.map (rP 0) = rP 1 := by
      ext i; fin_cases i <;> simp [rP, mirrorZ]
    have hmir1 : mirrorZ.map (rP 1) = rP 0 := by
      ext i; fin_cases i <;> simp [rP, mirrorZ]
    have hdist0 : ∀ u : Vec3, euclidDist3 (rP 0) (mirrorZ.map u) = euclidDist3 (rP 1) u := by
      intro u
      calc
        euclidDist3 (rP 0) (mirrorZ.map u)
          = euclidDist3 (rigidTransform mirrorZ 0 (rP 1)) (rigidTransform mirrorZ 0 u) := by
            have hr1 : rigidTransform mirrorZ 0 (rP 1) = rP 0 := by
              ext i; simp [rigidTransform, hmir1]
            have hru : rigidTransform mirrorZ 0 u = mirrorZ.map u := by
              ext i; simp [rigidTransform]
            rw [hr1, hru]
        _ = euclidDist3 (rP 1) u := euclidDist3_rigidTransform mirrorZ 0 (rP 1) u
    have hdist1 : ∀ u : Vec3, euclidDist3 (rP 1) (mirrorZ.map u) = euclidDist3 (rP 0) u := by
      intro u
      calc
        euclidDist3 (rP 1) (mirrorZ.map u)
          = euclidDist3 (rigidTransform mirrorZ 0 (rP 0)) (rigidTransform mirrorZ 0 u) := by
            have hr0 : rigidTransform mirrorZ 0 (rP 0) = rP 1 := by
              ext i; simp [rigidTransform, hmir0]
            have hru : rigidTransform mirrorZ 0 u = mirrorZ.map u := by
              ext i; simp [rigidTransform]
            rw [hr0, hru]
        _ = euclidDist3 (rP 0) u := euclidDist3_rigidTransform mirrorZ 0 (rP 0) u
    refine ⟨rP, tP, rL_R, rL_S, tL, ?_, ?_, ?_, ?_⟩
    · simp [det3, rL_R]
    · simp [det3, rL_S, rL_R, mirrorZ]
    · intro phi c j
      unfold ligandCentralityCut
      simp only [Fin.sum_univ_two, tP, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, rL_S]
      rw [hdist0, hdist1, add_comm]
    · intro phi c tTarget
      constructor
      · unfold proteinCentralityCut
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [rL_S, hdist0]
      · unfold proteinCentralityCut
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [rL_S, hdist1]

/-! ### Theorem 4: Bipartite handshaking, harmonic-mean pooling & Eq. (6) missing-cutoff erratum -/

/-- Exact bipartite handshaking equality (`proteinSideSum = ligandSideSum`), harmonic-mean
    pooling identity for combined protein+ligand centralities (Eq. 7), cutoff monotonicity, and
    formal proof of Published Erratum 1: Eq. (6) omits the cutoff condition `||r_i - r_j|| <= c`,
    collapsing the 5, 10, and 15 Angstrom multi-range channels identically on a witness at `8` Angstrom. -/
theorem solution_bipartite_handshaking_and_eq6_cutoff_erratum :
    (∀ {nP nL : ℕ} (phi : ℝ → ℝ) (c : ℝ)
      (rP : Fin nP → Vec3) (tP : Fin nP → ℕ)
      (rL : Fin nL → Vec3) (tL : Fin nL → ℕ) (tS tT : ℕ),
      proteinSideSum phi c rP tP rL tL tS tT = ligandSideSum phi c rP tP rL tL tS tT) ∧
    (∀ (W nP nL : ℝ), 0 < W → 0 < nP → 0 < nL →
      (2 * W) / (nP + nL) = 2 / ((W / nP)⁻¹ + (W / nL)⁻¹)) ∧
    (∀ {nL : ℕ} (phi : ℝ → ℝ) (c1 c2 : ℝ)
      (rL : Fin nL → Vec3) (tL : Fin nL → ℕ) (tTarget : ℕ) (rP_i : Vec3),
      (∀ d : ℝ, 0 ≤ d → 0 ≤ phi d) → c1 ≤ c2 →
      proteinCentralityCut phi c1 rL tL tTarget rP_i ≤
        proteinCentralityCut phi c2 rL tL tTarget rP_i ∧
      proteinCentralityCut phi c2 rL tL tTarget rP_i ≤
        proteinCentralityPub phi rL tL tTarget rP_i) ∧
    (∃ (rP_0 : Vec3) (rL : Fin 1 → Vec3) (tL : Fin 1 → ℕ),
      euclidDist3 rP_0 (rL 0) = 8 ∧
      proteinCentralityCut (fun d => phiExp d (17 / 5) 2) 5 rL tL 0 rP_0 = 0 ∧
      proteinCentralityCut (fun d => phiExp d (17 / 5) 2) 10 rL tL 0 rP_0 =
        phiExp 8 (17 / 5) 2 ∧
      proteinCentralityCut (fun d => phiExp d (17 / 5) 2) 15 rL tL 0 rP_0 =
        phiExp 8 (17 / 5) 2 ∧
      proteinCentralityPub (fun d => phiExp d (17 / 5) 2) rL tL 0 rP_0 =
        phiExp 8 (17 / 5) 2 ∧
      proteinCentralityCut (fun d => phiExp d (17 / 5) 2) 5 rL tL 0 rP_0 <
        proteinCentralityPub (fun d => phiExp d (17 / 5) 2) rL tL 0 rP_0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro nP nL phi c rP tP rL tL tS tT
    unfold proteinSideSum ligandSideSum proteinCentralityCut ligandCentralityCut
    have hP : (∑ i : Fin nP,
        if tP i = tS then
          ∑ j : Fin nL, if tL j = tT then phiCutoff phi c (euclidDist3 (rP i) (rL j)) else 0
        else 0) =
      ∑ i : Fin nP, ∑ j : Fin nL,
        if tP i = tS ∧ tL j = tT then phiCutoff phi c (euclidDist3 (rP i) (rL j)) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : tP i = tS
      · simp [hi]
      · simp [hi]
    have hL : (∑ j : Fin nL,
        if tL j = tT then
          ∑ i : Fin nP, if tP i = tS then phiCutoff phi c (euclidDist3 (rP i) (rL j)) else 0
        else 0) =
      ∑ j : Fin nL, ∑ i : Fin nP,
        if tP i = tS ∧ tL j = tT then phiCutoff phi c (euclidDist3 (rP i) (rL j)) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : tL j = tT
      · simp [hj]
      · simp [hj]
    rw [hP, hL, Finset.sum_comm]
  · intro W nP nL hW hnP hnL
    have hsum_ne : nP + nL ≠ 0 := by linarith
    field_simp [hW.ne', hnP.ne', hnL.ne', hsum_ne]
  · intro nL phi c1 c2 rL tL tTarget rP_i hphi hc
    constructor
    · unfold proteinCentralityCut
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : tL j = tTarget
      · simp only [if_pos hj, phiCutoff]
        by_cases h1 : euclidDist3 rP_i (rL j) ≤ c1
        · have h2 : euclidDist3 rP_i (rL j) ≤ c2 := le_trans h1 hc
          simp [h1, h2]
        · by_cases h2 : euclidDist3 rP_i (rL j) ≤ c2
          · simp only [if_neg h1, if_pos h2]
            exact hphi _ (Real.sqrt_nonneg _)
          · simp [h1, h2]
      · simp [hj]
    · unfold proteinCentralityCut proteinCentralityPub
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : tL j = tTarget
      · simp only [if_pos hj, phiCutoff]
        by_cases h2 : euclidDist3 rP_i (rL j) ≤ c2
        · simp [h2]
        · simp only [if_neg h2]
          exact hphi _ (Real.sqrt_nonneg _)
      · simp [hj]
  · let rP_0 : Vec3 := ![0, 0, 0]
    let rL : Fin 1 → Vec3 := ![ ![8, 0, 0] ]
    let tL : Fin 1 → ℕ := ![0]
    have hdist : euclidDist3 rP_0 (rL 0) = 8 := by
      unfold euclidDist3 normSq3 dot3
      simp only [rP_0, rL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      have h64 : (0 - 8 : ℝ) * (0 - 8) + (0 - 0) * (0 - 0) + (0 - 0) * (0 - 0) = 8 ^ 2 := by
        norm_num
      rw [h64, Real.sqrt_sq (by norm_num)]
    refine ⟨rP_0, rL, tL, hdist, ?_, ?_, ?_, ?_, ?_⟩
    · unfold proteinCentralityCut phiCutoff
      simp [tL, hdist]
      norm_num
    · unfold proteinCentralityCut phiCutoff
      simp [tL, hdist]
      norm_num
    · unfold proteinCentralityCut phiCutoff
      simp [tL, hdist]
      norm_num
    · unfold proteinCentralityPub
      simp [tL, hdist]
    · unfold proteinCentralityCut proteinCentralityPub phiCutoff
      simp only [Fin.sum_univ_one, tL, Matrix.cons_val_zero, ↓reduceIte, hdist]
      have hnot5 : ¬ ((8 : ℝ) ≤ 5) := by norm_num
      rw [if_neg hnot5]
      exact Real.exp_pos _

/-! ### Theorem 5: Residual block bi-Lipschitz stability & scaled dot-product attention (Eqs. 8-9) -/

private lemma softmax_denom_pos {T : ℕ} (hT : 0 < T) (s : Fin T → ℝ) :
    0 < ∑ l : Fin T, Real.exp (s l) :=
  Finset.sum_pos (fun l _ => Real.exp_pos (s l)) ⟨⟨0, hT⟩, Finset.mem_univ _⟩

private lemma softmaxWeight_pos {T : ℕ} (hT : 0 < T) (s : Fin T → ℝ) (j : Fin T) :
    0 < softmaxWeight s j :=
  div_pos (Real.exp_pos (s j)) (softmax_denom_pos hT s)

private lemma softmaxWeight_sum_one {T : ℕ} (hT : 0 < T) (s : Fin T → ℝ) :
    ∑ j : Fin T, softmaxWeight s j = 1 := by
  unfold softmaxWeight
  rw [← Finset.sum_div]
  exact div_self (softmax_denom_pos hT s).ne'

/-- Exact properties of DeepGGL's residual blocks and scaled dot-product attention (Eqs. 8-9):
    (a) Residual block bi-Lipschitz injectivity when `F` is `L`-Lipschitz (`L < 1`), alongside
        Published Erratum 3 (Eq. 8 channel mismatch `32 != 64` and `64 != 128` without projection);
    (b) Softmax positivity, row-stochasticity, and exact shift invariance;
    (c) Convex-hull preservation and `L_infty` non-expansiveness of scaled dot-product attention;
    (d) Constant-key uniform averaging collapse;
    (e) Published Erratum 4 (1-token flattening collapses `Attention(Q, K, V) = V` identically);
    (f) Softmax Jacobian weighted-variance PSD identity and sharp `L1` row bound `<= 1/2`. -/
theorem solution_residual_and_attention_properties :
    (∀ {d : ℕ} (F : (Fin d → ℝ) → (Fin d → ℝ)) (L : ℝ),
      0 ≤ L → L < 1 →
      (∀ x y : Fin d → ℝ, ∀ M : ℝ, (∀ i, |x i - y i| ≤ M) → ∀ i, |F x i - F y i| ≤ L * M) →
      Function.Injective (residualMap F)) ∧
    ((32 : ℕ) ≠ 64 ∧ (64 : ℕ) ≠ 128) ∧
    (∀ {T : ℕ}, 0 < T → ∀ (s : Fin T → ℝ) (c : ℝ),
      (∀ j : Fin T, 0 < softmaxWeight s j) ∧
      (∑ j : Fin T, softmaxWeight s j = 1) ∧
      (∀ j : Fin T, softmaxWeight (fun l => s l + c) j = softmaxWeight s j)) ∧
    (∀ {T dK dV : ℕ}, 0 < T → ∀ (Q K : Fin T → Fin dK → ℝ) (V : Fin T → Fin dV → ℝ)
      (i : Fin T) (r : Fin dV) (m M B : ℝ),
      ((∀ j : Fin T, m ≤ V j r ∧ V j r ≤ M) →
        m ≤ scaledDotAttention Q K V i r ∧ scaledDotAttention Q K V i r ≤ M) ∧
      ((∀ j : Fin T, |V j r| ≤ B) → |scaledDotAttention Q K V i r| ≤ B)) ∧
    (∀ {T dK dV : ℕ}, 0 < T → ∀ (Q : Fin T → Fin dK → ℝ) (k0 : Fin dK → ℝ)
      (V : Fin T → Fin dV → ℝ) (i : Fin T) (r : Fin dV),
      scaledDotAttention Q (fun _ => k0) V i r = (∑ j : Fin T, V j r) / (T : ℝ)) ∧
    (∀ {dK dV : ℕ} (Q K : Fin 1 → Fin dK → ℝ) (V : Fin 1 → Fin dV → ℝ) (r : Fin dV),
      scaledDotAttention Q K V 0 r = V 0 r) ∧
    (∀ {T : ℕ}, 0 < T → ∀ (s v : Fin T → ℝ),
      (∑ j : Fin T, ∑ l : Fin T, softmaxJacEntry s j l * v j * v l =
        ∑ j : Fin T, softmaxWeight s j * (v j - ∑ l : Fin T, softmaxWeight s l * v l) ^ 2) ∧
      (0 ≤ ∑ j : Fin T, ∑ l : Fin T, softmaxJacEntry s j l * v j * v l) ∧
      (∀ j : Fin T,
        ∑ l : Fin T, |softmaxJacEntry s j l| =
          2 * softmaxWeight s j * (1 - softmaxWeight s j) ∧
        ∑ l : Fin T, |softmaxJacEntry s j l| ≤ (1 : ℝ) / 2)) := by
  refine ⟨?_, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro d F L hL0 hL1 hLip x y hxy
    by_cases hd : d = 0
    · subst hd; ext i; exact Fin.elim0 i
    · have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd⟩, Finset.mem_univ _⟩
      let M : ℝ := Finset.univ.sup' hne (fun i => |x i - y i|)
      have hleM : ∀ i : Fin d, |x i - y i| ≤ M := fun i =>
        Finset.le_sup' (fun j => |x j - y j|) (Finset.mem_univ i)
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup' hne (fun i => |x i - y i|)
      have hM_val : M = |x i0 - y i0| := hi0
      have hEq : F x i0 + x i0 = F y i0 + y i0 := congrFun hxy i0
      have hdiff : x i0 - y i0 = -(F x i0 - F y i0) := by linarith
      have hM_eq : M = |F x i0 - F y i0| := by
        rw [hM_val, hdiff, abs_neg]
      have hLip0 : |F x i0 - F y i0| ≤ L * M := hLip x y M hleM i0
      have hM0 : 0 ≤ M := by rw [hM_val]; exact abs_nonneg _
      have hM_zero : M = 0 := by nlinarith
      ext i
      have hi_le : |x i - y i| ≤ 0 := by simpa [hM_zero] using hleM i
      have hi_eq : |x i - y i| = 0 := le_antisymm hi_le (abs_nonneg _)
      exact sub_eq_zero.mp (abs_eq_zero.mp hi_eq)
  · intro T hT s c
    refine ⟨softmaxWeight_pos hT s, softmaxWeight_sum_one hT s, ?_⟩
    intro j
    unfold softmaxWeight
    have hsum : (∑ l : Fin T, Real.exp (s l + c)) =
        Real.exp c * (∑ l : Fin T, Real.exp (s l)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Real.exp_add, mul_comm]
    rw [Real.exp_add, hsum, mul_comm (Real.exp (s j)) (Real.exp c)]
    exact mul_div_mul_left _ _ (Real.exp_pos c).ne'
  · intro T dK dV hT Q K V i r m M B
    let s : Fin T → ℝ := fun l => scaledDotScore (Q i) (K l)
    have hpos : ∀ j : Fin T, 0 ≤ softmaxWeight s j := fun j => (softmaxWeight_pos hT s j).le
    have hsum1 : ∑ j : Fin T, softmaxWeight s j = 1 := softmaxWeight_sum_one hT s
    constructor
    · intro hbd
      constructor
      · calc
          m = (∑ j : Fin T, softmaxWeight s j) * m := by rw [hsum1, one_mul]
          _ = ∑ j : Fin T, softmaxWeight s j * m := Finset.sum_mul _ _ _
          _ ≤ ∑ j : Fin T, softmaxWeight s j * V j r :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbd j).1 (hpos j)
      · calc
          ∑ j : Fin T, softmaxWeight s j * V j r
            ≤ ∑ j : Fin T, softmaxWeight s j * M :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbd j).2 (hpos j)
          _ = (∑ j : Fin T, softmaxWeight s j) * M := (Finset.sum_mul _ _ _).symm
          _ = M := by rw [hsum1, one_mul]
    · intro hB
      unfold scaledDotAttention
      calc
        |∑ j : Fin T, softmaxWeight s j * V j r|
          ≤ ∑ j : Fin T, |softmaxWeight s j * V j r| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin T, softmaxWeight s j * |V j r| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hpos j)]
        _ ≤ ∑ j : Fin T, softmaxWeight s j * B :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hB j) (hpos j)
        _ = (∑ j : Fin T, softmaxWeight s j) * B := (Finset.sum_mul _ _ _).symm
        _ = B := by rw [hsum1, one_mul]
  · intro T dK dV hT Q k0 V i r
    unfold scaledDotAttention softmaxWeight
    have hc_pos : 0 < Real.exp (scaledDotScore (Q i) k0) := Real.exp_pos _
    have hdenom : (∑ _l : Fin T, Real.exp (scaledDotScore (Q i) k0)) =
        (T : ℝ) * Real.exp (scaledDotScore (Q i) k0) := by
      simp [Finset.sum_const]
    have hw :
        Real.exp (scaledDotScore (Q i) k0) / (∑ _l : Fin T, Real.exp (scaledDotScore (Q i) k0)) =
        ((T : ℝ))⁻¹ := by
      rw [hdenom]
      have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
      field_simp [hc_pos.ne', hTne]
    simp_rw [hw]
    rw [← Finset.mul_sum, inv_mul_eq_div]
  · intro dK dV Q K V r
    unfold scaledDotAttention softmaxWeight
    simp only [Fin.sum_univ_one]
    rw [div_self (Real.exp_pos _).ne', one_mul]
  · intro T hT s v
    let w : Fin T → ℝ := softmaxWeight s
    let vbar : ℝ := ∑ l : Fin T, w l * v l
    have hsumw : ∑ j : Fin T, w j = 1 := softmaxWeight_sum_one hT s
    have hposw : ∀ j : Fin T, 0 < w j := softmaxWeight_pos hT s
    have hquad : ∑ j : Fin T, ∑ l : Fin T, softmaxJacEntry s j l * v j * v l =
        ∑ j : Fin T, w j * (v j - vbar) ^ 2 := by
      have hLHS : ∑ j : Fin T, ∑ l : Fin T, softmaxJacEntry s j l * v j * v l =
          (∑ j : Fin T, w j * (v j) ^ 2) - vbar ^ 2 := by
        have hinner : ∀ j : Fin T,
            (∑ l : Fin T, softmaxJacEntry s j l * v j * v l) =
            w j * (v j) ^ 2 - w j * v j * vbar := by
          intro j
          unfold softmaxJacEntry
          have hsplit : ∀ l : Fin T,
              w j * ((if j = l then (1 : ℝ) else 0) - w l) * v j * v l =
              (if j = l then w j * v j * v l else 0) - w j * v j * (w l * v l) := by
            intro l
            by_cases hjl : j = l <;> simp [hjl] <;> ring
          simp_rw [show ∀ l, softmaxWeight s j * ((if j = l then (1 : ℝ) else 0) -
              softmaxWeight s l) * v j * v l =
              (if j = l then w j * v j * v l else 0) - w j * v j * (w l * v l) from hsplit]
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ j),
            ← Finset.mul_sum]
          change w j * v j * v j - w j * v j * vbar = w j * v j ^ 2 - w j * v j * vbar
          ring
        simp_rw [hinner]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        change (∑ j : Fin T, w j * v j ^ 2) - vbar * vbar = (∑ j : Fin T, w j * v j ^ 2) - vbar ^ 2
        ring
      have hRHS : ∑ j : Fin T, w j * (v j - vbar) ^ 2 =
          (∑ j : Fin T, w j * (v j) ^ 2) - vbar ^ 2 := by
        have hexp : ∀ j : Fin T,
            w j * (v j - vbar) ^ 2 = w j * v j ^ 2 - 2 * vbar * (w j * v j) + vbar ^ 2 * w j := by
          intro j; ring
        simp_rw [hexp]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hsumw]
        change (∑ j : Fin T, w j * v j ^ 2) - 2 * vbar * vbar + vbar ^ 2 * 1 =
          (∑ j : Fin T, w j * v j ^ 2) - vbar ^ 2
        ring
      rw [hLHS, hRHS]
    have hpsd : 0 ≤ ∑ j : Fin T, ∑ l : Fin T, softmaxJacEntry s j l * v j * v l := by
      rw [hquad]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hposw j).le (sq_nonneg _)
    refine ⟨hquad, hpsd, ?_⟩
    intro j
    have hw_le1 : w j ≤ 1 := by
      rw [← hsumw]
      exact Finset.single_le_sum (fun l _ => (hposw l).le) (Finset.mem_univ j)
    have hL1 : ∑ l : Fin T, |softmaxJacEntry s j l| = 2 * w j * (1 - w j) := by
      have hterm : ∀ l : Fin T,
          |softmaxJacEntry s j l| =
          if j = l then w j * (1 - w j) else w j * w l := by
        intro l
        unfold softmaxJacEntry
        by_cases hjl : j = l
        · subst hjl
          simp only [↓reduceIte]
          exact abs_of_nonneg (mul_nonneg (hposw j).le (by linarith))
        · simp only [if_neg hjl, zero_sub, mul_neg, abs_neg]
          exact abs_of_nonneg (mul_nonneg (hposw j).le (hposw l).le)
      simp_rw [hterm]
      have hsplit : ∑ l : Fin T, (if j = l then w j * (1 - w j) else w j * w l) =
          w j * (1 - w j) + ∑ l ∈ Finset.univ.erase j, w j * w l := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun l hl => ?_
          have hne : j ≠ l := (Finset.ne_of_mem_erase hl).symm
          simp [hne]
      rw [hsplit, ← Finset.mul_sum]
      have hrest : ∑ l ∈ Finset.univ.erase j, w l = 1 - w j := by
        have h := Finset.add_sum_erase Finset.univ w (Finset.mem_univ j)
        rw [hsumw] at h
        linarith
      rw [hrest]
      ring
    refine ⟨hL1, ?_⟩
    rw [hL1]
    nlinarith [sq_nonneg (w j - (1 : ℝ) / 2)]

/-! ### Theorem 6: Pearson-RMSE bounds, affine invariance, unique minimizer & MAE-RMSE equivalence -/

private lemma vecMean_affine {n : ℕ} (hn : 0 < n) (a b : ℝ) (x : Fin n → ℝ) :
    vecMean (fun i => a * x i + b) = a * vecMean x + b := by
  unfold vecMean
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

private lemma pearsonR_bounds {n : ℕ} {y yhat : Fin n → ℝ}
    (hy : 0 < centeredSumSq y) (hyhat : 0 < centeredSumSq yhat) :
    -1 ≤ pearsonR y yhat ∧ pearsonR y yhat ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n => y i - vecMean y) (fun i : Fin n => yhat i - vecMean yhat)
  have hdenom : 0 < Real.sqrt (centeredSumSq y) * Real.sqrt (centeredSumSq yhat) :=
    mul_pos (Real.sqrt_pos.mpr hy) (Real.sqrt_pos.mpr hyhat)
  have hsq : (centeredCovSum y yhat) ^ 2 ≤
      (Real.sqrt (centeredSumSq y) * Real.sqrt (centeredSumSq yhat)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hy.le, Real.sq_sqrt hyhat.le]
    exact hcs
  have habs : |centeredCovSum y yhat| ≤
      Real.sqrt (centeredSumSq y) * Real.sqrt (centeredSumSq yhat) := by
    have h1 := sq_le_sq.mp hsq
    rwa [abs_of_pos hdenom] at h1
  unfold pearsonR
  rw [abs_le] at habs
  constructor
  · exact (le_div_iff₀ hdenom).mpr (by linarith [habs.1])
  · exact (div_le_iff₀ hdenom).mpr (by linarith [habs.2])

/-- Exact characterization of DeepGGL's hybrid loss and evaluation metrics (Eqs. 10-13):
    Cauchy-Schwarz bounds `-1 <= R_p <= 1`, nonnegativity of `L`, positive affine invariance and
    negative sign flip of `R_p`, unique global minimizer `yhat = y` iff `alpha < 1` (with
    arbitrary-error zero-loss degeneracy at `alpha = 1`), and sharp norm equivalence
    `MAE <= RMSE <= sqrt(n) MAE` with exact equality witnesses. -/
theorem solution_pearson_rmse_bounds_invariance_and_minimizer :
    (∀ {n : ℕ} (alpha : ℝ) (y yhat : Fin n → ℝ),
      0 ≤ alpha → alpha ≤ 1 → 0 < centeredSumSq y → 0 < centeredSumSq yhat →
      -1 ≤ pearsonR y yhat ∧ pearsonR y yhat ≤ 1 ∧ 0 ≤ compositeLoss alpha y yhat) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (y yhat : Fin n → ℝ) (a b : ℝ),
      (0 < a → pearsonR y (fun i => a * yhat i + b) = pearsonR y yhat) ∧
      (a < 0 → pearsonR y (fun i => a * yhat i + b) = -pearsonR y yhat)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (alpha : ℝ) (y yhat : Fin n → ℝ),
      0 ≤ alpha → alpha < 1 → 0 < centeredSumSq y →
      (yhat = y → compositeLoss alpha y yhat = 0) ∧
      (0 < centeredSumSq yhat → compositeLoss alpha y yhat = 0 → yhat = y)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (y : Fin n → ℝ) (b : ℝ),
      0 < centeredSumSq y → b ≠ 0 →
      compositeLoss 1 y (fun i => y i + b) = 0 ∧
      rmse y (fun i => y i + b) = |b| ∧
      0 < rmse y (fun i => y i + b)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (y yhat : Fin n → ℝ),
      mae y yhat ≤ rmse y yhat ∧ rmse y yhat ≤ Real.sqrt (n : ℝ) * mae y yhat) ∧
    (∃ (y yhatEq yhatOut : Fin 4 → ℝ),
      mae y yhatEq = rmse y yhatEq ∧ 0 < mae y yhatEq ∧
      rmse y yhatOut = Real.sqrt 4 * mae y yhatOut ∧ 0 < mae y yhatOut) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n alpha y yhat ha0 ha1 hy hyhat
    obtain ⟨hlo, hhi⟩ := pearsonR_bounds hy hyhat
    refine ⟨hlo, hhi, ?_⟩
    unfold compositeLoss
    have h1 : 0 ≤ alpha * (1 - pearsonR y yhat) := mul_nonneg ha0 (by linarith)
    have h2 : 0 ≤ (1 - alpha) * rmse y yhat := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    linarith
  · intro n hn y yhat a b
    have hmean := vecMean_affine hn a b yhat
    have hdiff : ∀ i : Fin n, a * yhat i + b - vecMean (fun j => a * yhat j + b) =
        a * (yhat i - vecMean yhat) := by
      intro i; rw [hmean]; ring
    have hcov : centeredCovSum y (fun i => a * yhat i + b) = a * centeredCovSum y yhat := by
      unfold centeredCovSum
      simp_rw [hdiff]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hssq : centeredSumSq (fun i => a * yhat i + b) = a ^ 2 * centeredSumSq yhat := by
      unfold centeredSumSq
      simp_rw [hdiff]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsqrt : Real.sqrt (centeredSumSq (fun i => a * yhat i + b)) =
        |a| * Real.sqrt (centeredSumSq yhat) := by
      rw [hssq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]
    constructor
    · intro ha
      unfold pearsonR
      rw [hcov, hsqrt, abs_of_pos ha]
      have hmul : Real.sqrt (centeredSumSq y) * (a * Real.sqrt (centeredSumSq yhat)) =
          a * (Real.sqrt (centeredSumSq y) * Real.sqrt (centeredSumSq yhat)) := by ring
      rw [hmul, mul_div_mul_left _ _ ha.ne']
    · intro ha
      unfold pearsonR
      rw [hcov, hsqrt, abs_of_neg ha]
      have hmul : Real.sqrt (centeredSumSq y) * (-a * Real.sqrt (centeredSumSq yhat)) =
          (-a) * (Real.sqrt (centeredSumSq y) * Real.sqrt (centeredSumSq yhat)) := by ring
      have hnum : a * centeredCovSum y yhat = (-a) * (-centeredCovSum y yhat) := by ring
      rw [hmul, hnum, mul_div_mul_left _ _ (by linarith), neg_div]
  · intro n hn alpha y yhat ha0 ha1 hy
    constructor
    · intro heq
      rw [heq]
      unfold compositeLoss pearsonR rmse
      have hcov_eq : centeredCovSum y y = centeredSumSq y := by
        unfold centeredCovSum centeredSumSq
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hcov_eq, Real.mul_self_sqrt hy.le, div_self hy.ne']
      simp
    · intro hyhat hloss
      obtain ⟨_, hhi⟩ := pearsonR_bounds hy hyhat
      have h1 : 0 ≤ alpha * (1 - pearsonR y yhat) := mul_nonneg ha0 (by linarith)
      have h2 : 0 ≤ (1 - alpha) * rmse y yhat := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
      unfold compositeLoss at hloss
      have hterm2 : (1 - alpha) * rmse y yhat = 0 := by linarith
      have hrmse0 : rmse y yhat = 0 :=
        (mul_eq_zero.mp hterm2).resolve_left (by linarith)
      unfold rmse at hrmse0
      have hsum_nonneg : 0 ≤ (∑ i : Fin n, (y i - yhat i) ^ 2) / (n : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg n)
      have hdiv0 : (∑ i : Fin n, (y i - yhat i) ^ 2) / (n : ℝ) = 0 :=
        (Real.sqrt_eq_zero hsum_nonneg).mp hrmse0
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hsum0 : ∑ i : Fin n, (y i - yhat i) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hdiv0).resolve_right hn_ne
      have hterm0 : ∀ i ∈ (Finset.univ : Finset (Fin n)), (y i - yhat i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum0
      ext i
      have hi : y i - yhat i = 0 := sq_eq_zero_iff.mp (hterm0 i (Finset.mem_univ i))
      linarith
  · intro n hn y b hy hb
    have haff : pearsonR y (fun i => 1 * y i + b) = pearsonR y y := by
      have hmean := vecMean_affine hn 1 b y
      have hdiff : ∀ i : Fin n, 1 * y i + b - vecMean (fun j => 1 * y j + b) =
          y i - vecMean y := by
        intro i; rw [hmean]; ring
      unfold pearsonR centeredCovSum centeredSumSq
      simp_rw [hdiff]
    have hcov_eq : centeredCovSum y y = centeredSumSq y := by
      unfold centeredCovSum centeredSumSq
      refine Finset.sum_congr rfl fun i _ => by ring
    have hrp1 : pearsonR y (fun i => y i + b) = 1 := by
      have hfun : (fun i => y i + b) = (fun i => 1 * y i + b) := by ext i; ring
      rw [hfun, haff]
      unfold pearsonR
      rw [hcov_eq, Real.mul_self_sqrt hy.le, div_self hy.ne']
    have hrmse_b : rmse y (fun i => y i + b) = |b| := by
      unfold rmse
      have hsub : ∀ i : Fin n, (y i - (y i + b)) ^ 2 = b ^ 2 := by intro i; ring
      simp_rw [hsub]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [mul_div_cancel_left₀ _ hn_ne, Real.sqrt_sq_eq_abs]
    refine ⟨?_, hrmse_b, ?_⟩
    · unfold compositeLoss
      rw [hrp1]; ring
    · rw [hrmse_b]; exact abs_pos.mpr hb
  · intro n hn y yhat
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmae_nn : 0 ≤ mae y yhat :=
      div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) hn_pos.le
    constructor
    · rw [← Real.sqrt_sq hmae_nn]
      unfold mae rmse
      apply Real.sqrt_le_sqrt
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ : Fin n => (1 : ℝ)) (fun i : Fin n => |y i - yhat i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
      nlinarith
    · have hrhs_nn : 0 ≤ Real.sqrt (n : ℝ) * mae y yhat :=
        mul_nonneg (Real.sqrt_nonneg _) hmae_nn
      rw [← Real.sqrt_sq hrhs_nn]
      unfold rmse mae
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt hn_pos.le, div_pow]
      have hsum_le : ∑ i : Fin n, (y i - yhat i) ^ 2 ≤ (∑ i : Fin n, |y i - yhat i|) ^ 2 := by
        have hstep : ∀ i : Fin n,
            (y i - yhat i) ^ 2 ≤ |y i - yhat i| * (∑ j : Fin n, |y j - yhat j|) := by
          intro i
          rw [← sq_abs, sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j : Fin n => |y j - yhat j|)
              (fun j _ => abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
        calc
          ∑ i : Fin n, (y i - yhat i) ^ 2
            ≤ ∑ i : Fin n, |y i - yhat i| * (∑ j : Fin n, |y j - yhat j|) :=
            Finset.sum_le_sum fun i _ => hstep i
          _ = (∑ i : Fin n, |y i - yhat i|) ^ 2 := by rw [← Finset.sum_mul, sq]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hsimp : (n : ℝ) * ((∑ i : Fin n, |y i - yhat i|) ^ 2 / (n : ℝ) ^ 2) =
          (∑ i : Fin n, |y i - yhat i|) ^ 2 / (n : ℝ) := by
        field_simp [hn_ne]
      rw [hsimp]
      exact div_le_div_of_nonneg_right hsum_le hn_pos.le
  · refine ⟨![0, 0, 0, 0], ![1, 1, 1, 1], ![1, 0, 0, 0], ?_, ?_, ?_, ?_⟩
    · unfold mae rmse
      simp [Fin.sum_univ_four]
      norm_num
    · unfold mae
      simp [Fin.sum_univ_four]
      norm_num
    · unfold mae rmse
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [hsqrt4, h14]
    · unfold mae
      simp [Fin.sum_univ_four]

/-! ### Theorem 7: Composite loss non-convexity, zero-variance singularity & unit-scaling drift -/

/-- Formal audit of Published Erratum 5 on DeepGGL's hybrid Pearson-RMSE loss (Eqs. 10-11):
    (a) Zero-variance `0/0` singularity on every constant prediction vector `yhat = c * 1`;
    (b) Universal strict non-convexity of `L(y, .; alpha)` in `yhat` for EVERY `alpha in (0, 1]`
        (including DeepGGL's `alpha = 0.7`), proved via an exact Pythagorean witness;
    (c) Exact dimensional/unit-scaling drift `alpha' = alpha / (alpha + (1 - alpha) lambda)`
        when target affinities change units (converting `pKd` to `kcal/mol` by `1.3633` shifts
        `alpha = 0.7` strictly below `0.64`). -/
theorem solution_composite_loss_nonconvexity_singularity_and_unit_drift :
    (∀ {n : ℕ}, 0 < n → ∀ (y : Fin n → ℝ) (c : ℝ),
      centeredCovSum y (fun _ : Fin n => c) = 0 ∧ centeredSumSq (fun _ : Fin n => c) = 0) ∧
    (∀ alpha : ℝ, 0 < alpha → alpha ≤ 1 →
      ∃ (y yhat1 yhat2 : Fin 4 → ℝ),
        0 < centeredSumSq y ∧
        0 < centeredSumSq yhat1 ∧
        0 < centeredSumSq yhat2 ∧
        0 < centeredSumSq (fun i => (yhat1 i + yhat2 i) / 2) ∧
        (compositeLoss alpha y yhat1 + compositeLoss alpha y yhat2) / 2 <
          compositeLoss alpha y (fun i => (yhat1 i + yhat2 i) / 2)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (alpha lam : ℝ) (y yhat : Fin n → ℝ),
      0 ≤ alpha → alpha ≤ 1 → 0 < lam → 0 < centeredSumSq y → 0 < centeredSumSq yhat →
      compositeLoss alpha (fun i => lam * y i) (fun i => lam * yhat i) =
        (alpha + (1 - alpha) * lam) *
          compositeLoss (alpha / (alpha + (1 - alpha) * lam)) y yhat) ∧
    ((7 / 10 : ℝ) / ((7 / 10 : ℝ) + (1 - 7 / 10) * (13633 / 10000)) < 64 / 100) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro n hn y c
    have hmean : vecMean (fun _ : Fin n => c) = c := by
      unfold vecMean
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hn_ne]
    constructor
    · unfold centeredCovSum; simp [hmean]
    · unfold centeredSumSq; simp [hmean]
  · intro alpha ha0 ha1
    let t : ℝ := alpha / 4
    have ht : 0 < t := by positivity
    let y : Fin 4 → ℝ := witnessY
    let yhat1 : Fin 4 → ℝ := fun i => 3 * t * witnessW i
    let yhat2 : Fin 4 → ℝ := fun i => -4 * t * witnessY i
    let mid : Fin 4 → ℝ := fun i => (yhat1 i + yhat2 i) / 2
    have hmy : vecMean y = 0 := by
      unfold vecMean y witnessY; simp [Fin.sum_univ_four]
    have hm1 : vecMean yhat1 = 0 := by
      unfold vecMean yhat1 witnessW; simp [Fin.sum_univ_four]
    have hm2 : vecMean yhat2 = 0 := by
      unfold vecMean yhat2 witnessY; simp [Fin.sum_univ_four]
    have hmm : vecMean mid = 0 := by
      unfold vecMean mid yhat1 yhat2 witnessY witnessW; simp [Fin.sum_univ_four]; ring
    have hssy : centeredSumSq y = 4 := by
      unfold centeredSumSq; rw [hmy]; simp [y, witnessY, Fin.sum_univ_four]; norm_num
    have hss1 : centeredSumSq yhat1 = (6 * t) ^ 2 := by
      unfold centeredSumSq; rw [hm1]; simp [yhat1, witnessW, Fin.sum_univ_four]; ring
    have hss2 : centeredSumSq yhat2 = (8 * t) ^ 2 := by
      unfold centeredSumSq; rw [hm2]; simp [yhat2, witnessY, Fin.sum_univ_four]; ring
    have hssm : centeredSumSq mid = (5 * t) ^ 2 := by
      unfold centeredSumSq; rw [hmm]
      simp [mid, yhat1, yhat2, witnessY, witnessW, Fin.sum_univ_four]; ring
    have hcov1 : centeredCovSum y yhat1 = 0 := by
      unfold centeredCovSum; rw [hmy, hm1]
      simp [y, yhat1, witnessY, witnessW, Fin.sum_univ_four]
    have hcov2 : centeredCovSum y yhat2 = -16 * t := by
      unfold centeredCovSum; rw [hmy, hm2]
      simp [y, yhat2, witnessY, Fin.sum_univ_four]; ring
    have hcovm : centeredCovSum y mid = -8 * t := by
      unfold centeredCovSum; rw [hmy, hmm]
      simp [y, mid, yhat1, yhat2, witnessY, witnessW, Fin.sum_univ_four]; ring
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrp1 : pearsonR y yhat1 = 0 := by
      unfold pearsonR; rw [hcov1, zero_div]
    have hrp2 : pearsonR y yhat2 = -1 := by
      unfold pearsonR
      rw [hcov2, hssy, hss2, hsq4, Real.sqrt_sq (by linarith)]
      have ht_ne : t ≠ 0 := ht.ne'
      field_simp [ht_ne]; ring
    have hrpm : pearsonR y mid = -4 / 5 := by
      unfold pearsonR
      rw [hcovm, hssy, hssm, hsq4, Real.sqrt_sq (by linarith)]
      have ht_ne : t ≠ 0 := ht.ne'
      field_simp [ht_ne]; ring
    have hrmse1_eq : rmse y yhat1 = Real.sqrt (1 + 9 * t ^ 2) := by
      unfold rmse; congr 1
      simp [y, yhat1, witnessY, witnessW, Fin.sum_univ_four]; ring
    have hrmse2_eq : rmse y yhat2 = 1 + 4 * t := by
      unfold rmse
      have harg : (∑ i : Fin 4, (y i - yhat2 i) ^ 2) / ((4 : ℕ) : ℝ) = (1 + 4 * t) ^ 2 := by
        simp [y, yhat2, witnessY, Fin.sum_univ_four]; ring
      rw [harg, Real.sqrt_sq (by linarith)]
    have hrmsem_eq : rmse y mid = Real.sqrt ((1 + 2 * t) ^ 2 + 9 / 4 * t ^ 2) := by
      unfold rmse; congr 1
      simp [y, mid, yhat1, yhat2, witnessY, witnessW, Fin.sum_univ_four]; ring
    have hrmse1_ub : rmse y yhat1 ≤ 1 + 9 / 2 * t ^ 2 := by
      rw [hrmse1_eq]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg t]⟩
    have hrmsem_lb : 1 + 2 * t ≤ rmse y mid := by
      rw [hrmsem_eq]
      have hle : (1 + 2 * t) ^ 2 ≤ (1 + 2 * t) ^ 2 + 9 / 4 * t ^ 2 := by linarith [sq_nonneg t]
      calc
        1 + 2 * t = Real.sqrt ((1 + 2 * t) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt ((1 + 2 * t) ^ 2 + 9 / 4 * t ^ 2) := Real.sqrt_le_sqrt hle
    refine ⟨y, yhat1, yhat2, by rw [hssy]; norm_num, by rw [hss1]; positivity,
      by rw [hss2]; positivity, by rw [hssm]; positivity, ?_⟩
    unfold compositeLoss
    rw [hrp1, hrp2, hrpm, hrmse2_eq]
    have hdiff_rmse : (rmse y yhat1 + (1 + 4 * t)) / 2 - rmse y mid ≤ 9 / 4 * t ^ 2 := by
      linarith
    have h1ma_nn : 0 ≤ 1 - alpha := by linarith
    have hterm_ub : (1 - alpha) * ((rmse y yhat1 + (1 + 4 * t)) / 2 - rmse y mid) ≤
        (1 - alpha) * (9 / 4 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hdiff_rmse h1ma_nn
    have hstrict : (1 - alpha) * (9 / 4 * t ^ 2) < 3 / 10 * alpha := by
      have ht_def : t = alpha / 4 := rfl
      rw [ht_def]
      nlinarith [sq_nonneg alpha]
    linarith
  · intro n hn alpha lam y yhat ha0 ha1 hlam hy hyhat
    have hmy : vecMean (fun i => lam * y i) = lam * vecMean y := by
      simpa using vecMean_affine hn lam 0 y
    have hmyh : vecMean (fun i => lam * yhat i) = lam * vecMean yhat := by
      simpa using vecMean_affine hn lam 0 yhat
    have hcov : centeredCovSum (fun i => lam * y i) (fun i => lam * yhat i) =
        lam ^ 2 * centeredCovSum y yhat := by
      unfold centeredCovSum
      rw [hmy, hmyh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hssy : centeredSumSq (fun i => lam * y i) = lam ^ 2 * centeredSumSq y := by
      unfold centeredSumSq
      rw [hmy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hssyh : centeredSumSq (fun i => lam * yhat i) = lam ^ 2 * centeredSumSq yhat := by
      unfold centeredSumSq
      rw [hmyh, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hrp_inv : pearsonR (fun i => lam * y i) (fun i => lam * yhat i) = pearsonR y yhat := by
      unfold pearsonR
      rw [hcov, hssy, hssyh, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_mul (sq_nonneg lam),
        Real.sqrt_sq hlam.le]
      have hmul : lam * Real.sqrt (centeredSumSq y) * (lam * Real.sqrt (centeredSumSq yhat)) =
          lam ^ 2 * (Real.sqrt (centeredSumSq y) * Real.sqrt (centeredSumSq yhat)) := by ring
      rw [hmul, mul_div_mul_left _ _ (pow_ne_zero 2 hlam.ne')]
    have hrmse_scale : rmse (fun i => lam * y i) (fun i => lam * yhat i) = lam * rmse y yhat := by
      unfold rmse
      have hsum : (∑ i : Fin n, (lam * y i - lam * yhat i) ^ 2) / (n : ℝ) =
          lam ^ 2 * ((∑ i : Fin n, (y i - yhat i) ^ 2) / (n : ℝ)) := by
        have h1 : ∀ i : Fin n, (lam * y i - lam * yhat i) ^ 2 = lam ^ 2 * (y i - yhat i) ^ 2 := by
          intro i; ring
        simp_rw [h1]
        rw [← Finset.mul_sum, mul_div_assoc]
      rw [hsum, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
    have hden_pos : 0 < alpha + (1 - alpha) * lam := by nlinarith
    unfold compositeLoss
    rw [hrp_inv, hrmse_scale]
    field_simp [hden_pos.ne']
    ring

end

end BioProblems.GeometricGraphBipartiteAffinity
