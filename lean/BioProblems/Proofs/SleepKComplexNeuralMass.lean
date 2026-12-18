import BioProblems.Statements.SleepKComplexNeuralMass

/-!
# Formal Proofs for Characterization of K-Complexes and Slow Wave Activity in a Neural Mass Model

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all 5
verbatim-verified published errata (audited directly against `PMC4230734.pdf`, `PMC4230734.xml`,
`Table S1` [`pcbi.1003923.s002.pdf`], `Text S1` [`pcbi.1003923.s003.pdf`], and `Text S2`
[`pcbi.1003923.s004.pdf`]) for:

Arne Weigenand, Michael Schellenberger Costa, Hong-Viet Victor Ngo, Jens Christian Claussen &
Thomas Martinetz (2014), *Characterization of K-Complexes and Slow Wave Activity in a Neural Mass
Model*, *PLoS Computational Biology* 10(11): e1003923,
DOI:10.1371/journal.pcbi.1003923, PMID:25392991, PMCID:PMC4230734.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.SleepKComplexNeuralMass

noncomputable section

open Matrix Finset

/-! ### Auxiliary Analytical Helpers -/

private lemma logisticScale_pos : 0 < logisticScale := by
  unfold logisticScale
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  exact div_pos hpi hsq

private lemma logisticScale_sq : logisticScale ^ 2 = Real.pi ^ 2 / 3 := by
  unfold logisticScale
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma logisticScale_bounds :
    (31415 : ℝ) / 17321 < logisticScale ∧ logisticScale < (31416 : ℝ) / 17320 := by
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by
    have := Real.pi_gt_d4; linarith
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by
    have := Real.pi_lt_d4; linarith
  have hsq_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lo : (17320 : ℝ) / 10000 < Real.sqrt 3 := by
    have h1 : ((17320 : ℝ) / 10000) ^ 2 < 3 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hsq_hi : Real.sqrt 3 < (17321 : ℝ) / 10000 := by
    have h1 : (3 : ℝ) < ((17321 : ℝ) / 10000) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  unfold logisticScale
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hsq_pos]
    nlinarith
  · rw [div_lt_div_iff₀ hsq_pos (by norm_num)]
    nlinarith

private lemma hasDerivAt_alphaKernel (γ t : ℝ) :
    HasDerivAt (alphaKernel γ) (alphaKernelDeriv γ t) t := by
  have h1 : HasDerivAt (fun x : ℝ => γ ^ 2 * x) (γ ^ 2 * 1) t :=
    (hasDerivAt_id t).const_mul (γ ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-γ * x)) (Real.exp (-γ * t) * (-γ * 1)) t :=
    ((hasDerivAt_id t).const_mul (-γ)).exp
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  unfold alphaKernelDeriv
  ring

private lemma hasDerivAt_alphaKernelDeriv (γ t : ℝ) :
    HasDerivAt (alphaKernelDeriv γ) (alphaKernelDeriv2 γ t) t := by
  have h1 : HasDerivAt (fun x : ℝ => γ ^ 2 * (1 - γ * x)) (γ ^ 2 * (0 - γ * 1)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul γ)).const_mul (γ ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-γ * x)) (Real.exp (-γ * t) * (-γ * 1)) t :=
    ((hasDerivAt_id t).const_mul (-γ)).exp
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  unfold alphaKernelDeriv2
  ring

private lemma hasDerivAt_corticalQ (p : CorticalSigmoidParams) (V : ℝ) :
    HasDerivAt (corticalQ p) (corticalQDeriv p V) V := by
  have hlin :
      HasDerivAt (fun x : ℝ => -logisticScale * (x - p.theta) / p.sigma)
        (-logisticScale * (1 - 0) / p.sigma) V :=
    (((hasDerivAt_id V).sub (hasDerivAt_const V p.theta)).const_mul (-logisticScale)).div_const
      p.sigma
  have hexp :
      HasDerivAt (fun x : ℝ => Real.exp (-logisticScale * (x - p.theta) / p.sigma))
        (Real.exp (-logisticScale * (V - p.theta) / p.sigma) *
          (-logisticScale * (1 - 0) / p.sigma)) V :=
    hlin.exp
  have hden :
      HasDerivAt (fun x : ℝ => 1 + Real.exp (-logisticScale * (x - p.theta) / p.sigma))
        (0 + Real.exp (-logisticScale * (V - p.theta) / p.sigma) *
          (-logisticScale * (1 - 0) / p.sigma)) V :=
    (hasDerivAt_const V (1 : ℝ)).add hexp
  have hden_ne : 1 + Real.exp (-logisticScale * (V - p.theta) / p.sigma) ≠ 0 := by
    linarith [Real.exp_pos (-logisticScale * (V - p.theta) / p.sigma)]
  have hdiv := (hasDerivAt_const V p.Qmax).div hden hden_ne
  refine hdiv.congr_deriv ?_
  unfold corticalQDeriv
  have hsig_ne : p.sigma ≠ 0 := ne_of_gt p.sigma_pos
  field_simp [hsig_ne, hden_ne]
  ring

private lemma corticalQ_bounds (p : CorticalSigmoidParams) (V : ℝ) :
    0 < corticalQ p V ∧ corticalQ p V < p.Qmax := by
  unfold corticalQ
  have he := Real.exp_pos (-logisticScale * (V - p.theta) / p.sigma)
  have hq := p.Qmax_pos
  constructor
  · positivity
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith

private lemma corticalQ_strictMono (p : CorticalSigmoidParams) :
    StrictMono (corticalQ p) := by
  intro V1 V2 hlt
  unfold corticalQ
  have hC := logisticScale_pos
  have hs := p.sigma_pos
  have harg : -logisticScale * (V2 - p.theta) / p.sigma <
      -logisticScale * (V1 - p.theta) / p.sigma := by
    have hnum : -logisticScale * (V2 - p.theta) < -logisticScale * (V1 - p.theta) := by nlinarith
    exact div_lt_div_of_pos_right hnum hs
  have hexp := Real.exp_lt_exp.mpr harg
  have hd : 0 < 1 + Real.exp (-logisticScale * (V2 - p.theta) / p.sigma) := by
    linarith [Real.exp_pos (-logisticScale * (V2 - p.theta) / p.sigma)]
  exact div_lt_div_of_pos_left p.Qmax_pos hd (by linarith)

private lemma corticalQDeriv_pos (p : CorticalSigmoidParams) (V : ℝ) :
    0 < corticalQDeriv p V := by
  unfold corticalQDeriv
  have hq := p.Qmax_pos
  have hC := logisticScale_pos
  have hs := p.sigma_pos
  have he := Real.exp_pos (-logisticScale * (V - p.theta) / p.sigma)
  positivity

private lemma corticalQDeriv_le_maxSlope (p : CorticalSigmoidParams) (V : ℝ) :
    corticalQDeriv p V ≤ corticalQMaxSlope p := by
  unfold corticalQDeriv corticalQMaxSlope
  set e := Real.exp (-logisticScale * (V - p.theta) / p.sigma)
  have he : 0 < e := Real.exp_pos _
  have hden : 0 < (1 + e) ^ 2 := by positivity
  have hs := p.sigma_pos
  have h4s : 0 < 4 * p.sigma := by positivity
  rw [div_le_div_iff₀ hden h4s]
  have hcancel :
      p.Qmax * (logisticScale / p.sigma) * e * (4 * p.sigma) =
        4 * logisticScale * p.Qmax * e := by
    field_simp [ne_of_gt hs]
  rw [hcancel]
  have hprod : 0 ≤ logisticScale * p.Qmax * (1 - e) ^ 2 := by
    have := logisticScale_pos; have := p.Qmax_pos; positivity
  nlinarith

private lemma corticalQ_lipschitz (p : CorticalSigmoidParams) (V1 V2 : ℝ) :
    |corticalQ p V1 - corticalQ p V2| ≤ corticalQMaxSlope p * |V1 - V2| := by
  rcases lt_trichotomy V1 V2 with hlt | rfl | hgt
  · have hcont : ContinuousOn (corticalQ p) (Set.Icc V1 V2) := fun x _ =>
      (hasDerivAt_corticalQ p x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo V1 V2, HasDerivAt (corticalQ p) (corticalQDeriv p x) x :=
      fun x _ => hasDerivAt_corticalQ p x
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (corticalQ p) (corticalQDeriv p) hlt hcont hdiff
    have hsub : corticalQ p V2 - corticalQ p V1 = corticalQDeriv p c * (V2 - V1) := by
      have hne : V2 - V1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      field_simp [hne] at hc
      linarith
    have hpos_d : 0 < corticalQDeriv p c := corticalQDeriv_pos p c
    have hle : corticalQDeriv p c ≤ corticalQMaxSlope p := corticalQDeriv_le_maxSlope p c
    have hsub_pos : 0 < V2 - V1 := sub_pos.mpr hlt
    rw [abs_sub_comm (corticalQ p V1), abs_sub_comm V1 V2, hsub,
      abs_of_pos (mul_pos hpos_d hsub_pos), abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right hle (le_of_lt hsub_pos)
  · simp
  · have hcont : ContinuousOn (corticalQ p) (Set.Icc V2 V1) := fun x _ =>
      (hasDerivAt_corticalQ p x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo V2 V1, HasDerivAt (corticalQ p) (corticalQDeriv p x) x :=
      fun x _ => hasDerivAt_corticalQ p x
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (corticalQ p) (corticalQDeriv p) hgt hcont hdiff
    have hsub : corticalQ p V1 - corticalQ p V2 = corticalQDeriv p c * (V1 - V2) := by
      have hne : V1 - V2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      field_simp [hne] at hc
      linarith
    have hpos_d : 0 < corticalQDeriv p c := corticalQDeriv_pos p c
    have hle : corticalQDeriv p c ≤ corticalQMaxSlope p := corticalQDeriv_le_maxSlope p c
    have hsub_pos : 0 < V1 - V2 := sub_pos.mpr hgt
    rw [hsub, abs_of_pos (mul_pos hpos_d hsub_pos), abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right hle (le_of_lt hsub_pos)

private lemma naPumpEqFrac_bounds (p : NaHomeostasisParams) :
    0 < naPumpEqFrac p ∧ naPumpEqFrac p < 1 := by
  unfold naPumpEqFrac
  have h1 : 0 < p.NaEq ^ 3 := pow_pos p.NaEq_pos 3
  have h2 : 0 < p.Kp ^ 3 := pow_pos p.Kp_pos 3
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]
    linarith

private lemma hasDerivAt_naPump (p : NaHomeostasisParams) (na : ℝ) (hna : 0 ≤ na) :
    HasDerivAt (naPump p) (naPumpDeriv p na) na := by
  have hnum : HasDerivAt (fun x : ℝ => x ^ 3) (3 * na ^ 2) na := by
    have h := hasDerivAt_pow 3 na
    simpa [Nat.cast_ofNat] using h
  have hden : HasDerivAt (fun x : ℝ => x ^ 3 + p.Kp ^ 3) (3 * na ^ 2 + 0) na :=
    hnum.add (hasDerivAt_const na (p.Kp ^ 3))
  have hden_ne : na ^ 3 + p.Kp ^ 3 ≠ 0 := by
    have h1 : 0 ≤ na ^ 3 := pow_nonneg hna 3
    have h2 : 0 < p.Kp ^ 3 := pow_pos p.Kp_pos 3
    linarith
  have hfrac := hnum.div hden hden_ne
  have hsub := hfrac.sub (hasDerivAt_const na (naPumpEqFrac p))
  have hmul := hsub.const_mul p.Rpump
  refine hmul.congr_deriv ?_
  unfold naPumpDeriv
  field_simp [hden_ne]
  ring

private lemma naPump_strictMonoOn (p : NaHomeostasisParams) :
    StrictMonoOn (naPump p) (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold naPump
  have hKp3 : 0 < p.Kp ^ 3 := pow_pos p.Kp_pos 3
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  have hxy3 : x ^ 3 < y ^ 3 := pow_lt_pow_left₀ hxy hx (by norm_num)
  have hdx : 0 < x ^ 3 + p.Kp ^ 3 := by linarith
  have hdy : 0 < y ^ 3 + p.Kp ^ 3 := by linarith
  have hfrac : x ^ 3 / (x ^ 3 + p.Kp ^ 3) < y ^ 3 / (y ^ 3 + p.Kp ^ 3) := by
    rw [div_lt_div_iff₀ hdx hdy]
    nlinarith
  have hsub : x ^ 3 / (x ^ 3 + p.Kp ^ 3) - naPumpEqFrac p <
      y ^ 3 / (y ^ 3 + p.Kp ^ 3) - naPumpEqFrac p := by linarith
  exact mul_lt_mul_of_pos_left hsub p.Rpump_pos

private lemma naEqOfRate_cube (p : NaHomeostasisParams) {q : ℝ}
    (hq0 : 0 ≤ q) (hr1 : naTargetFrac p q < 1) :
    0 < naEqOfRate p q ∧
    (naEqOfRate p q) ^ 3 = p.Kp ^ 3 * (naTargetFrac p q / (1 - naTargetFrac p q)) ∧
    naPump p (naEqOfRate p q) = p.alphaNa * q := by
  have hpeq := naPumpEqFrac_bounds p
  have hr0 : 0 < naTargetFrac p q := by
    unfold naTargetFrac
    have : 0 ≤ p.alphaNa * q / p.Rpump := by
      have := p.alphaNa_pos; have := p.Rpump_pos; positivity
    linarith
  have hratio_pos : 0 < naTargetFrac p q / (1 - naTargetFrac p q) :=
    div_pos hr0 (sub_pos.mpr hr1)
  have hna_pos : 0 < naEqOfRate p q := by
    unfold naEqOfRate
    exact mul_pos p.Kp_pos (Real.rpow_pos_of_pos hratio_pos _)
  have hcube : (naEqOfRate p q) ^ 3 = p.Kp ^ 3 * (naTargetFrac p q / (1 - naTargetFrac p q)) := by
    unfold naEqOfRate
    rw [mul_pow, ← Real.rpow_natCast ((naTargetFrac p q / (1 - naTargetFrac p q)) ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul (le_of_lt hratio_pos)]
    norm_num
  refine ⟨hna_pos, hcube, ?_⟩
  unfold naPump
  rw [hcube]
  have hKp3_ne : p.Kp ^ 3 ≠ 0 := ne_of_gt (pow_pos p.Kp_pos 3)
  have h1mr_ne : 1 - naTargetFrac p q ≠ 0 := ne_of_gt (sub_pos.mpr hr1)
  have hfrac :
      p.Kp ^ 3 * (naTargetFrac p q / (1 - naTargetFrac p q)) /
          (p.Kp ^ 3 * (naTargetFrac p q / (1 - naTargetFrac p q)) + p.Kp ^ 3) =
        naTargetFrac p q := by
    have hden_ne : p.Kp ^ 3 * (naTargetFrac p q / (1 - naTargetFrac p q)) + p.Kp ^ 3 ≠ 0 := by
      have h1 : 0 < p.Kp ^ 3 := pow_pos p.Kp_pos 3
      positivity
    field_simp [ne_of_gt p.Kp_pos, hKp3_ne, h1mr_ne, hden_ne]
    ring
  rw [hfrac]
  unfold naTargetFrac
  have hRp_ne : p.Rpump ≠ 0 := ne_of_gt p.Rpump_pos
  field_simp [hRp_ne]
  ring

private lemma wNaReg_strictMonoOn : StrictMonoOn wNaReg (Set.Ici 0) := by
  intro x hx y hy hxy
  unfold wNaReg wNaMax wNaHalf wNaHill
  have hxh : 0 ≤ x ^ ((7 : ℝ) / 2) := Real.rpow_nonneg hx _
  have hxyh : x ^ ((7 : ℝ) / 2) < y ^ ((7 : ℝ) / 2) :=
    Real.rpow_lt_rpow hx hxy (by norm_num)
  have hhalf : 0 < ((387 : ℝ) / 10) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hdx : 0 < x ^ ((7 : ℝ) / 2) + ((387 : ℝ) / 10) ^ ((7 : ℝ) / 2) := by linarith
  have hdy : 0 < y ^ ((7 : ℝ) / 2) + ((387 : ℝ) / 10) ^ ((7 : ℝ) / 2) := by linarith
  rw [div_lt_div_iff₀ hdx hdy]
  nlinarith

private lemma wNaReg_lt_of_pow7 {na c : ℝ} (hna : 0 ≤ na) (hc0 : 0 < c) (hc1 : c < wNaMax)
    (hpow : (na / wNaHalf) ^ 7 < (c / (wNaMax - c)) ^ 2) :
    wNaReg na < c := by
  unfold wNaReg
  have hhalf_pos : 0 < wNaHalf := by unfold wNaHalf; norm_num
  have hhalf_pow : 0 < wNaHalf ^ wNaHill := Real.rpow_pos_of_pos hhalf_pos _
  have hna_pow : 0 ≤ na ^ wNaHill := Real.rpow_nonneg hna _
  have hden : 0 < na ^ wNaHill + wNaHalf ^ wNaHill := by linarith
  rw [div_lt_iff₀ hden]
  have hratio_sq : (na ^ wNaHill / wNaHalf ^ wNaHill) ^ 2 = (na / wNaHalf) ^ 7 := by
    rw [← Real.div_rpow hna (le_of_lt hhalf_pos) wNaHill]
    have hnn : 0 ≤ na / wNaHalf := div_nonneg hna (le_of_lt hhalf_pos)
    rw [← Real.rpow_natCast ((na / wNaHalf) ^ wNaHill) 2, ← Real.rpow_mul hnn]
    unfold wNaHill
    norm_num
  have hratio_lt : na ^ wNaHill / wNaHalf ^ wNaHill < c / (wNaMax - c) := by
    have hnn1 : 0 ≤ na ^ wNaHill / wNaHalf ^ wNaHill := div_nonneg hna_pow (le_of_lt hhalf_pow)
    have hpos2 : 0 < c / (wNaMax - c) := div_pos hc0 (sub_pos.mpr hc1)
    nlinarith
  have hmul : na ^ wNaHill * (wNaMax - c) < c * wNaHalf ^ wNaHill := by
    have := (div_lt_div_iff₀ hhalf_pow (sub_pos.mpr hc1)).mp hratio_lt
    linarith
  linarith

private lemma wNaReg_gt_of_pow7 {na c : ℝ} (hna : 0 ≤ na) (hc0 : 0 < c) (hc1 : c < wNaMax)
    (hpow : (c / (wNaMax - c)) ^ 2 < (na / wNaHalf) ^ 7) :
    c < wNaReg na := by
  unfold wNaReg
  have hhalf_pos : 0 < wNaHalf := by unfold wNaHalf; norm_num
  have hhalf_pow : 0 < wNaHalf ^ wNaHill := Real.rpow_pos_of_pos hhalf_pos _
  have hna_pow : 0 ≤ na ^ wNaHill := Real.rpow_nonneg hna _
  have hden : 0 < na ^ wNaHill + wNaHalf ^ wNaHill := by linarith
  rw [lt_div_iff₀ hden]
  have hratio_sq : (na ^ wNaHill / wNaHalf ^ wNaHill) ^ 2 = (na / wNaHalf) ^ 7 := by
    rw [← Real.div_rpow hna (le_of_lt hhalf_pos) wNaHill]
    have hnn : 0 ≤ na / wNaHalf := div_nonneg hna (le_of_lt hhalf_pos)
    rw [← Real.rpow_natCast ((na / wNaHalf) ^ wNaHill) 2, ← Real.rpow_mul hnn]
    unfold wNaHill
    norm_num
  have hratio_gt : c / (wNaMax - c) < na ^ wNaHill / wNaHalf ^ wNaHill := by
    have hnn1 : 0 ≤ na ^ wNaHill / wNaHalf ^ wNaHill := div_nonneg hna_pow (le_of_lt hhalf_pow)
    have hpos2 : 0 < c / (wNaMax - c) := div_pos hc0 (sub_pos.mpr hc1)
    nlinarith
  have hmul : c * wNaHalf ^ wNaHill < na ^ wNaHill * (wNaMax - c) := by
    have := (div_lt_div_iff₀ (sub_pos.mpr hc1) hhalf_pow).mp hratio_gt
    linarith
  linarith

private lemma hasDerivAt_inhSteadyResidual (p : CorticalColumnParams) (qe Vi : ℝ) :
    HasDerivAt (inhSteadyResidual p qe) (inhSteadyResidualDeriv p qe Vi) Vi := by
  unfold inhSteadyResidual inhMembraneRHS
  have h1 : HasDerivAt (fun v : ℝ => -p.gL * (v - p.EL_i)) (-p.gL * (1 - 0)) Vi :=
    ((hasDerivAt_id Vi).sub (hasDerivAt_const Vi p.EL_i)).const_mul (-p.gL)
  have h2 : HasDerivAt (fun v : ℝ => p.N_ei * qe * (v - p.E_AMPA)) (p.N_ei * qe * (1 - 0)) Vi :=
    ((hasDerivAt_id Vi).sub (hasDerivAt_const Vi p.E_AMPA)).const_mul (p.N_ei * qe)
  have h3a : HasDerivAt (fun v : ℝ => p.N_ii * corticalQ p.inhSig v)
      (p.N_ii * corticalQDeriv p.inhSig Vi) Vi :=
    (hasDerivAt_corticalQ p.inhSig Vi).const_mul p.N_ii
  have h3b : HasDerivAt (fun v : ℝ => v - p.E_GABA) (1 - 0) Vi :=
    (hasDerivAt_id Vi).sub (hasDerivAt_const Vi p.E_GABA)
  have h3 := h3a.mul h3b
  have htot := (h1.sub h2).sub h3
  refine htot.congr_deriv ?_
  unfold inhSteadyResidualDeriv
  ring

private lemma inhSteadyResidual_strictAntiOn (p : CorticalColumnParams) {qe : ℝ} (hqe : 0 ≤ qe) :
    StrictAntiOn (inhSteadyResidual p qe) (Set.Ici p.E_GABA) := by
  intro v1 hv1 v2 hv2 hlt
  have hcont : ContinuousOn (inhSteadyResidual p qe) (Set.Icc v1 v2) := fun x _ =>
    (hasDerivAt_inhSteadyResidual p qe x).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo v1 v2,
      HasDerivAt (inhSteadyResidual p qe) (inhSteadyResidualDeriv p qe x) x :=
    fun x _ => hasDerivAt_inhSteadyResidual p qe x
  obtain ⟨c, hc_mem, hc⟩ :=
    exists_hasDerivAt_eq_slope (inhSteadyResidual p qe) (inhSteadyResidualDeriv p qe) hlt hcont hdiff
  have hsub : inhSteadyResidual p qe v2 - inhSteadyResidual p qe v1 =
      inhSteadyResidualDeriv p qe c * (v2 - v1) := by
    have hne : v2 - v1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
    field_simp [hne] at hc
    linarith
  have hd_neg : inhSteadyResidualDeriv p qe c < 0 := by
    unfold inhSteadyResidualDeriv
    have h1 := p.gL_pos
    have h2 : 0 ≤ p.N_ei * qe := mul_nonneg (le_of_lt p.N_ei_pos) hqe
    have h3 : 0 < p.N_ii * corticalQ p.inhSig c :=
      mul_pos p.N_ii_pos (corticalQ_bounds p.inhSig c).1
    have hc_ge : p.E_GABA ≤ c := le_trans hv1 (le_of_lt hc_mem.1)
    have h4 : 0 ≤ p.N_ii * corticalQDeriv p.inhSig c * (c - p.E_GABA) := by
      have := p.N_ii_pos
      have := corticalQDeriv_pos p.inhSig c
      have : 0 ≤ c - p.E_GABA := sub_nonneg.mpr hc_ge
      positivity
    linarith
  have hpos : 0 < v2 - v1 := sub_pos.mpr hlt
  have hprod : inhSteadyResidualDeriv p qe c * (v2 - v1) < 0 := mul_neg_of_neg_of_pos hd_neg hpos
  linarith

private lemma inhSteadyResidual_exists_unique (p : CorticalColumnParams) {qe : ℝ} (hqe : 0 ≤ qe) :
    ∃! Vi : ℝ, Vi ∈ Set.Icc p.E_GABA p.E_AMPA ∧ inhSteadyResidual p qe Vi = 0 := by
  have hord := p.rev_order_i
  have hlo_pos : 0 < inhSteadyResidual p qe p.E_GABA := by
    unfold inhSteadyResidual inhMembraneRHS
    have h1 : 0 < p.gL * (p.EL_i - p.E_GABA) := mul_pos p.gL_pos (sub_pos.mpr hord.1)
    have h2 : 0 ≤ p.N_ei * qe * (p.E_AMPA - p.E_GABA) :=
      mul_nonneg (mul_nonneg (le_of_lt p.N_ei_pos) hqe)
        (sub_nonneg.mpr (le_of_lt (lt_trans hord.1 hord.2)))
    nlinarith
  have hhi_neg : inhSteadyResidual p qe p.E_AMPA < 0 := by
    unfold inhSteadyResidual inhMembraneRHS
    have h1 : 0 < p.gL * (p.E_AMPA - p.EL_i) := mul_pos p.gL_pos (sub_pos.mpr hord.2)
    have h2 : 0 < p.N_ii * corticalQ p.inhSig p.E_AMPA * (p.E_AMPA - p.E_GABA) := by
      have := p.N_ii_pos
      have := (corticalQ_bounds p.inhSig p.E_AMPA).1
      have : 0 < p.E_AMPA - p.E_GABA := by linarith
      positivity
    nlinarith
  have hcont : ContinuousOn (inhSteadyResidual p qe) (Set.Icc p.E_GABA p.E_AMPA) := fun x _ =>
    (hasDerivAt_inhSteadyResidual p qe x).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (inhSteadyResidual p qe p.E_AMPA)
      (inhSteadyResidual p qe p.E_GABA) := ⟨le_of_lt hhi_neg, le_of_lt hlo_pos⟩
  obtain ⟨Vi, hVi_mem, hVi_eq⟩ :=
    intermediate_value_Icc' (le_of_lt (lt_trans hord.1 hord.2)) hcont hzero_mem
  refine ⟨Vi, ⟨hVi_mem, hVi_eq⟩, ?_⟩
  rintro V' ⟨hV'_mem, hV'_eq⟩
  by_contra hne
  have hanti := inhSteadyResidual_strictAntiOn p hqe
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hanti hV'_mem.1 hVi_mem.1 hlt; linarith
  · have := hanti hVi_mem.1 hV'_mem.1 hgt; linarith

private lemma inhSteadyResidual_root_mem_Ioo (p : CorticalColumnParams) {qe Vi : ℝ}
    (hqe : 0 ≤ qe) (hmem : Vi ∈ Set.Icc p.E_GABA p.E_AMPA) (h0 : inhSteadyResidual p qe Vi = 0) :
    p.E_GABA < Vi ∧ Vi < p.E_AMPA := by
  have hord := p.rev_order_i
  constructor
  · by_contra hle
    have heq : Vi = p.E_GABA := le_antisymm (not_lt.mp hle) hmem.1
    rw [heq] at h0
    unfold inhSteadyResidual inhMembraneRHS at h0
    have h1 : 0 < p.gL * (p.EL_i - p.E_GABA) := mul_pos p.gL_pos (sub_pos.mpr hord.1)
    have h2 : 0 ≤ p.N_ei * qe * (p.E_AMPA - p.E_GABA) :=
      mul_nonneg (mul_nonneg (le_of_lt p.N_ei_pos) hqe)
        (sub_nonneg.mpr (le_of_lt (lt_trans hord.1 hord.2)))
    linarith
  · by_contra hge
    have heq : Vi = p.E_AMPA := le_antisymm hmem.2 (not_lt.mp hge)
    rw [heq] at h0
    unfold inhSteadyResidual inhMembraneRHS at h0
    have h1 : 0 < p.gL * (p.E_AMPA - p.EL_i) := mul_pos p.gL_pos (sub_pos.mpr hord.2)
    have h2 : 0 < p.N_ii * corticalQ p.inhSig p.E_AMPA * (p.E_AMPA - p.E_GABA) := by
      have := p.N_ii_pos
      have := (corticalQ_bounds p.inhSig p.E_AMPA).1
      have : 0 < p.E_AMPA - p.E_GABA := by linarith
      positivity
    linarith

/-- The unique inhibitory steady-state voltage `V_i^*(q_e)` in `(E_GABA, E_AMPA)` for `q_e >= 0`. -/
private def inhRoot (p : CorticalColumnParams) (qe : ℝ) : ℝ :=
  if h : 0 ≤ qe then Classical.choose (inhSteadyResidual_exists_unique p h) else p.EL_i

private lemma inhRoot_spec (p : CorticalColumnParams) {qe : ℝ} (hqe : 0 ≤ qe) :
    inhRoot p qe ∈ Set.Icc p.E_GABA p.E_AMPA ∧
    p.E_GABA < inhRoot p qe ∧ inhRoot p qe < p.E_AMPA ∧
    inhSteadyResidual p qe (inhRoot p qe) = 0 := by
  have hspec := (Classical.choose_spec (inhSteadyResidual_exists_unique p hqe)).1
  have hdef : inhRoot p qe = Classical.choose (inhSteadyResidual_exists_unique p hqe) :=
    dif_pos hqe
  rw [hdef]
  have hioo := inhSteadyResidual_root_mem_Ioo p hqe hspec.1 hspec.2
  exact ⟨hspec.1, hioo.1, hioo.2, hspec.2⟩

private lemma inhRoot_eq_of_zero (p : CorticalColumnParams) {qe Vi : ℝ}
    (hqe : 0 ≤ qe) (hmem : Vi ∈ Set.Icc p.E_GABA p.E_AMPA) (h0 : inhSteadyResidual p qe Vi = 0) :
    Vi = inhRoot p qe := by
  have huniq := (Classical.choose_spec (inhSteadyResidual_exists_unique p hqe)).2
  have hdef : inhRoot p qe = Classical.choose (inhSteadyResidual_exists_unique p hqe) :=
    dif_pos hqe
  rw [hdef]
  exact huniq Vi ⟨hmem, h0⟩

private lemma inhRoot_gt_of_res_pos (p : CorticalColumnParams) {qe v : ℝ}
    (hqe : 0 ≤ qe) (hv_ge : p.E_GABA ≤ v) (hpos : 0 < inhSteadyResidual p qe v) :
    v < inhRoot p qe := by
  have hspec := inhRoot_spec p hqe
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [← heq] at hpos; linarith [hspec.2.2.2]
  · have hanti := inhSteadyResidual_strictAntiOn p hqe hspec.1.1 hv_ge hlt
    linarith [hspec.2.2.2]

private lemma inhRoot_lt_of_res_neg (p : CorticalColumnParams) {qe v : ℝ}
    (hqe : 0 ≤ qe) (hv_ge : p.E_GABA ≤ v) (hneg : inhSteadyResidual p qe v < 0) :
    inhRoot p qe < v := by
  have hspec := inhRoot_spec p hqe
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq] at hneg; linarith [hspec.2.2.2]
  · have hanti := inhSteadyResidual_strictAntiOn p hqe hv_ge hspec.1.1 hlt
    linarith [hspec.2.2.2]

private lemma inhRoot_strictMonoOn (p : CorticalColumnParams) :
    StrictMonoOn (inhRoot p) (Set.Ici 0) := by
  intro q1 hq1 q2 hq2 hlt
  have hs1 := inhRoot_spec p hq1
  have hpos : 0 < inhSteadyResidual p q2 (inhRoot p q1) := by
    have hdiff : inhSteadyResidual p q2 (inhRoot p q1) - inhSteadyResidual p q1 (inhRoot p q1) =
        p.N_ei * (q2 - q1) * (p.E_AMPA - inhRoot p q1) := by
      unfold inhSteadyResidual inhMembraneRHS; ring
    have h1 : 0 < p.N_ei * (q2 - q1) * (p.E_AMPA - inhRoot p q1) := by
      have := p.N_ei_pos
      have : 0 < q2 - q1 := sub_pos.mpr hlt
      have : 0 < p.E_AMPA - inhRoot p q1 := sub_pos.mpr hs1.2.2.1
      positivity
    linarith [hs1.2.2.2]
  exact inhRoot_gt_of_res_pos p hq2 hs1.1.1 hpos

private lemma continuousOn_inhRoot (p : CorticalColumnParams) :
    ContinuousOn (inhRoot p) (Set.Ioi 0) := by
  intro q hq
  have hq0 : 0 ≤ q := le_of_lt hq
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hs := inhRoot_spec p hq0
  set v_lo := max p.E_GABA (inhRoot p q - ε / 2)
  set v_hi := min p.E_AMPA (inhRoot p q + ε / 2)
  have hvlo_lt : v_lo < inhRoot p q := max_lt hs.2.1 (by linarith)
  have hvhi_gt : inhRoot p q < v_hi := lt_min hs.2.2.1 (by linarith)
  have hvlo_ge : p.E_GABA ≤ v_lo := le_max_left _ _
  have hvhi_ge : p.E_GABA ≤ v_hi := le_trans hs.1.1 (le_of_lt hvhi_gt)
  have hanti := inhSteadyResidual_strictAntiOn p hq0
  have hres_lo : 0 < inhSteadyResidual p q v_lo := by
    have := hanti hvlo_ge hs.1.1 hvlo_lt; linarith [hs.2.2.2]
  have hres_hi : inhSteadyResidual p q v_hi < 0 := by
    have := hanti hs.1.1 hvhi_ge hvhi_gt; linarith [hs.2.2.2]
  have hcont_lo : Continuous (fun q' : ℝ => inhSteadyResidual p q' v_lo) := by
    unfold inhSteadyResidual inhMembraneRHS; fun_prop
  have hcont_hi : Continuous (fun q' : ℝ => inhSteadyResidual p q' v_hi) := by
    unfold inhSteadyResidual inhMembraneRHS; fun_prop
  obtain ⟨δ1, hδ1, hball1⟩ := Metric.continuousAt_iff.mp hcont_lo.continuousAt
    (inhSteadyResidual p q v_lo) hres_lo
  obtain ⟨δ2, hδ2, hball2⟩ := Metric.continuousAt_iff.mp hcont_hi.continuousAt
    (-inhSteadyResidual p q v_hi) (by linarith)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro q' hq' hdist
  have hq'0 : 0 ≤ q' := le_of_lt hq'
  have hd1 : dist q' q < δ1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2 : dist q' q < δ2 := lt_of_lt_of_le hdist (min_le_right _ _)
  have h1 := hball1 hd1
  have h2 := hball2 hd2
  rw [Real.dist_eq] at h1 h2
  have hpos' : 0 < inhSteadyResidual p q' v_lo := by linarith [(abs_lt.mp h1).1]
  have hneg' : inhSteadyResidual p q' v_hi < 0 := by linarith [(abs_lt.mp h2).2]
  have hgt' : v_lo < inhRoot p q' := inhRoot_gt_of_res_pos p hq'0 hvlo_ge hpos'
  have hlt' : inhRoot p q' < v_hi := inhRoot_lt_of_res_neg p hq'0 hvhi_ge hneg'
  rw [Real.dist_eq, abs_lt]
  have hlo_bound : inhRoot p q - ε / 2 ≤ v_lo := le_max_right _ _
  have hhi_bound : v_hi ≤ inhRoot p q + ε / 2 := min_le_right _ _
  constructor <;> linarith

/-- Helper: lower bound on `exp ((m + 1) + r)` using `e > 2.7182818283` and 5-term Taylor sum for `r >= 0`. -/
private lemma exp_gt_decomp (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : 0 ≤ r) :
    ((27182818283 : ℝ) / 10000000000) ^ k *
      (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24) < Real.exp ((k : ℝ) + r) := by
  rw [Real.exp_add]
  have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul]; simp
  rw [hexpk]
  have he_lo : (27182818283 : ℝ) / 10000000000 < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hsum : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 ≤ Real.exp r := by
    have h := Real.sum_le_exp_of_nonneg hr 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hsum_pos : 0 < 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 := by positivity
  have hpow : ((27182818283 : ℝ) / 10000000000) ^ k < (Real.exp 1) ^ k :=
    pow_lt_pow_left₀ he_lo (by norm_num) (Nat.ne_of_gt hk)
  have hpow_pos : 0 < (Real.exp 1) ^ k := pow_pos (Real.exp_pos 1) _
  have h1 := mul_lt_mul_of_pos_right hpow hsum_pos
  have h2 := mul_le_mul_of_nonneg_left hsum (le_of_lt hpow_pos)
  linarith

/-- Helper: upper bound on `exp (k + r)` (`k > 0`) using `e < 2.7182818286` and `Real.exp_bound`. -/
private lemma exp_lt_decomp (k : ℕ) (hk : 0 < k) {r : ℝ} (hr : |r| ≤ 1) :
    Real.exp ((k : ℝ) + r) <
      ((27182818286 : ℝ) / 10000000000) ^ k *
        (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + |r| ^ 5 / 100) := by
  rw [Real.exp_add]
  have hexpk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul]; simp
  rw [hexpk]
  have he_hi : Real.exp 1 < (27182818286 : ℝ) / 10000000000 := by
    have := Real.exp_one_lt_d9; linarith
  have hb := Real.exp_bound hr (n := 5) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at hb
  have hr_ub : Real.exp r ≤ 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + |r| ^ 5 / 100 := by
    have h2 := (abs_le.mp hb).2
    linarith
  have hsum_pos : 0 < 1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24 + |r| ^ 5 / 100 :=
    lt_of_lt_of_le (Real.exp_pos r) hr_ub
  have hpow : (Real.exp 1) ^ k < ((27182818286 : ℝ) / 10000000000) ^ k :=
    pow_lt_pow_left₀ he_hi (le_of_lt (Real.exp_pos 1)) (Nat.ne_of_gt hk)
  have h1 := mul_le_mul_of_nonneg_left hr_ub (le_of_lt (pow_pos (Real.exp_pos 1) k))
  have h2 := mul_lt_mul_of_pos_right hpow hsum_pos
  linarith

/-! ### Theorem Suite 1: Synaptic Alpha-Kernel Operator, Lyapunov Energy, Membrane Trapping & Erratum 1 -/

/-- **Suite 1 (`Eqs. 2-4`; `Text S1`, `Table S1`)**:
    Proves all exact analytical properties of the synaptic alpha-function operator, quadratic
    Lyapunov stability, passive conductance-based membrane voltage trapping and hyperpolarizing
    `g_KNa` shift, plus **Verbatim Erratum 1** (refuting main text p. 2's claim that `s_mk` is a
    "fraction of open channels" and proving `Table S1`'s 30-fold leak-conductance / membrane
    time-constant inconsistency `C_m / g_L = 1 ms != 30 ms = tau_e`). -/
theorem solution_synaptic_alpha_kernel_lyapunov_and_erratum1 :
    (∀ γ t : ℝ,
      HasDerivAt (alphaKernel γ) (alphaKernelDeriv γ t) t ∧
      HasDerivAt (alphaKernelDeriv γ) (alphaKernelDeriv2 γ t) t ∧
      alphaKernel γ 0 = 0 ∧
      alphaKernelDeriv γ 0 = γ ^ 2 ∧
      alphaOpHom γ (alphaKernel γ t) (alphaKernelDeriv γ t) (alphaKernelDeriv2 γ t) = 0) ∧
    (∀ γ lam : ℝ, alphaCharPoly γ lam = (lam + γ) ^ 2 ∧ (alphaCharPoly γ lam = 0 ↔ lam = -γ)) ∧
    (∀ γ t : ℝ, 0 < γ → 0 ≤ t →
      0 ≤ alphaKernel γ t ∧
      alphaKernel γ (alphaPeakTime γ) = γ / Real.exp 1 ∧
      alphaKernel γ t ≤ γ / Real.exp 1 ∧
      (t ≠ alphaPeakTime γ → alphaKernel γ t < γ / Real.exp 1)) ∧
    (∀ γ N Q phi s : ℝ, 0 < γ →
      (γ ^ 2 * (N * Q + phi - s) - 2 * γ * 0 = 0 ↔ s = N * Q + phi)) ∧
    (∀ γ ω1 ω2 : ℝ, 0 < γ →
      alphaTransferMagSq γ 0 = 1 ∧
      alphaTransferMagSq γ γ = (1 : ℝ) / 4 ∧
      (|ω1| < |ω2| → alphaTransferMagSq γ ω2 < alphaTransferMagSq γ ω1)) ∧
    (∀ γ s u : ℝ, 0 < γ →
      0 ≤ alphaLyapunov γ s u ∧
      (alphaLyapunov γ s u = 0 ↔ s = 0 ∧ u = 0) ∧
      alphaLyapunovDeriv γ s u = -γ * (γ ^ 2 * s ^ 2 + u ^ 2) ∧
      alphaLyapunovDeriv γ s u ≤ -(γ / 2) * alphaLyapunov γ s u) ∧
    (∀ gL EL EAMPA EGABA EK τe Cm gKNa w see sie Ve : ℝ,
      0 < gL → 0 < τe → 0 < Cm → 0 ≤ gKNa → 0 ≤ w → 0 ≤ see → 0 ≤ sie →
      EK ≤ EGABA → EGABA ≤ EL → EL ≤ EAMPA →
      0 < excTotalConductance gL τe Cm gKNa w see sie ∧
      excMembraneRHS gL EL EAMPA EGABA EK τe Cm gKNa w see sie Ve =
        -excTotalConductance gL τe Cm gKNa w see sie *
          (Ve - excNullclineVoltage gL EL EAMPA EGABA EK τe Cm gKNa w see sie) ∧
      EK ≤ excNullclineVoltage gL EL EAMPA EGABA EK τe Cm gKNa w see sie ∧
      excNullclineVoltage gL EL EAMPA EGABA EK τe Cm gKNa w see sie ≤ EAMPA ∧
      (Ve < EK → 0 < excMembraneRHS gL EL EAMPA EGABA EK τe Cm gKNa w see sie Ve) ∧
      (EAMPA < Ve → excMembraneRHS gL EL EAMPA EGABA EK τe Cm gKNa w see sie Ve < 0)) ∧
    (∀ gL EL EAMPA EGABA EK τe Cm g1 g2 w see sie : ℝ,
      0 < gL → 0 < τe → 0 < Cm → 0 ≤ g1 → g1 < g2 → 0 < w → 0 ≤ see → 0 ≤ sie →
      EK < EGABA → EGABA ≤ EL → EL ≤ EAMPA →
      excNullclineVoltage gL EL EAMPA EGABA EK τe Cm g2 w see sie <
        excNullclineVoltage gL EL EAMPA EGABA EK τe Cm g1 w see sie) ∧
    -- Verbatim Erratum 1b: steady-state s_mk strictly exceeds 1 at firing threshold & saturation
    (1 < witnessTableS1.N_ee * (witnessTableS1.Qmax_e / 2) ∧
      1 < witnessTableS1.N_ie * (witnessTableS1.Qmax_i / 2) ∧
      1 < witnessTableS1.N_ei * (witnessTableS1.Qmax_e / 2) ∧
      1 < witnessTextS2.N_ei * (witnessTextS2.Qmax_e / 2) ∧
      1 < witnessTableS1.N_ii * (witnessTableS1.Qmax_i / 2) ∧
      witnessTableS1.N_ee * witnessTableS1.Qmax_e = (18 : ℝ) / 5 ∧
      witnessTableS1.N_ie * witnessTableS1.Qmax_i = (27 : ℝ) / 5) ∧
    -- Verbatim Erratum 1c: 30-fold leak conductance / membrane time-constant inconsistency
    (witnessTableS1.Cm / witnessTableS1.gL = 1 ∧
      witnessTableS1.Cm / witnessTableS1.gL ≠ witnessTableS1.tau_e ∧
      witnessTableS1.tau_e / (witnessTableS1.Cm / witnessTableS1.gL) = 30 ∧
      witnessTableS1.Cm / witnessTableS1.tau_e = (1 : ℝ) / 30) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ t
    refine ⟨hasDerivAt_alphaKernel γ t, hasDerivAt_alphaKernelDeriv γ t, ?_, ?_, ?_⟩
    · simp [alphaKernel]
    · simp [alphaKernelDeriv]
    · unfold alphaOpHom alphaKernel alphaKernelDeriv alphaKernelDeriv2
      ring
  · intro γ lam
    constructor
    · unfold alphaCharPoly; ring
    · unfold alphaCharPoly
      have hfac : lam ^ 2 + 2 * γ * lam + γ ^ 2 = (lam + γ) ^ 2 := by ring
      rw [hfac, sq_eq_zero_iff]
      constructor <;> intro h <;> linarith
  · intro γ t hγ ht
    have hexp_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
    have hpeak : alphaKernel γ (alphaPeakTime γ) = γ / Real.exp 1 := by
      unfold alphaKernel alphaPeakTime
      have hne : γ ≠ 0 := ne_of_gt hγ
      have h1 : -γ * (1 / γ) = -1 := by field_simp [hne]
      rw [h1, Real.exp_neg]
      field_simp [hne]
    refine ⟨?_, hpeak, ?_, ?_⟩
    · unfold alphaKernel; positivity
    · unfold alphaKernel
      have hle : γ * t ≤ Real.exp (γ * t - 1) := by
        have := Real.add_one_le_exp (γ * t - 1); linarith
      have hmul : γ * t * Real.exp (-γ * t) ≤ Real.exp (-1) := by
        have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hexp_pos)
        rw [← Real.exp_add] at h1
        have h2 : γ * t - 1 + -γ * t = -1 := by ring
        rw [h2] at h1
        exact h1
      rw [Real.exp_neg] at hmul
      calc
        γ ^ 2 * t * Real.exp (-γ * t) = γ * (γ * t * Real.exp (-γ * t)) := by ring
        _ ≤ γ * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left hmul (le_of_lt hγ)
        _ = γ / Real.exp 1 := by rw [div_eq_mul_inv]
    · intro hne
      unfold alphaKernel
      have hne1 : γ * t - 1 ≠ 0 := by
        intro h0
        apply hne
        unfold alphaPeakTime
        have hγne : γ ≠ 0 := ne_of_gt hγ
        field_simp [hγne]
        linarith
      have hlt : γ * t < Real.exp (γ * t - 1) := by
        have := Real.add_one_lt_exp hne1; linarith
      have hmul : γ * t * Real.exp (-γ * t) < Real.exp (-1) := by
        have h1 := mul_lt_mul_of_pos_right hlt hexp_pos
        rw [← Real.exp_add] at h1
        have h2 : γ * t - 1 + -γ * t = -1 := by ring
        rw [h2] at h1
        exact h1
      rw [Real.exp_neg] at hmul
      calc
        γ ^ 2 * t * Real.exp (-γ * t) = γ * (γ * t * Real.exp (-γ * t)) := by ring
        _ < γ * (Real.exp 1)⁻¹ := mul_lt_mul_of_pos_left hmul hγ
        _ = γ / Real.exp 1 := by rw [div_eq_mul_inv]
  · intro γ N Q phi s hγ
    have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hγ)
    constructor <;> intro h
    · simp only [mul_zero, sub_zero] at h
      rcases mul_eq_zero.mp h with h1 | h2
      · exact absurd h1 hγ2
      · linarith
    · rw [h]; ring
  · intro γ ω1 ω2 hγ
    have hne : γ ≠ 0 := ne_of_gt hγ
    refine ⟨?_, ?_, ?_⟩
    · unfold alphaTransferMagSq; field_simp [hne]; ring
    · unfold alphaTransferMagSq; field_simp [hne]; ring
    · intro hlt
      unfold alphaTransferMagSq
      have hnum : 0 < γ ^ 4 := pow_pos hγ 4
      have hsq : ω1 ^ 2 < ω2 ^ 2 := by
        nlinarith [sq_abs ω1, sq_abs ω2, abs_nonneg ω1, abs_nonneg ω2]
      have hd1 : 0 < (γ ^ 2 + ω1 ^ 2) ^ 2 := by positivity
      have hd2 : (γ ^ 2 + ω1 ^ 2) ^ 2 < (γ ^ 2 + ω2 ^ 2) ^ 2 := by nlinarith
      exact div_lt_div_of_pos_left hnum hd1 hd2
  · intro γ s u hγ
    have hV : alphaLyapunov γ s u = ((1 : ℝ) / 2) * (γ * s + u) ^ 2 + γ ^ 2 * s ^ 2 := by
      unfold alphaLyapunov; ring
    have hdV : alphaLyapunovDeriv γ s u = -γ * (γ ^ 2 * s ^ 2 + u ^ 2) := by
      unfold alphaLyapunovDeriv; ring
    refine ⟨?_, ?_, hdV, ?_⟩
    · rw [hV]; positivity
    · rw [hV]
      constructor
      · intro h0
        have hsq1 : 0 ≤ (γ * s + u) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ γ ^ 2 * s ^ 2 := by positivity
        have hgs0 : γ ^ 2 * s ^ 2 = 0 := by nlinarith
        have hs : s = 0 := by
          have : (γ * s) ^ 2 = 0 := by linarith
          rcases mul_eq_zero.mp (sq_eq_zero_iff.mp this) with h1 | h2
          · linarith
          · exact h2
        have hu : u = 0 := by
          rw [hs] at h0
          have hu2 : u ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp hu2
        exact ⟨hs, hu⟩
      · rintro ⟨rfl, rfl⟩; ring
    · rw [hdV]
      unfold alphaLyapunov
      have hsq : 0 ≤ (γ * s - u) ^ 2 := sq_nonneg _
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg _
      nlinarith
  · intro gL EL EAMPA EGABA EK τe Cm gKNa w see sie Ve hgL hτ hCm hgK hw hsee hsie h1 h2 h3
    have hG : 0 < excTotalConductance gL τe Cm gKNa w see sie := by
      unfold excTotalConductance
      have hterm : 0 ≤ τe / Cm * gKNa * w := by positivity
      linarith
    have hGne : excTotalConductance gL τe Cm gKNa w see sie ≠ 0 := ne_of_gt hG
    have hfac : excMembraneRHS gL EL EAMPA EGABA EK τe Cm gKNa w see sie Ve =
        -excTotalConductance gL τe Cm gKNa w see sie *
          (Ve - excNullclineVoltage gL EL EAMPA EGABA EK τe Cm gKNa w see sie) := by
      unfold excMembraneRHS excNullclineVoltage excTotalConductance at *
      field_simp [hGne]
      ring
    have hlo : EK ≤ excNullclineVoltage gL EL EAMPA EGABA EK τe Cm gKNa w see sie := by
      unfold excNullclineVoltage
      rw [le_div_iff₀ hG]
      unfold excTotalConductance
      nlinarith
    have hhi : excNullclineVoltage gL EL EAMPA EGABA EK τe Cm gKNa w see sie ≤ EAMPA := by
      unfold excNullclineVoltage
      rw [div_le_iff₀ hG]
      unfold excTotalConductance
      have hterm : 0 ≤ τe / Cm * gKNa * w := by positivity
      nlinarith
    refine ⟨hG, hfac, hlo, hhi, ?_, ?_⟩
    · intro hlt; rw [hfac]; nlinarith
    · intro hgt; rw [hfac]; nlinarith
  · intro gL EL EAMPA EGABA EK τe Cm g1 g2 w see sie hgL hτ hCm hg1 hlt hw hsee hsie h1 h2 h3
    unfold excNullclineVoltage
    have hg2 : 0 ≤ g2 := le_of_lt (lt_of_le_of_lt hg1 hlt)
    have hG1 : 0 < excTotalConductance gL τe Cm g1 w see sie := by
      unfold excTotalConductance
      have ht : 0 ≤ τe / Cm * g1 * w := by positivity
      linarith
    have hG2 : 0 < excTotalConductance gL τe Cm g2 w see sie := by
      unfold excTotalConductance
      have ht : 0 ≤ τe / Cm * g2 * w := by positivity
      linarith
    rw [div_lt_div_iff₀ hG2 hG1]
    unfold excTotalConductance
    have hdiff : 0 < (τe / Cm) * (g2 - g1) * w := by
      have : 0 < g2 - g1 := sub_pos.mpr hlt
      positivity
    have hpos_num : 0 < gL * (EL - EK) + see * (EAMPA - EK) + sie * (EGABA - EK) := by
      have hA : 0 < gL * (EL - EK) := mul_pos hgL (by linarith)
      have hB : 0 ≤ see * (EAMPA - EK) := mul_nonneg hsee (by linarith)
      have hC : 0 ≤ sie * (EGABA - EK) := mul_nonneg hsie (by linarith)
      linarith
    nlinarith
  · unfold witnessTableS1 witnessTextS2
    norm_num
  · unfold witnessTableS1
    norm_num

/-! ### Theorem Suite 2: Cortical Sigmoidal Firing-Rate Function & Inverse-Gain Statics (Eq. 1) -/

/-- **Suite 2 (`Eq. 1`; `Table S1`, `Text S2`)**:
    Proves all analytic properties of the cortical firing-rate transfer function
    `Q_k(V) = Q_k^max / (1 + exp(-C (V - theta_k) / sigma_k))` with `C = pi / sqrt 3`:
    strict range `(0, Q_k^max)`, central symmetry around `theta_k`, strict monotonicity,
    exact `HasDerivAt` and logistic derivative identity, unique global maximum slope
    `C Q_k^max / (4 sigma_k)`, sharp global Lipschitz bound, exact equivalence with `Text S2`'s
    `b_R = sigma_k sqrt 3 / pi`, and inverse-gain (`sigma_e`) comparative statics showing why
    increasing `sigma_e` flattens peak excitatory gain and reduces active depolarized firing. -/
theorem solution_cortical_sigmoid_firing_rate_and_gain :
    (0 < logisticScale ∧ logisticScale ^ 2 = Real.pi ^ 2 / 3) ∧
    (∀ p : CorticalSigmoidParams, ∀ V : ℝ,
      0 < corticalQ p V ∧ corticalQ p V < p.Qmax ∧
      corticalQ p V = corticalQTextS2 p V) ∧
    (∀ p : CorticalSigmoidParams,
      corticalQ p p.theta = p.Qmax / 2 ∧
      ∀ δ : ℝ, corticalQ p (p.theta + δ) + corticalQ p (p.theta - δ) = p.Qmax) ∧
    (∀ p : CorticalSigmoidParams, StrictMono (corticalQ p)) ∧
    (∀ p : CorticalSigmoidParams, ∀ V : ℝ,
      HasDerivAt (corticalQ p) (corticalQDeriv p V) V ∧
      corticalQDeriv p V =
        (logisticScale / (p.sigma * p.Qmax)) * corticalQ p V * (p.Qmax - corticalQ p V) ∧
      0 < corticalQDeriv p V ∧
      corticalQDeriv p V ≤ corticalQMaxSlope p) ∧
    (∀ p : CorticalSigmoidParams,
      corticalQDeriv p p.theta = corticalQMaxSlope p ∧
      ∀ V : ℝ, V ≠ p.theta → corticalQDeriv p V < corticalQMaxSlope p) ∧
    (∀ p : CorticalSigmoidParams, ∀ V1 V2 : ℝ,
      |corticalQ p V1 - corticalQ p V2| ≤ corticalQMaxSlope p * |V1 - V2|) ∧
    (∀ (Qmax θ σ1 σ2 : ℝ) (hQ : 0 < Qmax) (h1 : 0 < σ1) (h2 : 0 < σ2), σ1 < σ2 →
      let p1 : CorticalSigmoidParams := ⟨Qmax, θ, σ1, hQ, h1⟩
      let p2 : CorticalSigmoidParams := ⟨Qmax, θ, σ2, hQ, h2⟩
      corticalQMaxSlope p2 < corticalQMaxSlope p1 ∧
      corticalQMaxSlope p2 / corticalQMaxSlope p1 = σ1 / σ2 ∧
      (∀ V : ℝ, θ < V → corticalQ p2 V < corticalQ p1 V) ∧
      (∀ V : ℝ, V < θ → corticalQ p1 V < corticalQ p2 V)) := by
  refine ⟨⟨logisticScale_pos, logisticScale_sq⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p V
    refine ⟨(corticalQ_bounds p V).1, (corticalQ_bounds p V).2, ?_⟩
    unfold corticalQ corticalQTextS2 logisticScale
    congr 2
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hsq : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs : p.sigma ≠ 0 := ne_of_gt p.sigma_pos
    field_simp [hpi, hsq, hs]
  · intro p
    constructor
    · unfold corticalQ; simp; ring
    · intro δ
      unfold corticalQ
      have h1 : -logisticScale * (p.theta + δ - p.theta) / p.sigma =
          -(logisticScale * δ / p.sigma) := by ring
      have h2 : -logisticScale * (p.theta - δ - p.theta) / p.sigma =
          logisticScale * δ / p.sigma := by ring
      rw [h1, h2, Real.exp_neg]
      set e := Real.exp (logisticScale * δ / p.sigma)
      have he : 0 < e := Real.exp_pos _
      have he_ne : e ≠ 0 := ne_of_gt he
      have hd1 : 1 + e⁻¹ ≠ 0 := by positivity
      have hd2 : 1 + e ≠ 0 := by positivity
      field_simp [he_ne, hd1, hd2]
      ring
  · intro p; exact corticalQ_strictMono p
  · intro p V
    refine ⟨hasDerivAt_corticalQ p V, ?_, corticalQDeriv_pos p V, corticalQDeriv_le_maxSlope p V⟩
    unfold corticalQDeriv corticalQ
    have hq_ne : p.Qmax ≠ 0 := ne_of_gt p.Qmax_pos
    have hs_ne : p.sigma ≠ 0 := ne_of_gt p.sigma_pos
    have hd_ne : 1 + Real.exp (-logisticScale * (V - p.theta) / p.sigma) ≠ 0 := by
      linarith [Real.exp_pos (-logisticScale * (V - p.theta) / p.sigma)]
    field_simp [hq_ne, hs_ne, hd_ne]
    ring
  · intro p
    constructor
    · unfold corticalQDeriv corticalQMaxSlope
      simp
      ring
    · intro V hne
      unfold corticalQDeriv corticalQMaxSlope
      set e := Real.exp (-logisticScale * (V - p.theta) / p.sigma)
      have he : 0 < e := Real.exp_pos _
      have he_ne1 : e ≠ 1 := by
        intro h1
        have harg : -logisticScale * (V - p.theta) / p.sigma = 0 :=
          Real.exp_injective (h1.trans Real.exp_zero.symm)
        have hnum : -logisticScale * (V - p.theta) = 0 :=
          (div_eq_zero_iff.mp harg).resolve_right (ne_of_gt p.sigma_pos)
        rcases mul_eq_zero.mp hnum with hC0 | hsub0
        · linarith [logisticScale_pos]
        · exact hne (by linarith)
      have hden : 0 < (1 + e) ^ 2 := by positivity
      have h4s : 0 < 4 * p.sigma := by have := p.sigma_pos; positivity
      rw [div_lt_div_iff₀ hden h4s]
      have hcancel :
          p.Qmax * (logisticScale / p.sigma) * e * (4 * p.sigma) =
            4 * logisticScale * p.Qmax * e := by
        field_simp [ne_of_gt p.sigma_pos]
      rw [hcancel]
      have hprod : 0 < logisticScale * p.Qmax * (1 - e) ^ 2 := by
        have hsq : 0 < (1 - e) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he_ne1.symm)
        have := logisticScale_pos; have := p.Qmax_pos; positivity
      nlinarith
  · intro p; exact corticalQ_lipschitz p
  · intro Qmax θ σ1 σ2 hQ h1 h2 hlt
    dsimp only
    have hC := logisticScale_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold corticalQMaxSlope
      exact div_lt_div_of_pos_left (mul_pos hC hQ) (by positivity) (by linarith)
    · unfold corticalQMaxSlope
      have hC_ne : logisticScale ≠ 0 := ne_of_gt hC
      have hQ_ne : Qmax ≠ 0 := ne_of_gt hQ
      have h1_ne : σ1 ≠ 0 := ne_of_gt h1
      have h2_ne : σ2 ≠ 0 := ne_of_gt h2
      field_simp [hC_ne, hQ_ne, h1_ne, h2_ne]
    · intro V hV
      unfold corticalQ
      have hpos : 0 < logisticScale * (V - θ) := mul_pos hC (sub_pos.mpr hV)
      have harg : -logisticScale * (V - θ) / σ1 < -logisticScale * (V - θ) / σ2 := by
        rw [div_lt_div_iff₀ h1 h2]
        nlinarith
      have hexp := Real.exp_lt_exp.mpr harg
      have hd1 : 0 < 1 + Real.exp (-logisticScale * (V - θ) / σ1) := by
        linarith [Real.exp_pos (-logisticScale * (V - θ) / σ1)]
      exact div_lt_div_of_pos_left hQ hd1 (by linarith)
    · intro V hV
      unfold corticalQ
      have hpos : 0 < logisticScale * (θ - V) := mul_pos hC (sub_pos.mpr hV)
      have harg : -logisticScale * (V - θ) / σ2 < -logisticScale * (V - θ) / σ1 := by
        rw [div_lt_div_iff₀ h2 h1]
        nlinarith
      have hexp := Real.exp_lt_exp.mpr harg
      have hd2 : 0 < 1 + Real.exp (-logisticScale * (V - θ) / σ2) := by
        linarith [Real.exp_pos (-logisticScale * (V - θ) / σ2)]
      exact div_lt_div_of_pos_left hQ hd2 (by linarith)

/-! ### Theorem Suite 3: `I_KNa` Adaptation, `[Na+]` Homeostasis & Verbatim Erratum 2 (Eq. 5) -/

/-- **Suite 3 (`Eq. 5`; `Text S1`, `Table S1`, `Text S2`)**:
    Proves all analytic properties of the sodium extrusion pump `Na_pump([Na])`, the exact
    non-saturation pump-capacity condition guaranteeing a unique globally attracting slow
    equilibrium `[Na]*(q)` in `(Na_eq, Na_max)` with strict global Lyapunov convergence, concrete
    `Table S1` rational pump fractions (`p_eq = 6859 / 33859`, `alpha_Na Q_e^max / R_pump = 2/3`,
    `r_max = 88295 / 101577 < 1`, `[Na]* in (9.5, 28.21) mM`), smooth `I_KNa` activation sigmoid
    `wNaReg`, and **Verbatim Erratum 2** (Eq. 5 / `Text S2` division-by-zero singularity at
    `init Na = 0` vs. exact regularized equivalence on `(0, infty)` and positive invariance). -/
theorem solution_na_homeostasis_ikna_and_erratum2 :
    (∀ p : NaHomeostasisParams,
      naPump p p.NaEq = 0 ∧
      StrictMonoOn (naPump p) (Set.Ici 0) ∧
      (∀ na : ℝ, 0 ≤ na → HasDerivAt (naPump p) (naPumpDeriv p na) na) ∧
      (∀ na : ℝ, 0 < na → 0 < naPumpDeriv p na) ∧
      (∀ na : ℝ, 0 ≤ na →
        -p.Rpump * naPumpEqFrac p ≤ naPump p na ∧
        naPump p na < p.Rpump * (1 - naPumpEqFrac p))) ∧
    (∀ p : NaHomeostasisParams, naNonSaturating p → ∀ q : ℝ, 0 < q → q < p.QmaxE →
      p.NaEq < naEqOfRate p q ∧
      naEqOfRate p q < naEqOfRate p p.QmaxE ∧
      naDot p q (naEqOfRate p q) = 0 ∧
      (∀ na : ℝ, 0 ≤ na → na ≠ naEqOfRate p q → (na - naEqOfRate p q) * naDot p q na < 0) ∧
      0 < naDot p q 0 ∧
      0 < naDot p q p.NaEq ∧
      naDot p q (naEqOfRate p p.QmaxE) < 0) ∧
    (∀ p : NaHomeostasisParams, naNonSaturating p →
      ∀ q1 q2 : ℝ, 0 ≤ q1 → q1 < q2 → q2 ≤ p.QmaxE →
        naEqOfRate p q1 < naEqOfRate p q2) ∧
    (naPumpEqFrac witnessNaHomeostasis = (6859 : ℝ) / 33859 ∧
      witnessNaHomeostasis.alphaNa * witnessNaHomeostasis.QmaxE / witnessNaHomeostasis.Rpump =
        (2 : ℝ) / 3 ∧
      naTargetFrac witnessNaHomeostasis witnessNaHomeostasis.QmaxE = (88295 : ℝ) / 101577 ∧
      witnessNaHomeostasis.Kp ^ 3 = 3375 ∧
      (naEqOfRate witnessNaHomeostasis witnessNaHomeostasis.QmaxE) ^ 3 =
        3375 * ((88295 : ℝ) / 13282) ∧
      naEqOfRate witnessNaHomeostasis witnessNaHomeostasis.QmaxE < (2821 : ℝ) / 100) ∧
    (wNaReg 0 = 0 ∧
      wNaReg wNaHalf = wNaMax / 2 ∧
      StrictMonoOn wNaReg (Set.Ici 0) ∧
      (∀ na : ℝ, 0 ≤ na → 0 ≤ wNaReg na ∧ wNaReg na < wNaMax) ∧
      (∀ na : ℝ, 0 < na → 0 < wNaReg na) ∧
      (∀ gKNa EK na Ve : ℝ, 0 < gKNa → 0 < na → EK < Ve → 0 < currentIKNa gKNa EK na Ve)) ∧
    -- Verbatim Erratum 2: Eq. (5) / Text S2 division-by-zero singularity at init Na = 0
    ((∀ na : ℝ, 0 < na → wNaVerbatim na = wNaReg na) ∧
      wNaVerbatim 0 = wNaMax ∧
      wNaVerbatim 0 ≠ wNaReg 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨?_, naPump_strictMonoOn p, fun na hna => hasDerivAt_naPump p na hna, ?_, ?_⟩
    · unfold naPump naPumpEqFrac; ring
    · intro na hna
      unfold naPumpDeriv
      have := p.Rpump_pos; have := p.Kp_pos; positivity
    · intro na hna
      unfold naPump
      have hKp3 : 0 < p.Kp ^ 3 := pow_pos p.Kp_pos 3
      have hna3 : 0 ≤ na ^ 3 := pow_nonneg hna 3
      have hden : 0 < na ^ 3 + p.Kp ^ 3 := by linarith
      have hfrac0 : 0 ≤ na ^ 3 / (na ^ 3 + p.Kp ^ 3) := div_nonneg hna3 (le_of_lt hden)
      have hfrac1 : na ^ 3 / (na ^ 3 + p.Kp ^ 3) < 1 := by
        rw [div_lt_one hden]; linarith
      constructor
      · nlinarith [p.Rpump_pos]
      · nlinarith [p.Rpump_pos]
  · intro p hns q hq0 hqmax
    have hr1 : naTargetFrac p q < 1 := by
      unfold naNonSaturating naTargetFrac at *
      have h1 : p.alphaNa * q / p.Rpump < p.alphaNa * p.QmaxE / p.Rpump :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hqmax p.alphaNa_pos) p.Rpump_pos
      linarith
    have hspec := naEqOfRate_cube p (le_of_lt hq0) hr1
    have hmax_spec := naEqOfRate_cube p (le_of_lt p.QmaxE_pos) hns
    have hmono := naPump_strictMonoOn p
    have hgt_eq : p.NaEq < naEqOfRate p q := by
      by_contra hle
      push Not at hle
      have h1 : naPump p (naEqOfRate p q) ≤ naPump p p.NaEq := by
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq]
        · exact le_of_lt (hmono (le_of_lt hspec.1) (le_of_lt p.NaEq_pos) hlt)
      have h2 : naPump p p.NaEq = 0 := by unfold naPump naPumpEqFrac; ring
      have h3 : 0 < p.alphaNa * q := mul_pos p.alphaNa_pos hq0
      linarith [hspec.2.2]
    have hlt_max : naEqOfRate p q < naEqOfRate p p.QmaxE := by
      by_contra hge
      push Not at hge
      have h1 : naPump p (naEqOfRate p p.QmaxE) ≤ naPump p (naEqOfRate p q) := by
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [heq]
        · exact le_of_lt (hmono (le_of_lt hmax_spec.1) (le_of_lt hspec.1) hlt)
      have h2 : p.alphaNa * q < p.alphaNa * p.QmaxE := mul_lt_mul_of_pos_left hqmax p.alphaNa_pos
      linarith [hspec.2.2, hmax_spec.2.2]
    have hdot0 : naDot p q (naEqOfRate p q) = 0 := by
      unfold naDot; rw [hspec.2.2]; simp
    have hlyap : ∀ na : ℝ, 0 ≤ na → na ≠ naEqOfRate p q →
        (na - naEqOfRate p q) * naDot p q na < 0 := by
      intro na hna hne
      unfold naDot
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpump_lt : naPump p na < naPump p (naEqOfRate p q) :=
          hmono hna (le_of_lt hspec.1) hlt
        have hpos_num : 0 < p.alphaNa * q - naPump p na := by linarith [hspec.2.2]
        have hpos_dot : 0 < (p.alphaNa * q - naPump p na) / p.tauNa :=
          div_pos hpos_num p.tauNa_pos
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos_dot
      · have hpump_gt : naPump p (naEqOfRate p q) < naPump p na :=
          hmono (le_of_lt hspec.1) hna hgt
        have hneg_num : p.alphaNa * q - naPump p na < 0 := by linarith [hspec.2.2]
        have hneg_dot : (p.alphaNa * q - naPump p na) / p.tauNa < 0 :=
          div_neg_of_neg_of_pos hneg_num p.tauNa_pos
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hgt) hneg_dot
    refine ⟨hgt_eq, hlt_max, hdot0, hlyap, ?_, ?_, ?_⟩
    · unfold naDot naPump
      have hpeq := (naPumpEqFrac_bounds p).1
      have h1 : 0 < p.alphaNa * q := mul_pos p.alphaNa_pos hq0
      have h2 : 0 < p.Rpump * naPumpEqFrac p := mul_pos p.Rpump_pos hpeq
      have hnum : 0 < p.alphaNa * q - p.Rpump * ((0 : ℝ) ^ 3 / ((0 : ℝ) ^ 3 + p.Kp ^ 3) -
          naPumpEqFrac p) := by simp; linarith
      exact div_pos hnum p.tauNa_pos
    · unfold naDot
      have hpeq0 : naPump p p.NaEq = 0 := by unfold naPump naPumpEqFrac; ring
      rw [hpeq0, sub_zero]
      exact div_pos (mul_pos p.alphaNa_pos hq0) p.tauNa_pos
    · unfold naDot
      rw [hmax_spec.2.2]
      have hneg : p.alphaNa * q - p.alphaNa * p.QmaxE < 0 := by
        have := mul_lt_mul_of_pos_left hqmax p.alphaNa_pos; linarith
      exact div_neg_of_neg_of_pos hneg p.tauNa_pos
  · intro p hns q1 q2 hq1 hlt hq2
    have hr1 : naTargetFrac p q1 < 1 := by
      unfold naNonSaturating naTargetFrac at *
      have h1 : p.alphaNa * q1 / p.Rpump < p.alphaNa * p.QmaxE / p.Rpump :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt hq2) p.alphaNa_pos)
          p.Rpump_pos
      linarith
    have hr2 : naTargetFrac p q2 < 1 := by
      unfold naNonSaturating naTargetFrac at *
      have h1 : p.alphaNa * q2 / p.Rpump ≤ p.alphaNa * p.QmaxE / p.Rpump :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq2 (le_of_lt p.alphaNa_pos))
          (le_of_lt p.Rpump_pos)
      linarith
    have hs1 := naEqOfRate_cube p hq1 hr1
    have hs2 := naEqOfRate_cube p (le_of_lt (lt_of_le_of_lt hq1 hlt)) hr2
    by_contra hge
    push Not at hge
    have hpump : naPump p (naEqOfRate p q2) ≤ naPump p (naEqOfRate p q1) := by
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [heq]
      · exact le_of_lt (naPump_strictMonoOn p (le_of_lt hs2.1) (le_of_lt hs1.1) hgt)
    have hmul : p.alphaNa * q1 < p.alphaNa * q2 := mul_lt_mul_of_pos_left hlt p.alphaNa_pos
    linarith [hs1.2.2, hs2.2.2]
  · have hns : naNonSaturating witnessNaHomeostasis := by
      unfold naNonSaturating naTargetFrac naPumpEqFrac witnessNaHomeostasis; norm_num
    have hcube := (naEqOfRate_cube witnessNaHomeostasis (by unfold witnessNaHomeostasis; norm_num)
      hns).2.1
    have hcube_val : (naEqOfRate witnessNaHomeostasis witnessNaHomeostasis.QmaxE) ^ 3 =
        3375 * ((88295 : ℝ) / 13282) := by
      rw [hcube]
      unfold naTargetFrac naPumpEqFrac witnessNaHomeostasis
      norm_num
    refine ⟨?_, ?_, ?_, ?_, hcube_val, ?_⟩
    · unfold naPumpEqFrac witnessNaHomeostasis; norm_num
    · unfold witnessNaHomeostasis; norm_num
    · unfold naTargetFrac naPumpEqFrac witnessNaHomeostasis; norm_num
    · unfold witnessNaHomeostasis; norm_num
    · have hna_pos := (naEqOfRate_cube witnessNaHomeostasis
        (by unfold witnessNaHomeostasis; norm_num) hns).1
      have hlt3 : (naEqOfRate witnessNaHomeostasis witnessNaHomeostasis.QmaxE) ^ 3 <
          ((2821 : ℝ) / 100) ^ 3 := by
        rw [hcube_val]; norm_num
      by_contra hge
      push Not at hge
      have : ((2821 : ℝ) / 100) ^ 3 ≤
          (naEqOfRate witnessNaHomeostasis witnessNaHomeostasis.QmaxE) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hge 3
      linarith
  · refine ⟨?_, ?_, wNaReg_strictMonoOn, ?_, ?_, ?_⟩
    · unfold wNaReg wNaHill
      rw [Real.zero_rpow (by norm_num)]
      ring
    · unfold wNaReg wNaHalf wNaMax wNaHill
      have hpos : 0 < ((387 : ℝ) / 10) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
      field_simp [ne_of_gt hpos]
      ring
    · intro na hna
      unfold wNaReg wNaMax wNaHalf wNaHill
      have h1 : 0 ≤ na ^ ((7 : ℝ) / 2) := Real.rpow_nonneg hna _
      have h2 : 0 < ((387 : ℝ) / 10) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
      constructor
      · positivity
      · rw [div_lt_iff₀ (by linarith)]
        nlinarith
    · intro na hna
      unfold wNaReg wNaMax wNaHalf wNaHill
      have h1 : 0 < na ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos hna _
      have h2 : 0 < ((387 : ℝ) / 10) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    · intro gKNa EK na Ve hgK hna hVe
      unfold currentIKNa
      have hw : 0 < wNaReg na := by
        unfold wNaReg wNaMax wNaHalf wNaHill
        have h1 : 0 < na ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos hna _
        have h2 : 0 < ((387 : ℝ) / 10) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
        positivity
      have hsub : 0 < Ve - EK := sub_pos.mpr hVe
      positivity
  · refine ⟨?_, ?_, ?_⟩
    · intro na hna
      unfold wNaVerbatim wNaReg
      have hhalf_pos : 0 < wNaHalf := by unfold wNaHalf; norm_num
      have hna_p : 0 < na ^ wNaHill := Real.rpow_pos_of_pos hna _
      have hhalf_p : 0 < wNaHalf ^ wNaHill := Real.rpow_pos_of_pos hhalf_pos _
      rw [Real.div_rpow (le_of_lt hhalf_pos) (le_of_lt hna) wNaHill]
      have hna_ne : na ^ wNaHill ≠ 0 := ne_of_gt hna_p
      have hden1 : 1 + wNaHalf ^ wNaHill / na ^ wNaHill ≠ 0 := by positivity
      have hden2 : na ^ wNaHill + wNaHalf ^ wNaHill ≠ 0 := by positivity
      field_simp [hna_ne, hden1, hden2]
    · unfold wNaVerbatim wNaHill
      rw [div_zero, Real.zero_rpow (by norm_num)]
      ring
    · unfold wNaVerbatim wNaReg wNaMax wNaHill
      rw [div_zero, Real.zero_rpow (by norm_num)]
      norm_num

/-! ### Theorem Suite 4: Exact Inhibitory Reduction & 1D Cortical Equilibrium Manifold -/

/-- **Suite 4 (`Eqs. 1-5`; `Text S1`, `Text S2`)**:
    Proves that for every excitatory firing rate `q_e >= 0`, the inhibitory population voltage
    equation has a unique, strictly increasing, continuous equilibrium `V_i^*(q_e) in (E_GABA, E_AMPA)`,
    yielding an exact (approximation-free) reduction of the full 11D deterministic cortical ODE
    equilibrium to the 1D parametric equilibrium curve `g_KNa*(V_e)` on `(E_K, E_AMPA)`. Also
    proves that strict monotonicity of `g_KNa*(V_e)` guarantees a unique global equilibrium
    (above the cusp: Regions I, II, IV), whereas folding (`g_KNa*(V_1) < g_KNa*(V_2)` for `V_1 < V_2`)
    forces multiplicity. -/
theorem solution_inhibitory_reduction_and_equilibrium_manifold (p : CorticalColumnParams) :
    (∀ qe : ℝ, 0 ≤ qe →
      ∃! Vi : ℝ, Vi ∈ Set.Icc p.E_GABA p.E_AMPA ∧ inhSteadyResidual p qe Vi = 0) ∧
    (∀ qe Vi : ℝ, 0 ≤ qe → Vi ∈ Set.Icc p.E_GABA p.E_AMPA →
      inhSteadyResidual p qe Vi = 0 → p.E_GABA < Vi ∧ Vi < p.E_AMPA) ∧
    (∀ q1 q2 V1 V2 : ℝ, 0 ≤ q1 → q1 < q2 →
      V1 ∈ Set.Icc p.E_GABA p.E_AMPA → V2 ∈ Set.Icc p.E_GABA p.E_AMPA →
      inhSteadyResidual p q1 V1 = 0 → inhSteadyResidual p q2 V2 = 0 →
      V1 < V2 ∧ corticalQ p.inhSig V1 < corticalQ p.inhSig V2) ∧
    (∀ (σe : ℝ) (hσ : 0 < σe) (gKNa Ve Vi na : ℝ),
      naNonSaturating p.naParams → p.E_K < Ve → Vi ∈ Set.Icc p.E_GABA p.E_AMPA →
      (IsCorticalEquilibrium p σe hσ gKNa Ve Vi na ↔
        inhSteadyResidual p (corticalQ (p.excSig σe hσ) Ve) Vi = 0 ∧
        na = naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) Ve) ∧
        gKNa = eqCurveGKNa p σe hσ Ve Vi na)) ∧
    (∀ (σe : ℝ) (hσ : 0 < σe) (gKNa : ℝ),
      naNonSaturating p.naParams →
      (∀ V1 V2 Vi1 Vi2 na1 na2 : ℝ,
        p.E_K < V1 → V1 < V2 →
        Vi1 ∈ Set.Icc p.E_GABA p.E_AMPA → Vi2 ∈ Set.Icc p.E_GABA p.E_AMPA →
        inhSteadyResidual p (corticalQ (p.excSig σe hσ) V1) Vi1 = 0 →
        inhSteadyResidual p (corticalQ (p.excSig σe hσ) V2) Vi2 = 0 →
        na1 = naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) V1) →
        na2 = naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) V2) →
        eqCurveGKNa p σe hσ V2 Vi2 na2 < eqCurveGKNa p σe hσ V1 Vi1 na1) →
      ∀ V1 V2 Vi1 Vi2 na1 na2 : ℝ,
        p.E_K < V1 → p.E_K < V2 →
        Vi1 ∈ Set.Icc p.E_GABA p.E_AMPA → Vi2 ∈ Set.Icc p.E_GABA p.E_AMPA →
        IsCorticalEquilibrium p σe hσ gKNa V1 Vi1 na1 →
        IsCorticalEquilibrium p σe hσ gKNa V2 Vi2 na2 →
        V1 = V2 ∧ Vi1 = Vi2 ∧ na1 = na2) := by
  refine ⟨fun qe hqe => inhSteadyResidual_exists_unique p hqe,
    fun qe Vi hqe hmem h0 => inhSteadyResidual_root_mem_Ioo p hqe hmem h0, ?_, ?_, ?_⟩
  · intro q1 q2 V1 V2 hq1 hlt hm1 hm2 h01 h02
    have hq2 : 0 ≤ q2 := le_of_lt (lt_of_le_of_lt hq1 hlt)
    have heq1 : V1 = inhRoot p q1 := inhRoot_eq_of_zero p hq1 hm1 h01
    have heq2 : V2 = inhRoot p q2 := inhRoot_eq_of_zero p hq2 hm2 h02
    have hVlt : V1 < V2 := by
      rw [heq1, heq2]
      exact inhRoot_strictMonoOn p hq1 hq2 hlt
    exact ⟨hVlt, corticalQ_strictMono p.inhSig hVlt⟩
  · intro σe hσ gKNa Ve Vi na hns hVe _hVi_mem
    have hqb := corticalQ_bounds (p.excSig σe hσ) Ve
    have hr1 : naTargetFrac p.naParams (corticalQ (p.excSig σe hσ) Ve) < 1 := by
      unfold naNonSaturating naTargetFrac at *
      have h1 : p.naParams.alphaNa * corticalQ (p.excSig σe hσ) Ve / p.naParams.Rpump <
          p.naParams.alphaNa * p.naParams.QmaxE / p.naParams.Rpump :=
        div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left hqb.2 p.naParams.alphaNa_pos) p.naParams.Rpump_pos
      linarith
    have hna_spec := naEqOfRate_cube p.naParams (le_of_lt hqb.1) hr1
    constructor
    · rintro ⟨hna_pos, hinh, hnadot, hexc⟩
      have hna_eq : na = naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) Ve) := by
        by_contra hne
        have hmono := naPump_strictMonoOn p.naParams
        unfold naDot at hnadot
        have hpump_eq : naPump p.naParams na =
            p.naParams.alphaNa * corticalQ (p.excSig σe hσ) Ve := by
          have hnum : p.naParams.alphaNa * corticalQ (p.excSig σe hσ) Ve -
              naPump p.naParams na = 0 :=
            (div_eq_zero_iff.mp hnadot).resolve_right (ne_of_gt p.naParams.tauNa_pos)
          linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hmono (le_of_lt hna_pos) (le_of_lt hna_spec.1) hlt
          linarith [hna_spec.2.2]
        · have := hmono (le_of_lt hna_spec.1) (le_of_lt hna_pos) hgt
          linarith [hna_spec.2.2]
      refine ⟨hinh, hna_eq, ?_⟩
      unfold eqCurveGKNa excSteadyResidualG0
      unfold excSteadyResidual excMembraneRHS at hexc
      have hw_pos : 0 < wNaReg na := by
        unfold wNaReg wNaMax wNaHalf wNaHill
        have h1 : 0 < na ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos hna_pos _
        have h2 : 0 < ((387 : ℝ) / 10) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
        positivity
      have hden_pos : 0 < p.tau_e / p.Cm * wNaReg na * (Ve - p.E_K) := by
        have := p.tau_e_pos; have := p.Cm_pos; have : 0 < Ve - p.E_K := sub_pos.mpr hVe; positivity
      have hden_ne : p.tau_e / p.Cm * wNaReg na * (Ve - p.E_K) ≠ 0 := ne_of_gt hden_pos
      have heq_mul : gKNa * (p.tau_e / p.Cm * wNaReg na * (Ve - p.E_K)) =
          -p.gL * (Ve - p.EL_e) - p.N_ee * corticalQ (p.excSig σe hσ) Ve * (Ve - p.E_AMPA) -
            p.N_ie * corticalQ p.inhSig Vi * (Ve - p.E_GABA) := by linarith
      rw [eq_div_iff hden_ne]
      exact heq_mul
    · rintro ⟨hinh, rfl, rfl⟩
      refine ⟨hna_spec.1, hinh, ?_, ?_⟩
      · unfold naDot; rw [hna_spec.2.2]; simp
      · unfold excSteadyResidual excMembraneRHS eqCurveGKNa excSteadyResidualG0
        have hw_pos : 0 < wNaReg (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) Ve)) := by
          unfold wNaReg wNaMax wNaHalf wNaHill
          have h1 : 0 < (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) Ve)) ^ ((7 : ℝ) / 2) :=
            Real.rpow_pos_of_pos hna_spec.1 _
          have h2 : 0 < ((387 : ℝ) / 10) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
          positivity
        have hden_pos : 0 < p.tau_e / p.Cm *
            wNaReg (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) Ve)) * (Ve - p.E_K) := by
          have := p.tau_e_pos; have := p.Cm_pos; have : 0 < Ve - p.E_K := sub_pos.mpr hVe
          positivity
        have hden_ne : p.tau_e / p.Cm *
            wNaReg (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) Ve)) * (Ve - p.E_K) ≠ 0 :=
          ne_of_gt hden_pos
        set D := p.tau_e / p.Cm *
            wNaReg (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) Ve)) * (Ve - p.E_K)
        have hmul :
            p.tau_e / p.Cm *
              ((-p.gL * (Ve - p.EL_e) -
                p.N_ee * corticalQ (p.excSig σe hσ) Ve * (Ve - p.E_AMPA) -
                p.N_ie * corticalQ p.inhSig Vi * (Ve - p.E_GABA)) / D) *
              wNaReg (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) Ve)) * (Ve - p.E_K) =
            (-p.gL * (Ve - p.EL_e) -
              p.N_ee * corticalQ (p.excSig σe hσ) Ve * (Ve - p.E_AMPA) -
              p.N_ie * corticalQ p.inhSig Vi * (Ve - p.E_GABA)) / D * D := by
          dsimp [D]; ring
        rw [hmul, div_mul_cancel₀ _ hden_ne]
        ring
  · intro σe hσ gKNa hns hdec V1 V2 Vi1 Vi2 na1 na2 hV1 hV2 hm1 hm2 heq1 heq2
    have hiff1 := (fun h => h) heq1
    have hiff2 := (fun h => h) heq2
    -- Extract reduced form for both equilibria
    have red : ∀ V Vi na, p.E_K < V → Vi ∈ Set.Icc p.E_GABA p.E_AMPA →
        IsCorticalEquilibrium p σe hσ gKNa V Vi na →
        inhSteadyResidual p (corticalQ (p.excSig σe hσ) V) Vi = 0 ∧
        na = naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) V) ∧
        gKNa = eqCurveGKNa p σe hσ V Vi na := by
      intro V Vi na hV _hm ⟨hna_pos, hinh, hnadot, hexc⟩
      have hqb := corticalQ_bounds (p.excSig σe hσ) V
      have hr1 : naTargetFrac p.naParams (corticalQ (p.excSig σe hσ) V) < 1 := by
        unfold naNonSaturating naTargetFrac at *
        have h1 : p.naParams.alphaNa * corticalQ (p.excSig σe hσ) V / p.naParams.Rpump <
            p.naParams.alphaNa * p.naParams.QmaxE / p.naParams.Rpump :=
          div_lt_div_of_pos_right
            (mul_lt_mul_of_pos_left hqb.2 p.naParams.alphaNa_pos) p.naParams.Rpump_pos
        linarith
      have hna_spec := naEqOfRate_cube p.naParams (le_of_lt hqb.1) hr1
      have hna_eq : na = naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) V) := by
        by_contra hne
        unfold naDot at hnadot
        have hpump_eq : naPump p.naParams na =
            p.naParams.alphaNa * corticalQ (p.excSig σe hσ) V := by
          have hnum : p.naParams.alphaNa * corticalQ (p.excSig σe hσ) V -
              naPump p.naParams na = 0 :=
            (div_eq_zero_iff.mp hnadot).resolve_right (ne_of_gt p.naParams.tauNa_pos)
          linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := naPump_strictMonoOn p.naParams (le_of_lt hna_pos) (le_of_lt hna_spec.1) hlt
          linarith [hna_spec.2.2]
        · have := naPump_strictMonoOn p.naParams (le_of_lt hna_spec.1) (le_of_lt hna_pos) hgt
          linarith [hna_spec.2.2]
      refine ⟨hinh, hna_eq, ?_⟩
      unfold eqCurveGKNa excSteadyResidualG0
      unfold excSteadyResidual excMembraneRHS at hexc
      have hw_pos : 0 < wNaReg na := by
        unfold wNaReg wNaMax wNaHalf wNaHill
        have h1 : 0 < na ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos hna_pos _
        have h2 : 0 < ((387 : ℝ) / 10) ^ ((7 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
        positivity
      have hden_pos : 0 < p.tau_e / p.Cm * wNaReg na * (V - p.E_K) := by
        have := p.tau_e_pos; have := p.Cm_pos; have : 0 < V - p.E_K := sub_pos.mpr hV; positivity
      rw [eq_div_iff (ne_of_gt hden_pos)]
      linarith
    obtain ⟨hinh1, hna1, hg1⟩ := red V1 Vi1 na1 hV1 hm1 hiff1
    obtain ⟨hinh2, hna2, hg2⟩ := red V2 Vi2 na2 hV2 hm2 hiff2
    have hVeq : V1 = V2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hdec V1 V2 Vi1 Vi2 na1 na2 hV1 hlt hm1 hm2 hinh1 hinh2 hna1 hna2
        linarith
      · have := hdec V2 V1 Vi2 Vi1 na2 na1 hV2 hgt hm2 hm1 hinh2 hinh1 hna2 hna1
        linarith
    subst hVeq
    have hqb := (corticalQ_bounds (p.excSig σe hσ) V1).1
    have hVieq : Vi1 = Vi2 := by
      have e1 := inhRoot_eq_of_zero p (le_of_lt hqb) hm1 hinh1
      have e2 := inhRoot_eq_of_zero p (le_of_lt hqb) hm2 hinh2
      linarith
    exact ⟨rfl, hVieq, by rw [hna1, hna2]⟩

/-! ### Theorem Suite 5: Slow-Fast 2D Jacobian, Fold, Hopf, Bogdanov-Takens & Erratum 5 -/

/-- **Suite 5 (`Figs. 2-3`, pp. 4-5)**:
    Exact spectral and bifurcation theory for the reduced slow-fast `(V_e, [Na])` Jacobian
    `J = [[a, b], [c, d]]` (`b < 0`, `c > 0`, `d < 0`): matrix trace/determinant identities,
    universal asymptotic stability whenever fast self-feedback `a <= 0` (wake passive node vs.
    damped N2/N3 focus), exact Hopf bifurcation criterion (`a = -d > 0` and `|b| c > d^2` with
    emergent frequency `omega_Hopf = sqrt(|b| c - d^2)`), exact fold/saddle-node criterion
    (`a = |b| c / |d| > 0`), exact saddle-node trace formula `tr J = (d^2 - |b| c) / |d|`, and
    **Verbatim Erratum 5** proving that a Hopf curve meets a fold curve ONLY at a codimension-2
    Bogdanov-Takens point (`tr J = det J = 0`, double zero root), never at a non-BT cusp where
    `det J = 0` and `tr J != 0` (refuting pp. 4-5's claim that the homoclinic turns into a second
    Hopf point at the cusp). -/
theorem solution_slow_fast_fold_hopf_bt_and_erratum5 :
    (∀ J : SlowFastJacobian2D,
      Matrix.trace J.toMatrix = J.tr ∧
      Matrix.det J.toMatrix = J.det ∧
      0 < J.adaptLoopGain ∧
      J.det = J.a * J.d + J.adaptLoopGain) ∧
    -- Passive wake / weak-feedback stability (a <= 0 => tr < 0 and det > 0)
    (∀ J : SlowFastJacobian2D, J.a ≤ 0 → J.tr < 0 ∧ 0 < J.det) ∧
    -- Damped focus complex conjugate roots when Delta < 0
    (∀ J : SlowFastJacobian2D, J.disc < 0 →
      J.charPoly (⟨J.tr / 2, J.focusOmega⟩ : ℂ) = 0 ∧
      J.charPoly (⟨J.tr / 2, -J.focusOmega⟩ : ℂ) = 0 ∧
      0 < J.focusOmega) ∧
    -- Exact Hopf bifurcation criterion: pure imaginary pair +- i omega (omega > 0)
    (∀ J : SlowFastJacobian2D, ∀ ω : ℝ, 0 < ω →
      (J.charPoly (Complex.I * (ω : ℂ)) = 0 ↔
        J.a = -J.d ∧ J.d ^ 2 < J.adaptLoopGain ∧ ω = J.hopfOmega)) ∧
    -- Exact fold (saddle-node) criterion and necessary positive fast self-feedback (a > 0)
    (∀ J : SlowFastJacobian2D,
      (J.det = 0 ↔ J.a = J.b * J.c / J.d) ∧
      (J.det = 0 → 0 < J.a)) ∧
    -- Exact saddle-node trace identity & Bogdanov-Takens vs. non-BT Cusp dichotomy (Erratum 5)
    (∀ J : SlowFastJacobian2D, J.det = 0 →
      J.tr = (J.adaptLoopGain - J.d ^ 2) / (-J.d) ∧
      (J.tr = 0 ↔ J.adaptLoopGain = J.d ^ 2) ∧
      (0 < J.tr ↔ J.d ^ 2 < J.adaptLoopGain) ∧
      (J.tr < 0 ↔ J.adaptLoopGain < J.d ^ 2) ∧
      (∀ lam : ℂ, J.charPoly lam = lam * (lam - (J.tr : ℂ)))) ∧
    -- Verbatim Erratum 5: a non-BT cusp/fold (det = 0, tr != 0) cannot have a nonzero imaginary root
    (∀ J : SlowFastJacobian2D, J.det = 0 → J.tr ≠ 0 →
      (∀ ω : ℝ, ω ≠ 0 → J.charPoly (Complex.I * (ω : ℂ)) ≠ 0) ∧
      J.charPoly 0 = 0 ∧ J.charPoly (J.tr : ℂ) = 0) ∧
    -- Bogdanov-Takens double zero root characterization
    (∀ J : SlowFastJacobian2D, J.det = 0 → J.tr = 0 →
      ∀ lam : ℂ, J.charPoly lam = lam ^ 2 ∧ (J.charPoly lam = 0 ↔ lam = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [SlowFastJacobian2D.toMatrix, SlowFastJacobian2D.tr, Matrix.trace, Matrix.diag]
    · unfold SlowFastJacobian2D.toMatrix SlowFastJacobian2D.det
      exact Matrix.det_fin_two_of J.a J.b J.c J.d
    · unfold SlowFastJacobian2D.adaptLoopGain
      have hb : 0 < -J.b := neg_pos.mpr J.b_neg
      exact mul_pos hb J.c_pos
    · unfold SlowFastJacobian2D.det SlowFastJacobian2D.adaptLoopGain; ring
  · intro J ha
    unfold SlowFastJacobian2D.tr SlowFastJacobian2D.det
    have hd := J.d_neg
    have hbc : 0 < -J.b * J.c := mul_pos (neg_pos.mpr J.b_neg) J.c_pos
    have had : 0 ≤ J.a * J.d := mul_nonneg_of_nonpos_of_nonpos ha (le_of_lt hd)
    constructor <;> linarith
  · intro J hdisc
    have hpos : 0 < 4 * J.det - J.tr ^ 2 := by unfold SlowFastJacobian2D.disc at hdisc; linarith
    have hsq : J.focusOmega ^ 2 = (4 * J.det - J.tr ^ 2) / 4 := by
      unfold SlowFastJacobian2D.focusOmega
      rw [div_pow, Real.sq_sqrt (le_of_lt hpos)]
      norm_num
    refine ⟨?_, ?_, ?_⟩
    · unfold SlowFastJacobian2D.charPoly
      apply Complex.ext <;> simp [sq] <;> linarith
    · unfold SlowFastJacobian2D.charPoly
      apply Complex.ext <;> simp [sq] <;> linarith
    · unfold SlowFastJacobian2D.focusOmega
      exact div_pos (Real.sqrt_pos.mpr hpos) (by norm_num)
  · intro J ω hω
    constructor
    · intro h0
      unfold SlowFastJacobian2D.charPoly at h0
      have hre := congr_arg Complex.re h0
      have him := congr_arg Complex.im h0
      simp [sq] at hre him
      have htr : J.tr = 0 := by
        rcases him with ht | hω0
        · exact ht
        · linarith
      have ha : J.a = -J.d := by unfold SlowFastJacobian2D.tr at htr; linarith
      have hdet : J.det = ω ^ 2 := by linarith
      have hgap : J.adaptLoopGain - J.d ^ 2 = ω ^ 2 := by
        unfold SlowFastJacobian2D.det SlowFastJacobian2D.adaptLoopGain at *
        rw [ha] at hdet
        linarith
      have hlt : J.d ^ 2 < J.adaptLoopGain := by nlinarith [sq_pos_of_pos hω]
      have hωeq : ω = J.hopfOmega := by
        unfold SlowFastJacobian2D.hopfOmega
        rw [hgap, Real.sqrt_sq (le_of_lt hω)]
      exact ⟨ha, hlt, hωeq⟩
    · rintro ⟨ha, hlt, rfl⟩
      have htr : J.tr = 0 := by unfold SlowFastJacobian2D.tr; linarith
      have hdet : J.det = J.adaptLoopGain - J.d ^ 2 := by
        unfold SlowFastJacobian2D.det SlowFastJacobian2D.adaptLoopGain; rw [ha]; ring
      have hsq : J.hopfOmega ^ 2 = J.adaptLoopGain - J.d ^ 2 := by
        unfold SlowFastJacobian2D.hopfOmega
        exact Real.sq_sqrt (le_of_lt (sub_pos.mpr hlt))
      unfold SlowFastJacobian2D.charPoly
      apply Complex.ext <;> simp [sq, htr, hdet]
      nlinarith [hsq]
  · intro J
    have hd_ne : J.d ≠ 0 := ne_of_lt J.d_neg
    constructor
    · unfold SlowFastJacobian2D.det
      constructor <;> intro h
      · field_simp [hd_ne]; linarith
      · rw [h]; field_simp [hd_ne]; ring
    · intro h0
      unfold SlowFastJacobian2D.det at h0
      have hbc : 0 < -J.b * J.c := mul_pos (neg_pos.mpr J.b_neg) J.c_pos
      have had : J.a * J.d < 0 := by linarith
      by_contra hle
      push Not at hle
      have : 0 ≤ J.a * J.d := mul_nonneg_of_nonpos_of_nonpos hle (le_of_lt J.d_neg)
      linarith
  · intro J hdet
    have hd_neg : J.d < 0 := J.d_neg
    have hmd_pos : 0 < -J.d := neg_pos.mpr hd_neg
    have hmd_ne : -J.d ≠ 0 := ne_of_gt hmd_pos
    have htr_id : J.tr = (J.adaptLoopGain - J.d ^ 2) / (-J.d) := by
      unfold SlowFastJacobian2D.tr SlowFastJacobian2D.adaptLoopGain
      unfold SlowFastJacobian2D.det at hdet
      rw [eq_div_iff hmd_ne]
      linarith
    refine ⟨htr_id, ?_, ?_, ?_, ?_⟩
    · rw [htr_id, div_eq_zero_iff]
      constructor
      · intro h
        rcases h with h1 | h2
        · linarith
        · exact absurd h2 hmd_ne
      · intro h; left; linarith
    · rw [htr_id, div_pos_iff_of_pos_right hmd_pos]
      constructor <;> intro h <;> linarith
    · rw [htr_id, div_neg_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith
      · intro h; right; exact ⟨by linarith, hmd_pos⟩
    · intro lam
      unfold SlowFastJacobian2D.charPoly
      rw [hdet]
      push_cast
      ring
  · intro J hdet htr
    refine ⟨?_, ?_, ?_⟩
    · intro ω hω h0
      unfold SlowFastJacobian2D.charPoly at h0
      have him := congr_arg Complex.im h0
      simp [sq] at him
      rcases him with ht | hω0
      · exact htr ht
      · exact hω hω0
    · unfold SlowFastJacobian2D.charPoly; rw [hdet]; simp
    · unfold SlowFastJacobian2D.charPoly; rw [hdet]; push_cast; ring
  · intro J hdet htr lam
    have hpoly : J.charPoly lam = lam ^ 2 := by
      unfold SlowFastJacobian2D.charPoly; rw [hdet, htr]; simp
    exact ⟨hpoly, by rw [hpoly, sq_eq_zero_iff]⟩

/-! ### Theorem Suite 6: `Table S1` vs. `Text S2` Audit & 3-Equilibrium Bistability (Erratum 3) -/

/-- Reduced excitatory residual `F(V_e) = excSteadyResidualG0 p sigma_e V_e (inhRoot p (Q_e(V_e)))`. -/
private def redExcG0 (p : CorticalColumnParams) (σe : ℝ) (hσ : 0 < σe) (Ve : ℝ) : ℝ :=
  excSteadyResidualG0 p σe hσ Ve (inhRoot p (corticalQ (p.excSig σe hσ) Ve))

private lemma continuousOn_redExcG0 (p : CorticalColumnParams) (σe : ℝ) (hσ : 0 < σe)
    (a b : ℝ) : ContinuousOn (redExcG0 p σe hσ) (Set.Icc a b) := by
  unfold redExcG0 excSteadyResidualG0
  have hQe_cont : Continuous (corticalQ (p.excSig σe hσ)) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_corticalQ (p.excSig σe hσ) x).continuousAt
  have hQi_cont : Continuous (corticalQ p.inhSig) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_corticalQ p.inhSig x).continuousAt
  have hVi_cont : ContinuousOn (fun v => inhRoot p (corticalQ (p.excSig σe hσ) v)) (Set.Icc a b) :=
    (continuousOn_inhRoot p).comp hQe_cont.continuousOn
      (fun v _ => (corticalQ_bounds (p.excSig σe hσ) v).1)
  have hQiVi_cont : ContinuousOn (fun v => corticalQ p.inhSig (inhRoot p (corticalQ (p.excSig σe hσ) v)))
      (Set.Icc a b) := hQi_cont.comp_continuousOn hVi_cont
  have h1 : ContinuousOn (fun v : ℝ => -p.gL * (v - p.EL_e)) (Set.Icc a b) := by fun_prop
  have h2 : ContinuousOn (fun v : ℝ => p.N_ee * corticalQ (p.excSig σe hσ) v * (v - p.E_AMPA))
      (Set.Icc a b) :=
    (continuousOn_const.mul hQe_cont.continuousOn).mul (continuousOn_id.sub continuousOn_const)
  have h3 : ContinuousOn
      (fun v : ℝ => p.N_ie * corticalQ p.inhSig (inhRoot p (corticalQ (p.excSig σe hσ) v)) *
        (v - p.E_GABA)) (Set.Icc a b) :=
    (continuousOn_const.mul hQiVi_cont).mul (continuousOn_id.sub continuousOn_const)
  exact (h1.sub h2).sub h3

private lemma tableS1_g0_sign_m66 :
    0 < redExcG0 witnessTableS1 3 (by norm_num) (-66) := by
  have hC := logisticScale_bounds
  -- Bounds on Q_e(-66): arg_e = 2.5 * C in (4.5342, 4.5347)
  have harge_lo : (45342 : ℝ) / 10000 < -logisticScale * ((-66 : ℝ) - -(117 : ℝ) / 2) / 3 := by
    nlinarith
  have harge_hi : -logisticScale * ((-66 : ℝ) - -(117 : ℝ) / 2) / 3 < (45347 : ℝ) / 10000 := by
    nlinarith
  have hexp_e_lo : (9312 : ℝ) / 100 < Real.exp (-logisticScale * ((-66 : ℝ) - -(117 : ℝ) / 2) / 3) := by
    have h1 := exp_gt_decomp 4 (by norm_num) (r := (5342 : ℝ) / 10000) (by norm_num)
    have h2 : Real.exp ((4 : ℕ) + (5342 : ℝ) / 10000) <
        Real.exp (-logisticScale * ((-66 : ℝ) - -(117 : ℝ) / 2) / 3) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    exact lt_trans (lt_trans (by norm_num) h1) h2
  have hexp_e_hi : Real.exp (-logisticScale * ((-66 : ℝ) - -(117 : ℝ) / 2) / 3) < (9326 : ℝ) / 100 := by
    have h1 := exp_lt_decomp 5 (by norm_num) (r := -(4653 : ℝ) / 10000) (by norm_num)
    have h2 : Real.exp (-logisticScale * ((-66 : ℝ) - -(117 : ℝ) / 2) / 3) <
        Real.exp ((5 : ℕ) + -(4653 : ℝ) / 10000) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    exact lt_trans h2 (lt_trans h1 (by norm_num))
  set qe := corticalQ (witnessTableS1.excSig 3 (by norm_num)) (-66)
  have hqe_pos : 0 < qe := (corticalQ_bounds _ _).1
  have hqe_lo : (3 : ℝ) / 100 / (1 + (9326 : ℝ) / 100) < qe := by
    dsimp [qe]; unfold corticalQ CorticalColumnParams.excSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num)
      (by linarith [Real.exp_pos (-logisticScale * ((-66 : ℝ) - -(117 : ℝ) / 2) / 3)]) (by linarith)
  have hqe_hi : qe < (3 : ℝ) / 100 / (1 + (9312 : ℝ) / 100) := by
    dsimp [qe]; unfold corticalQ CorticalColumnParams.excSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  -- Show inhRoot < -65.25 by proving inhSteadyResidual(qe, -65.25) < 0
  set vt : ℝ := -(6525 : ℝ) / 100
  have hargi_lo : (20404 : ℝ) / 10000 < -logisticScale * (vt - -(117 : ℝ) / 2) / 6 := by
    dsimp [vt]; nlinarith
  have hargi_hi : -logisticScale * (vt - -(117 : ℝ) / 2) / 6 < (20406 : ℝ) / 10000 := by
    dsimp [vt]; nlinarith
  have hexp_i_lo : (7693 : ℝ) / 1000 < Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) := by
    have h1 := exp_gt_decomp 2 (by norm_num) (r := (404 : ℝ) / 10000) (by norm_num)
    have h2 : Real.exp ((2 : ℕ) + (404 : ℝ) / 10000) <
        Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  have hexp_i_hi : Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) < (7696 : ℝ) / 1000 := by
    have h1 := exp_lt_decomp 2 (by norm_num) (r := (406 : ℝ) / 10000) (by norm_num)
    have h2 : Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) <
        Real.exp ((2 : ℕ) + (406 : ℝ) / 10000) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  have hqi_lo : (6 : ℝ) / 100 / (1 + (7696 : ℝ) / 1000) < corticalQ witnessTableS1.inhSig vt := by
    unfold corticalQ CorticalColumnParams.inhSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num)
      (by linarith [Real.exp_pos (-logisticScale * (vt - -(117 : ℝ) / 2) / 6)]) (by linarith)
  have hqi_hi : corticalQ witnessTableS1.inhSig vt < (6 : ℝ) / 100 / (1 + (7693 : ℝ) / 1000) := by
    unfold corticalQ CorticalColumnParams.inhSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hinh_neg : inhSteadyResidual witnessTableS1 qe vt < 0 := by
    change -1 * (vt - -64) - 72 * qe * (vt - 0) -
      90 * corticalQ witnessTableS1.inhSig vt * (vt - -70) < 0
    dsimp [vt] at hqi_lo ⊢
    nlinarith
  have hVi_lt : inhRoot witnessTableS1 qe < vt :=
    inhRoot_lt_of_res_neg witnessTableS1 (le_of_lt hqe_pos)
      (by unfold witnessTableS1; dsimp [vt]; norm_num) hinh_neg
  have hQi_lt : corticalQ witnessTableS1.inhSig (inhRoot witnessTableS1 qe) <
      (6 : ℝ) / 100 / (1 + (7693 : ℝ) / 1000) :=
    lt_trans (corticalQ_strictMono witnessTableS1.inhSig hVi_lt) hqi_hi
  unfold redExcG0 excSteadyResidualG0
  change -1 * ((-66 : ℝ) - -66) - 120 * qe * (-66 - 0) -
    90 * corticalQ witnessTableS1.inhSig (inhRoot witnessTableS1 qe) * (-66 - -70) > 0
  nlinarith

private lemma tableS1_g0_sign_m6543 :
    redExcG0 witnessTableS1 3 (by norm_num) (-(6543 : ℝ) / 100) < 0 := by
  have hC := logisticScale_bounds
  set ve : ℝ := -(6543 : ℝ) / 100
  -- arg_e = 2.31 * C in (4.18963, 4.19002)
  have harge_lo : (418963 : ℝ) / 100000 < -logisticScale * (ve - -(117 : ℝ) / 2) / 3 := by
    dsimp [ve]; nlinarith
  have harge_hi : -logisticScale * (ve - -(117 : ℝ) / 2) / 3 < (419002 : ℝ) / 100000 := by
    dsimp [ve]; nlinarith
  have hexp_e_lo : (65998 : ℝ) / 1000 < Real.exp (-logisticScale * (ve - -(117 : ℝ) / 2) / 3) := by
    have h1 := exp_gt_decomp 4 (by norm_num) (r := (18963 : ℝ) / 100000) (by norm_num)
    have h2 : Real.exp ((4 : ℕ) + (18963 : ℝ) / 100000) <
        Real.exp (-logisticScale * (ve - -(117 : ℝ) / 2) / 3) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  have hexp_e_hi : Real.exp (-logisticScale * (ve - -(117 : ℝ) / 2) / 3) < (66025 : ℝ) / 1000 := by
    have h1 := exp_lt_decomp 4 (by norm_num) (r := (19002 : ℝ) / 100000) (by norm_num)
    have h2 : Real.exp (-logisticScale * (ve - -(117 : ℝ) / 2) / 3) <
        Real.exp ((4 : ℕ) + (19002 : ℝ) / 100000) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  set qe := corticalQ (witnessTableS1.excSig 3 (by norm_num)) ve
  have hqe_pos : 0 < qe := (corticalQ_bounds _ _).1
  have hqe_lo : (3 : ℝ) / 100 / (1 + (66025 : ℝ) / 1000) < qe := by
    dsimp [qe]; unfold corticalQ CorticalColumnParams.excSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num)
      (by linarith [Real.exp_pos (-logisticScale * (ve - -(117 : ℝ) / 2) / 3)]) (by linarith)
  have hqe_hi : qe < (3 : ℝ) / 100 / (1 + (65998 : ℝ) / 1000) := by
    dsimp [qe]; unfold corticalQ CorticalColumnParams.excSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  -- Show inhRoot > -65.095 by proving inhSteadyResidual(qe, -65.095) > 0
  set vt : ℝ := -(65095 : ℝ) / 1000
  have hargi_lo : (199355 : ℝ) / 100000 < -logisticScale * (vt - -(117 : ℝ) / 2) / 6 := by
    dsimp [vt]; nlinarith
  have hargi_hi : -logisticScale * (vt - -(117 : ℝ) / 2) / 6 < (199374 : ℝ) / 100000 := by
    dsimp [vt]; nlinarith
  have hexp_i_lo : (731 : ℝ) / 100 < Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) := by
    have h1 := exp_gt_decomp 1 (by norm_num) (r := (99355 : ℝ) / 100000) (by norm_num)
    have h2 : Real.exp ((1 : ℕ) + (99355 : ℝ) / 100000) <
        Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  have hexp_i_hi : Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) < (7344 : ℝ) / 1000 := by
    have h1 := exp_lt_decomp 2 (by norm_num) (r := -(626 : ℝ) / 100000) (by norm_num)
    have h2 : Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) <
        Real.exp ((2 : ℕ) + -(626 : ℝ) / 100000) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  have hqi_lo : (6 : ℝ) / 100 / (1 + (7344 : ℝ) / 1000) < corticalQ witnessTableS1.inhSig vt := by
    unfold corticalQ CorticalColumnParams.inhSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num)
      (by linarith [Real.exp_pos (-logisticScale * (vt - -(117 : ℝ) / 2) / 6)]) (by linarith)
  have hqi_hi : corticalQ witnessTableS1.inhSig vt < (6 : ℝ) / 100 / (1 + (731 : ℝ) / 100) := by
    unfold corticalQ CorticalColumnParams.inhSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hinh_pos : 0 < inhSteadyResidual witnessTableS1 qe vt := by
    change 0 < -1 * (vt - -64) - 72 * qe * (vt - 0) -
      90 * corticalQ witnessTableS1.inhSig vt * (vt - -70)
    dsimp [vt] at hqi_hi ⊢
    nlinarith
  have hVi_gt : vt < inhRoot witnessTableS1 qe :=
    inhRoot_gt_of_res_pos witnessTableS1 (le_of_lt hqe_pos)
      (by unfold witnessTableS1; dsimp [vt]; norm_num) hinh_pos
  have hQi_gt : (6 : ℝ) / 100 / (1 + (7344 : ℝ) / 1000) <
      corticalQ witnessTableS1.inhSig (inhRoot witnessTableS1 qe) :=
    lt_trans hqi_lo (corticalQ_strictMono witnessTableS1.inhSig hVi_gt)
  unfold redExcG0 excSteadyResidualG0
  change -1 * (ve - -66) - 120 * qe * (ve - 0) -
    90 * corticalQ witnessTableS1.inhSig (inhRoot witnessTableS1 qe) * (ve - -70) < 0
  dsimp [ve] at hqe_hi ⊢
  nlinarith

private lemma tableS1_g0_sign_m64 :
    0 < redExcG0 witnessTableS1 3 (by norm_num) (-64) := by
  have hC := logisticScale_bounds
  -- arg_e = (11/6) * C in (3.3251, 3.3255)
  have harge_lo : (33251 : ℝ) / 10000 < -logisticScale * ((-64 : ℝ) - -(117 : ℝ) / 2) / 3 := by
    nlinarith
  have harge_hi : -logisticScale * ((-64 : ℝ) - -(117 : ℝ) / 2) / 3 < (33255 : ℝ) / 10000 := by
    nlinarith
  have hexp_e_lo : (2779 : ℝ) / 100 < Real.exp (-logisticScale * ((-64 : ℝ) - -(117 : ℝ) / 2) / 3) := by
    have h1 := exp_gt_decomp 3 (by norm_num) (r := (3251 : ℝ) / 10000) (by norm_num)
    have h2 : Real.exp ((3 : ℕ) + (3251 : ℝ) / 10000) <
        Real.exp (-logisticScale * ((-64 : ℝ) - -(117 : ℝ) / 2) / 3) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  have hexp_e_hi : Real.exp (-logisticScale * ((-64 : ℝ) - -(117 : ℝ) / 2) / 3) < (2782 : ℝ) / 100 := by
    have h1 := exp_lt_decomp 3 (by norm_num) (r := (3255 : ℝ) / 10000) (by norm_num)
    have h2 : Real.exp (-logisticScale * ((-64 : ℝ) - -(117 : ℝ) / 2) / 3) <
        Real.exp ((3 : ℕ) + (3255 : ℝ) / 10000) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  set qe := corticalQ (witnessTableS1.excSig 3 (by norm_num)) (-64)
  have hqe_pos : 0 < qe := (corticalQ_bounds _ _).1
  have hqe_lo : (3 : ℝ) / 100 / (1 + (2782 : ℝ) / 100) < qe := by
    dsimp [qe]; unfold corticalQ CorticalColumnParams.excSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num)
      (by linarith [Real.exp_pos (-logisticScale * ((-64 : ℝ) - -(117 : ℝ) / 2) / 3)]) (by linarith)
  have hqe_hi : qe < (3 : ℝ) / 100 / (1 + (2779 : ℝ) / 100) := by
    dsimp [qe]; unfold corticalQ CorticalColumnParams.excSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  -- Show inhRoot < -63.5 by proving inhSteadyResidual(qe, -63.5) < 0
  set vt : ℝ := -(635 : ℝ) / 10
  have hargi_lo : (1511 : ℝ) / 1000 < -logisticScale * (vt - -(117 : ℝ) / 2) / 6 := by
    dsimp [vt]; nlinarith
  have hargi_hi : -logisticScale * (vt - -(117 : ℝ) / 2) / 6 < (1512 : ℝ) / 1000 := by
    dsimp [vt]; nlinarith
  have hexp_i_lo : (452 : ℝ) / 100 < Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) := by
    have h1 := exp_gt_decomp 1 (by norm_num) (r := (511 : ℝ) / 1000) (by norm_num)
    have h2 : Real.exp ((1 : ℕ) + (511 : ℝ) / 1000) <
        Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  have hexp_i_hi : Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) < (455 : ℝ) / 100 := by
    have h1 := exp_lt_decomp 2 (by norm_num) (r := -(488 : ℝ) / 1000) (by norm_num)
    have h2 : Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) <
        Real.exp ((2 : ℕ) + -(488 : ℝ) / 1000) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  have hqi_lo : (6 : ℝ) / 100 / (1 + (455 : ℝ) / 100) < corticalQ witnessTableS1.inhSig vt := by
    unfold corticalQ CorticalColumnParams.inhSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num)
      (by linarith [Real.exp_pos (-logisticScale * (vt - -(117 : ℝ) / 2) / 6)]) (by linarith)
  have hqi_hi : corticalQ witnessTableS1.inhSig vt < (6 : ℝ) / 100 / (1 + (452 : ℝ) / 100) := by
    unfold corticalQ CorticalColumnParams.inhSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
  have hinh_neg : inhSteadyResidual witnessTableS1 qe vt < 0 := by
    change -1 * (vt - -64) - 72 * qe * (vt - 0) -
      90 * corticalQ witnessTableS1.inhSig vt * (vt - -70) < 0
    dsimp [vt] at hqi_lo ⊢
    nlinarith
  have hVi_lt : inhRoot witnessTableS1 qe < vt :=
    inhRoot_lt_of_res_neg witnessTableS1 (le_of_lt hqe_pos)
      (by unfold witnessTableS1; dsimp [vt]; norm_num) hinh_neg
  have hQi_lt : corticalQ witnessTableS1.inhSig (inhRoot witnessTableS1 qe) <
      (6 : ℝ) / 100 / (1 + (452 : ℝ) / 100) :=
    lt_trans (corticalQ_strictMono witnessTableS1.inhSig hVi_lt) hqi_hi
  unfold redExcG0 excSteadyResidualG0
  change -1 * ((-64 : ℝ) - -66) - 120 * qe * (-64 - 0) -
    90 * corticalQ witnessTableS1.inhSig (inhRoot witnessTableS1 qe) * (-64 - -70) > 0
  nlinarith

private lemma tableS1_g0_sign_m40 :
    redExcG0 witnessTableS1 3 (by norm_num) (-40) < 0 := by
  have hC := logisticScale_bounds
  -- arg_e < -10 => exp(arg_e) < exp(-10) < 1/100 => Q_e(-40) > 0.029
  have harge_hi : -logisticScale * ((-40 : ℝ) - -(117 : ℝ) / 2) / 3 < -10 := by nlinarith
  have hexp_10 : (100 : ℝ) < Real.exp 10 := by
    have h1 := exp_gt_decomp 10 (by norm_num) (r := 0) (by norm_num)
    norm_num at h1; linarith
  have hexp_e_hi : Real.exp (-logisticScale * ((-40 : ℝ) - -(117 : ℝ) / 2) / 3) < (1 : ℝ) / 100 := by
    have h1 : Real.exp (-logisticScale * ((-40 : ℝ) - -(117 : ℝ) / 2) / 3) < Real.exp (-10) :=
      Real.exp_lt_exp.mpr harge_hi
    rw [Real.exp_neg] at h1
    have h2 : (Real.exp 10)⁻¹ < (100 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp_10
    linarith
  set qe := corticalQ (witnessTableS1.excSig 3 (by norm_num)) (-40)
  have hqe_pos : 0 < qe := (corticalQ_bounds _ _).1
  have hqe_hi : qe < (3 : ℝ) / 100 := (corticalQ_bounds _ _).2
  have hqe_lo : (29 : ℝ) / 1000 < qe := by
    have h1 : (3 : ℝ) / 100 / (1 + (1 : ℝ) / 100) < qe := by
      dsimp [qe]; unfold corticalQ CorticalColumnParams.excSig witnessTableS1
      exact div_lt_div_of_pos_left (by norm_num)
        (by linarith [Real.exp_pos (-logisticScale * ((-40 : ℝ) - -(117 : ℝ) / 2) / 3)]) (by linarith)
    linarith
  -- Show inhRoot > -52.5 using trivial Q_i(-52.5) < 0.06
  set vt : ℝ := -(105 : ℝ) / 2
  have hqi_ub : corticalQ witnessTableS1.inhSig vt < (6 : ℝ) / 100 :=
    (corticalQ_bounds witnessTableS1.inhSig vt).2
  have hinh_pos : 0 < inhSteadyResidual witnessTableS1 qe vt := by
    change 0 < -1 * (vt - -64) - 72 * qe * (vt - 0) -
      90 * corticalQ witnessTableS1.inhSig vt * (vt - -70)
    dsimp [vt] at hqi_ub ⊢
    nlinarith
  have hVi_gt : vt < inhRoot witnessTableS1 qe :=
    inhRoot_gt_of_res_pos witnessTableS1 (le_of_lt hqe_pos)
      (by unfold witnessTableS1; dsimp [vt]; norm_num) hinh_pos
  -- Bound Q_i(-52.5) from below: arg_i = -C < -1.8 => exp(-C) < 1/6 => Q_i(-52.5) > 0.06 * 6/7
  have hargi_hi : -logisticScale * (vt - -(117 : ℝ) / 2) / 6 < -((18 : ℝ) / 10) := by
    dsimp [vt]; nlinarith
  have hexp_18 : (6 : ℝ) < Real.exp ((18 : ℝ) / 10) := by
    have h1 := exp_gt_decomp 1 (by norm_num) (r := (8 : ℝ) / 10) (by norm_num)
    norm_num at h1; linarith
  have hexp_i_hi : Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) < (1 : ℝ) / 6 := by
    have h1 : Real.exp (-logisticScale * (vt - -(117 : ℝ) / 2) / 6) < Real.exp (-((18 : ℝ) / 10)) :=
      Real.exp_lt_exp.mpr hargi_hi
    rw [Real.exp_neg] at h1
    have h2 : (Real.exp ((18 : ℝ) / 10))⁻¹ < (6 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp_18
    linarith
  have hqi_lo : (6 : ℝ) / 100 / (1 + (1 : ℝ) / 6) < corticalQ witnessTableS1.inhSig vt := by
    unfold corticalQ CorticalColumnParams.inhSig witnessTableS1
    exact div_lt_div_of_pos_left (by norm_num)
      (by linarith [Real.exp_pos (-logisticScale * (vt - -(117 : ℝ) / 2) / 6)]) (by linarith)
  have hQi_gt : (6 : ℝ) / 100 / (1 + (1 : ℝ) / 6) <
      corticalQ witnessTableS1.inhSig (inhRoot witnessTableS1 qe) :=
    lt_trans hqi_lo (corticalQ_strictMono witnessTableS1.inhSig hVi_gt)
  unfold redExcG0 excSteadyResidualG0
  change -1 * ((-40 : ℝ) - -66) - 120 * qe * (-40 - 0) -
    90 * corticalQ witnessTableS1.inhSig (inhRoot witnessTableS1 qe) * (-40 - -70) < 0
  nlinarith

/-- **Suite 6 (`Verbatim Erratum 3`; `Table S1`, `Text S2`, Figs. 2 & 3a)**:
    Verifies all 4 verbatim numerical parameter discrepancies between `Table S1` (cited in Fig. 2)
    and `Text S2` (the actual XPPaut script that generated Figs. 2-3), AND machine-verifiably proves
    via analytic interval arithmetic and the Intermediate Value Theorem that `Table S1` admits at
    least THREE strictly distinct equilibria (`V1 in (-66, -65.43)`, `V2 in (-65.43, -64)`,
    `V3 in (-64, -40)`) already at `sigma_e = 3 mV, g_KNa = 0` — directly contradicting Figure 3(a)'s
    monostable Region I on `g_KNa in [0, 0.664)`. -/
theorem solution_table_s1_vs_text_s2_bistability_erratum3 :
    -- Exact 4 parameter discrepancies between Table S1 and Text S2
    (witnessTableS1.EL_e = -66 ∧ witnessTextS2.EL_e = -64 ∧
      witnessTextS2.EL_e - witnessTableS1.EL_e = 2 ∧
      witnessTableS1.N_ei = 72 ∧ witnessTextS2.N_ei = 70 ∧
      witnessTableS1.gamma_i = (586 : ℝ) / 10000 ∧ witnessTextS2.gamma_i = (58 : ℝ) / 1000 ∧
      witnessTableS1.tau_Na = 1 ∧ witnessTextS2.tau_Na = (13 : ℝ) / 10) ∧
    -- Machine-verified proof of 3 strictly distinct equilibria for Table S1 at sigma_e = 3, g_KNa = 0
    (∃ V1 V2 V3 Vi1 Vi2 Vi3 : ℝ,
      -66 < V1 ∧ V1 < -(6543 : ℝ) / 100 ∧
      -(6543 : ℝ) / 100 < V2 ∧ V2 < -64 ∧
      -64 < V3 ∧ V3 < -40 ∧
      IsCorticalEquilibriumG0 witnessTableS1 3 (by norm_num) V1 Vi1 ∧
      IsCorticalEquilibriumG0 witnessTableS1 3 (by norm_num) V2 Vi2 ∧
      IsCorticalEquilibriumG0 witnessTableS1 3 (by norm_num) V3 Vi3) := by
  refine ⟨?_, ?_⟩
  · unfold witnessTableS1 witnessTextS2; norm_num
  · have h66 := tableS1_g0_sign_m66
    have h6543 := tableS1_g0_sign_m6543
    have h64 := tableS1_g0_sign_m64
    have h40 := tableS1_g0_sign_m40
    have hc1 := continuousOn_redExcG0 witnessTableS1 3 (by norm_num) (-66) (-(6543 : ℝ) / 100)
    have hc2 := continuousOn_redExcG0 witnessTableS1 3 (by norm_num) (-(6543 : ℝ) / 100) (-64)
    have hc3 := continuousOn_redExcG0 witnessTableS1 3 (by norm_num) (-64) (-40)
    obtain ⟨V1, hV1_mem, hV1_eq⟩ :=
      intermediate_value_Icc' (by norm_num : (-66 : ℝ) ≤ -(6543 : ℝ) / 100) hc1
        ⟨le_of_lt h6543, le_of_lt h66⟩
    obtain ⟨V2, hV2_mem, hV2_eq⟩ :=
      intermediate_value_Icc (by norm_num : -(6543 : ℝ) / 100 ≤ (-64 : ℝ)) hc2
        ⟨le_of_lt h6543, le_of_lt h64⟩
    obtain ⟨V3, hV3_mem, hV3_eq⟩ :=
      intermediate_value_Icc' (by norm_num : (-64 : ℝ) ≤ (-40 : ℝ)) hc3
        ⟨le_of_lt h40, le_of_lt h64⟩
    have hV1_lt1 : -66 < V1 := lt_of_le_of_ne hV1_mem.1 (by rintro rfl; linarith)
    have hV1_lt2 : V1 < -(6543 : ℝ) / 100 := lt_of_le_of_ne hV1_mem.2 (by rintro rfl; linarith)
    have hV2_lt1 : -(6543 : ℝ) / 100 < V2 := lt_of_le_of_ne hV2_mem.1 (by rintro rfl; linarith)
    have hV2_lt2 : V2 < -64 := lt_of_le_of_ne hV2_mem.2 (by rintro rfl; linarith)
    have hV3_lt1 : -64 < V3 := lt_of_le_of_ne hV3_mem.1 (by rintro rfl; linarith)
    have hV3_lt2 : V3 < -40 := lt_of_le_of_ne hV3_mem.2 (by rintro rfl; linarith)
    set Vi1 := inhRoot witnessTableS1 (corticalQ (witnessTableS1.excSig 3 (by norm_num)) V1)
    set Vi2 := inhRoot witnessTableS1 (corticalQ (witnessTableS1.excSig 3 (by norm_num)) V2)
    set Vi3 := inhRoot witnessTableS1 (corticalQ (witnessTableS1.excSig 3 (by norm_num)) V3)
    refine ⟨V1, V2, V3, Vi1, Vi2, Vi3, hV1_lt1, hV1_lt2, hV2_lt1, hV2_lt2, hV3_lt1, hV3_lt2,
      ?_, ?_, ?_⟩
    · exact ⟨(inhRoot_spec witnessTableS1 (le_of_lt (corticalQ_bounds _ _).1)).2.2.2, hV1_eq⟩
    · exact ⟨(inhRoot_spec witnessTableS1 (le_of_lt (corticalQ_bounds _ _).1)).2.2.2, hV2_eq⟩
    · exact ⟨(inhRoot_spec witnessTableS1 (le_of_lt (corticalQ_bounds _ _).1)).2.2.2, hV3_eq⟩

/-! ### Theorem Suite 7: Concrete Wake/N2/N3 Sleep-Route Witnesses & `Figure 5` Audit (Erratum 4) -/

/-- Reduced full excitatory residual (with `I_KNa` at `[Na]*(Q_e(V_e))` and `V_i*(Q_e(V_e))`). -/
private def redExcFull (p : CorticalColumnParams) (σe : ℝ) (hσ : 0 < σe) (gKNa Ve : ℝ) : ℝ :=
  excSteadyResidual p σe hσ gKNa Ve
    (inhRoot p (corticalQ (p.excSig σe hσ) Ve))
    (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) Ve))

private lemma continuousOn_redExcFull (p : CorticalColumnParams) (σe : ℝ) (hσ : 0 < σe)
    (hns : naNonSaturating p.naParams) (gKNa a b : ℝ) :
    ContinuousOn (redExcFull p σe hσ gKNa) (Set.Icc a b) := by
  unfold redExcFull excSteadyResidual excMembraneRHS
  have hQe_cont : Continuous (corticalQ (p.excSig σe hσ)) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_corticalQ (p.excSig σe hσ) x).continuousAt
  have hQi_cont : Continuous (corticalQ p.inhSig) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_corticalQ p.inhSig x).continuousAt
  have hVi_cont : ContinuousOn (fun v => inhRoot p (corticalQ (p.excSig σe hσ) v)) (Set.Icc a b) :=
    (continuousOn_inhRoot p).comp hQe_cont.continuousOn
      (fun v _ => (corticalQ_bounds (p.excSig σe hσ) v).1)
  have hQiVi_cont :
      ContinuousOn (fun v => corticalQ p.inhSig (inhRoot p (corticalQ (p.excSig σe hσ) v)))
        (Set.Icc a b) := hQi_cont.comp_continuousOn hVi_cont
  have hr_cont : Continuous (fun v => naTargetFrac p.naParams (corticalQ (p.excSig σe hσ) v)) := by
    unfold naTargetFrac; fun_prop
  have hr_pos_lt1 : ∀ v : ℝ,
      0 < naTargetFrac p.naParams (corticalQ (p.excSig σe hσ) v) ∧
      naTargetFrac p.naParams (corticalQ (p.excSig σe hσ) v) < 1 := by
    intro v
    have hqb := corticalQ_bounds (p.excSig σe hσ) v
    have hpeq := naPumpEqFrac_bounds p.naParams
    constructor
    · unfold naTargetFrac
      have : 0 ≤ p.naParams.alphaNa * corticalQ (p.excSig σe hσ) v / p.naParams.Rpump := by
        have := p.naParams.alphaNa_pos; have := p.naParams.Rpump_pos; have := hqb.1; positivity
      linarith
    · unfold naNonSaturating naTargetFrac at *
      have h1 : p.naParams.alphaNa * corticalQ (p.excSig σe hσ) v / p.naParams.Rpump <
          p.naParams.alphaNa * p.naParams.QmaxE / p.naParams.Rpump :=
        div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left hqb.2 p.naParams.alphaNa_pos) p.naParams.Rpump_pos
      linarith
  have hna_cont : Continuous (fun v => naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) v)) := by
    unfold naEqOfRate
    have hratio : Continuous
        (fun v => naTargetFrac p.naParams (corticalQ (p.excSig σe hσ) v) /
          (1 - naTargetFrac p.naParams (corticalQ (p.excSig σe hσ) v))) :=
      hr_cont.div (continuous_const.sub hr_cont)
        (fun v => ne_of_gt (sub_pos.mpr (hr_pos_lt1 v).2))
    exact continuous_const.mul (hratio.rpow_const (fun v => Or.inr (by norm_num)))
  have hw_cont : Continuous
      (fun v => wNaReg (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) v))) := by
    unfold wNaReg
    have hpow : Continuous
        (fun v => (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) v)) ^ wNaHill) :=
      hna_cont.rpow_const (fun _ => Or.inr (by unfold wNaHill; norm_num))
    refine (continuous_const.mul hpow).div (hpow.add continuous_const) ?_
    intro v
    have hna_nn : 0 ≤ naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) v) := by
      have h1 := (naEqOfRate_cube p.naParams (le_of_lt (corticalQ_bounds _ v).1)
        (hr_pos_lt1 v).2).1
      exact le_of_lt h1
    have h1 : 0 ≤ (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) v)) ^ wNaHill :=
      Real.rpow_nonneg hna_nn _
    have h2 : 0 < wNaHalf ^ wNaHill := Real.rpow_pos_of_pos (by unfold wNaHalf; norm_num) _
    linarith
  have h1 : ContinuousOn (fun v : ℝ => -p.gL * (v - p.EL_e)) (Set.Icc a b) := by fun_prop
  have h2 : ContinuousOn (fun v : ℝ => p.N_ee * corticalQ (p.excSig σe hσ) v * (v - p.E_AMPA))
      (Set.Icc a b) :=
    (continuousOn_const.mul hQe_cont.continuousOn).mul (continuousOn_id.sub continuousOn_const)
  have h3 : ContinuousOn
      (fun v : ℝ => p.N_ie * corticalQ p.inhSig (inhRoot p (corticalQ (p.excSig σe hσ) v)) *
        (v - p.E_GABA)) (Set.Icc a b) :=
    (continuousOn_const.mul hQiVi_cont).mul (continuousOn_id.sub continuousOn_const)
  have h4 : ContinuousOn
      (fun v : ℝ => p.tau_e / p.Cm * gKNa *
        wNaReg (naEqOfRate p.naParams (corticalQ (p.excSig σe hσ) v)) * (v - p.E_K))
      (Set.Icc a b) :=
    (continuousOn_const.mul hw_cont.continuousOn).mul (continuousOn_id.sub continuousOn_const)
  exact ((h1.sub h2).sub h3).sub h4

private lemma textS2_na_nonSaturating : naNonSaturating witnessTextS2.naParams := by
  unfold naNonSaturating naTargetFrac naPumpEqFrac CorticalColumnParams.naParams witnessTextS2
  norm_num

private lemma textS2_N2_active_bounds :
    0 < redExcFull witnessTextS2 witnessN2Point.sigma_e witnessN2Point.sigma_e_pos
        witnessN2Point.g_KNa (-(117 : ℝ) / 2) ∧
    redExcFull witnessTextS2 witnessN2Point.sigma_e witnessN2Point.sigma_e_pos
        witnessN2Point.g_KNa (-40) < 0 := by
  have hC := logisticScale_bounds
  have hns := textS2_na_nonSaturating
  constructor
  · -- At V_e = -58.5: Q_e = 0.015 exact, Na* < 16, w(Na*) < 17/1000, worst-case Q_i < 0.06
    have hQe : corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos)
        (-(117 : ℝ) / 2) = (3 : ℝ) / 200 := by
      unfold corticalQ CorticalColumnParams.excSig witnessTextS2 witnessN2Point
      simp; norm_num
    have hna_spec := naEqOfRate_cube witnessTextS2.naParams (q := (3 : ℝ) / 200) (by norm_num)
      (by unfold naTargetFrac naPumpEqFrac CorticalColumnParams.naParams witnessTextS2; norm_num)
    have hna_lt16 : naEqOfRate witnessTextS2.naParams ((3 : ℝ) / 200) < 16 := by
      have hcube : (naEqOfRate witnessTextS2.naParams ((3 : ℝ) / 200)) ^ 3 < 16 ^ 3 := by
        rw [hna_spec.2.1]
        unfold naTargetFrac naPumpEqFrac CorticalColumnParams.naParams witnessTextS2
        norm_num
      by_contra hge; push Not at hge
      have : (16 : ℝ) ^ 3 ≤ (naEqOfRate witnessTextS2.naParams ((3 : ℝ) / 200)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have hw_lt : wNaReg (naEqOfRate witnessTextS2.naParams ((3 : ℝ) / 200)) < (17 : ℝ) / 1000 :=
      lt_trans (wNaReg_strictMonoOn (le_of_lt hna_spec.1) (by norm_num) hna_lt16)
        (wNaReg_lt_of_pow7 (by norm_num) (by norm_num) (by unfold wNaMax; norm_num)
          (by unfold wNaHalf wNaMax; norm_num))
    have hQi_lt : corticalQ witnessTextS2.inhSig
        (inhRoot witnessTextS2 (corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e
          witnessN2Point.sigma_e_pos) (-(117 : ℝ) / 2))) < (6 : ℝ) / 100 :=
      (corticalQ_bounds witnessTextS2.inhSig _).2
    unfold redExcFull excSteadyResidual excMembraneRHS
    rw [hQe]
    change -1 * (-(117 : ℝ) / 2 - -64) - 120 * ((3 : ℝ) / 200) * (-(117 : ℝ) / 2 - 0) -
      90 * corticalQ witnessTextS2.inhSig (inhRoot witnessTextS2 ((3 : ℝ) / 200)) *
        (-(117 : ℝ) / 2 - -70) -
      30 / 1 * (133 / 100) * wNaReg (naEqOfRate witnessTextS2.naParams ((3 : ℝ) / 200)) *
        (-(117 : ℝ) / 2 - -100) > 0
    rw [hQe] at hQi_lt
    nlinarith
  · -- At V_e = -40: arg_e < -7 => exp < 1/100 => Q_e > 0.029 => Na* > 26 => w(Na*) > 0.07
    have harge_hi : -logisticScale * ((-40 : ℝ) - -(117 : ℝ) / 2) / ((23 : ℝ) / 5) < -7 := by
      nlinarith
    have hexp_7 : (100 : ℝ) < Real.exp 7 := by
      have h1 := exp_gt_decomp 7 (by norm_num) (r := 0) (by norm_num)
      norm_num at h1; linarith
    have hexp_e_hi : Real.exp (-logisticScale * ((-40 : ℝ) - -(117 : ℝ) / 2) / ((23 : ℝ) / 5)) <
        (1 : ℝ) / 100 := by
      have h1 := Real.exp_lt_exp.mpr harge_hi
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp 7)⁻¹ < (100 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) hexp_7
      linarith
    set qe := corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) (-40)
    have hqe_lo : (29 : ℝ) / 1000 < qe := by
      have h1 : (3 : ℝ) / 100 / (1 + (1 : ℝ) / 100) < qe := by
        dsimp [qe]; unfold corticalQ CorticalColumnParams.excSig witnessTextS2 witnessN2Point
        dsimp only
        exact div_lt_div_of_pos_left (by norm_num)
          (by linarith [Real.exp_pos (-logisticScale * ((-40 : ℝ) - -(117 : ℝ) / 2) / ((23 : ℝ) / 5))])
          (by linarith)
      linarith
    have hqe_hi : qe < (3 : ℝ) / 100 := (corticalQ_bounds _ _).2
    have hna26_spec := naEqOfRate_cube witnessTextS2.naParams (q := (29 : ℝ) / 1000) (by norm_num)
      (by unfold naTargetFrac naPumpEqFrac CorticalColumnParams.naParams witnessTextS2; norm_num)
    have hna26_gt : 26 < naEqOfRate witnessTextS2.naParams ((29 : ℝ) / 1000) := by
      have hcube : (26 : ℝ) ^ 3 < (naEqOfRate witnessTextS2.naParams ((29 : ℝ) / 1000)) ^ 3 := by
        rw [hna26_spec.2.1]
        unfold naTargetFrac naPumpEqFrac CorticalColumnParams.naParams witnessTextS2
        norm_num
      by_contra hle; push Not at hle
      have : (naEqOfRate witnessTextS2.naParams ((29 : ℝ) / 1000)) ^ 3 ≤ (26 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt hna26_spec.1) hle 3
      linarith
    have hna_gt : 26 < naEqOfRate witnessTextS2.naParams qe := by
      have hmono_na := (solution_na_homeostasis_ikna_and_erratum2.2.2.1 witnessTextS2.naParams hns
        ((29 : ℝ) / 1000) qe (by norm_num) hqe_lo (le_of_lt hqe_hi))
      linarith
    have hw_gt : (7 : ℝ) / 100 < wNaReg (naEqOfRate witnessTextS2.naParams qe) :=
      lt_trans
        (wNaReg_gt_of_pow7 (by norm_num) (by norm_num) (by unfold wNaMax; norm_num)
          (by unfold wNaHalf wNaMax; norm_num))
        (wNaReg_strictMonoOn (by norm_num) (Set.mem_Ici.mpr (by linarith)) hna_gt)
    have hQi_pos : 0 < corticalQ witnessTextS2.inhSig (inhRoot witnessTextS2 qe) :=
      (corticalQ_bounds witnessTextS2.inhSig _).1
    unfold redExcFull excSteadyResidual excMembraneRHS
    change -1 * ((-40 : ℝ) - -64) - 120 * qe * (-40 - 0) -
      90 * corticalQ witnessTextS2.inhSig (inhRoot witnessTextS2 qe) * (-40 - -70) -
      30 / 1 * (133 / 100) * wNaReg (naEqOfRate witnessTextS2.naParams qe) * (-40 - -100) < 0
    nlinarith

private lemma textS2_N2_no_silent_eq_below_m70 :
    ∀ Ve Vi na : ℝ, -100 < Ve → Ve ≤ -70 →
      ¬ IsCorticalEquilibrium witnessTextS2 witnessN2Point.sigma_e witnessN2Point.sigma_e_pos
          witnessN2Point.g_KNa Ve Vi na := by
  intro Ve Vi na hVe_gt hVe_le ⟨hna_pos, _hinh, hnadot, hexc⟩
  have hC := logisticScale_bounds
  -- For Ve <= -70, Q_e(Ve) <= Q_e(-70) < 0.00034 => Na* < 10 => w(Na*) < 33/10000
  have hQe_le : corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) Ve ≤
      corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) (-70) := by
    rcases eq_or_lt_of_le hVe_le with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (corticalQ_strictMono _ hlt)
  have harg_lo : (453 : ℝ) / 100 < -logisticScale * ((-70 : ℝ) - -(117 : ℝ) / 2) / ((23 : ℝ) / 5) := by
    nlinarith
  have hexp_lo : (92 : ℝ) < Real.exp (-logisticScale * ((-70 : ℝ) - -(117 : ℝ) / 2) / ((23 : ℝ) / 5)) := by
    have h1 := exp_gt_decomp 4 (by norm_num) (r := (53 : ℝ) / 100) (by norm_num)
    have h2 : Real.exp ((4 : ℕ) + (53 : ℝ) / 100) <
        Real.exp (-logisticScale * ((-70 : ℝ) - -(117 : ℝ) / 2) / ((23 : ℝ) / 5)) :=
      Real.exp_lt_exp.mpr (by norm_num; linarith)
    norm_num at h1; linarith
  have hQe_lt : corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) Ve <
      (34 : ℝ) / 100000 := by
    have h1 : corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) (-70) <
        (3 : ℝ) / 100 / (1 + 92) := by
      unfold corticalQ CorticalColumnParams.excSig witnessTextS2 witnessN2Point
      dsimp only
      exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
    linarith
  -- From naDot = 0, naPump na = 2 * Q_e(Ve) < 2 * 0.00034 < naPump 10 => na < 10
  have hna_lt10 : na < 10 := by
    unfold naDot at hnadot
    have hpump_eq : naPump witnessTextS2.naParams na =
        witnessTextS2.naParams.alphaNa *
          corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) Ve := by
      have hnum := (div_eq_zero_iff.mp hnadot).resolve_right (ne_of_gt witnessTextS2.naParams.tauNa_pos)
      linarith
    have hpump10 : witnessTextS2.naParams.alphaNa * ((34 : ℝ) / 100000) <
        naPump witnessTextS2.naParams 10 := by
      unfold naPump naPumpEqFrac CorticalColumnParams.naParams witnessTextS2
      norm_num
    have hpump_lt : naPump witnessTextS2.naParams na < naPump witnessTextS2.naParams 10 := by
      have h2 : witnessTextS2.naParams.alphaNa *
          corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) Ve <
          witnessTextS2.naParams.alphaNa * ((34 : ℝ) / 100000) :=
        mul_lt_mul_of_pos_left hQe_lt witnessTextS2.naParams.alphaNa_pos
      linarith
    by_contra hge; push Not at hge
    have : naPump witnessTextS2.naParams 10 ≤ naPump witnessTextS2.naParams na := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · rw [heq]
      · exact le_of_lt (naPump_strictMonoOn witnessTextS2.naParams (by norm_num) (le_of_lt hna_pos) hlt)
    linarith
  have hw_lt : wNaReg na < (33 : ℝ) / 10000 :=
    lt_trans (wNaReg_strictMonoOn (le_of_lt hna_pos) (by norm_num) hna_lt10)
      (wNaReg_lt_of_pow7 (by norm_num) (by norm_num) (by unfold wNaMax; norm_num)
        (by unfold wNaHalf wNaMax; norm_num))
  have hQe_pos : 0 < corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) Ve :=
    (corticalQ_bounds _ _).1
  have hQi_pos : 0 < corticalQ witnessTextS2.inhSig Vi := (corticalQ_bounds _ _).1
  -- Check each term: leak >= 6, exc > 0, inh >= 0, adapt < 30 * 1.33 * 0.0033 * 30 = 3.9501 < 6
  have h1 : 6 ≤ -(1 : ℝ) * (Ve - -64) := by linarith
  have h2 : 0 < -120 *
      corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) Ve *
        (Ve - 0) := by
    have : Ve < 0 := by linarith
    nlinarith
  have h3 : 0 ≤ -90 * corticalQ witnessTextS2.inhSig Vi * (Ve - -70) := by
    have : Ve - -70 ≤ 0 := by linarith
    nlinarith
  have h4 : (30 : ℝ) / 1 * ((133 : ℝ) / 100) * wNaReg na * (Ve - -100) < 4 := by
    have hV0 : 0 < Ve - -100 := by linarith
    have hV30 : Ve - -100 ≤ 30 := by linarith
    have hw_nn : 0 ≤ wNaReg na := (solution_na_homeostasis_ikna_and_erratum2.2.2.2.2.1.2.2.2.1 na
      (le_of_lt hna_pos)).1
    nlinarith
  change -1 * (Ve - -64) -
    120 * corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) Ve *
      (Ve - 0) -
    90 * corticalQ witnessTextS2.inhSig Vi * (Ve - -70) -
    30 / 1 * (133 / 100) * wNaReg na * (Ve - -100) = 0 at hexc
  linarith

/-- **Suite 7 (`Tables 1-3`, `Figs. 2, 5, 6`; `Verbatim Erratum 4`)**:
    Verifies the published Wake -> N2 -> N3 sleep-transition trajectory (strict increase of `g_KNa`
    and `sigma_e`, strict reduction of peak pyramidal gain `Q_e'(theta_e)`, exact cusp crossing
    between N2 `sigma_e = 4.6 mV` and N3 `sigma_e = 6.7 mV`), proves **Verbatim Erratum 4**
    (machine-verifying that Table 2's N2 point `(4.6, 1.33)` admits an active depolarized equilibrium
    `V_e* in (-58.5, -40) mV` with firing rate `Q_e(V_e*) > Q_e^max / 2 = 15 Hz` and ZERO silent
    equilibria in `(-100, -70] mV`, refuting `Figure 5` caption's `"region IV"` mislabel), and
    verifies concrete 2D slow-fast spectral witnesses across all 5 dynamical regimes (wake node,
    N2/N3 damped focus, Hopf oscillation, Bogdanov-Takens, and non-BT cusp). -/
theorem solution_concrete_sleep_regime_witnesses_and_erratum4 :
    -- Sleep-stage progression along Fig. 2 green route: Wake -> N2 -> N3
    (witnessWakePoint.g_KNa = 0 ∧
      witnessN2Point.g_KNa = (133 : ℝ) / 100 ∧
      witnessN3Point.g_KNa = 2 ∧
      witnessWakePoint.g_KNa < witnessN2Point.g_KNa ∧
      witnessN2Point.g_KNa < witnessN3Point.g_KNa ∧
      witnessWakePoint.sigma_e = 4 ∧
      witnessN2Point.sigma_e = (23 : ℝ) / 5 ∧
      witnessN3Point.sigma_e = (67 : ℝ) / 10 ∧
      witnessWakePoint.sigma_e < witnessN2Point.sigma_e ∧
      witnessN2Point.sigma_e < (62 : ℝ) / 10 ∧
      (62 : ℝ) / 10 < witnessN3Point.sigma_e) ∧
    -- Monotone pyramidal peak-gain reduction Wake -> N2 -> N3
    (corticalQMaxSlope (excSigmoid witnessN3Point.sigma_e witnessN3Point.sigma_e_pos) <
        corticalQMaxSlope (excSigmoid witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) ∧
      corticalQMaxSlope (excSigmoid witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) <
        corticalQMaxSlope (excSigmoid witnessWakePoint.sigma_e witnessWakePoint.sigma_e_pos) ∧
      corticalQMaxSlope (excSigmoid witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) /
        corticalQMaxSlope (excSigmoid witnessWakePoint.sigma_e witnessWakePoint.sigma_e_pos) =
        (20 : ℝ) / 23 ∧
      corticalQMaxSlope (excSigmoid witnessN3Point.sigma_e witnessN3Point.sigma_e_pos) /
        corticalQMaxSlope (excSigmoid witnessWakePoint.sigma_e witnessWakePoint.sigma_e_pos) =
        (40 : ℝ) / 67) ∧
    -- Verbatim Erratum 4 (Fig. 5 caption: "region IV" vs. Region I active cortex at N2)
    (witnessN2Point.regime = CorticalRegime.regionI_activeCortex ∧
      witnessN2Point.regime ≠ CorticalRegime.regionIV_silentCortex ∧
      (∃ Ve Vi na : ℝ,
        -(117 : ℝ) / 2 < Ve ∧ Ve < -40 ∧
        IsCorticalEquilibrium witnessTextS2 witnessN2Point.sigma_e witnessN2Point.sigma_e_pos
          witnessN2Point.g_KNa Ve Vi na ∧
        witnessTextS2.Qmax_e / 2 <
          corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) Ve) ∧
      (∀ Ve Vi na : ℝ, -100 < Ve → Ve ≤ -70 →
        ¬ IsCorticalEquilibrium witnessTextS2 witnessN2Point.sigma_e witnessN2Point.sigma_e_pos
            witnessN2Point.g_KNa Ve Vi na)) ∧
    -- Concrete 2D slow-fast regime spectral witnesses (Wake node, N2/N3 focus, Hopf, BT, non-BT cusp)
    (witnessWakeNode2D.tr < 0 ∧ 0 < witnessWakeNode2D.det ∧ 0 < witnessWakeNode2D.disc) ∧
    (witnessNearHopfFocus2D.tr < 0 ∧ 0 < witnessNearHopfFocus2D.det ∧
      witnessNearHopfFocus2D.disc < 0 ∧ 0 < witnessNearHopfFocus2D.focusOmega) ∧
    (witnessHopf2D.tr = 0 ∧ 0 < witnessHopf2D.det ∧
      witnessHopf2D.charPoly (Complex.I * (witnessHopf2D.hopfOmega : ℂ)) = 0) ∧
    (witnessBogdanovTakens2D.tr = 0 ∧ witnessBogdanovTakens2D.det = 0 ∧
      witnessNonBTCusp2D.det = 0 ∧ 0 < witnessNonBTCusp2D.tr ∧
      witnessNonBTCusp2D.charPoly (witnessNonBTCusp2D.tr : ℂ) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold witnessWakePoint witnessN2Point witnessN3Point; norm_num
  · have hC := logisticScale_pos
    have hC_ne : logisticScale ≠ 0 := ne_of_gt hC
    unfold corticalQMaxSlope excSigmoid witnessWakePoint witnessN2Point witnessN3Point
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact div_lt_div_of_pos_left (by positivity) (by norm_num) (by norm_num)
    · exact div_lt_div_of_pos_left (by positivity) (by norm_num) (by norm_num)
    · field_simp [hC_ne]; norm_num
    · field_simp [hC_ne]; norm_num
  · refine ⟨rfl, by decide, ?_, textS2_N2_no_silent_eq_below_m70⟩
    have hb := textS2_N2_active_bounds
    have hcont := continuousOn_redExcFull witnessTextS2 witnessN2Point.sigma_e
      witnessN2Point.sigma_e_pos textS2_na_nonSaturating witnessN2Point.g_KNa (-(117 : ℝ) / 2) (-40)
    obtain ⟨Ve, hVe_mem, hVe_eq⟩ :=
      intermediate_value_Icc' (by norm_num : -(117 : ℝ) / 2 ≤ (-40 : ℝ)) hcont
        ⟨le_of_lt hb.2, le_of_lt hb.1⟩
    have hVe_gt : -(117 : ℝ) / 2 < Ve := lt_of_le_of_ne hVe_mem.1 (by rintro rfl; linarith [hb.1])
    have hVe_lt : Ve < -40 := lt_of_le_of_ne hVe_mem.2 (by rintro rfl; linarith [hb.2])
    set qe := corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos) Ve
    have hqb := corticalQ_bounds (witnessTextS2.excSig witnessN2Point.sigma_e
      witnessN2Point.sigma_e_pos) Ve
    have hr1 : naTargetFrac witnessTextS2.naParams qe < 1 := by
      have hns := textS2_na_nonSaturating
      unfold naNonSaturating naTargetFrac at *
      have h1 : witnessTextS2.naParams.alphaNa * qe / witnessTextS2.naParams.Rpump <
          witnessTextS2.naParams.alphaNa * witnessTextS2.naParams.QmaxE /
            witnessTextS2.naParams.Rpump :=
        div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left hqb.2 witnessTextS2.naParams.alphaNa_pos)
          witnessTextS2.naParams.Rpump_pos
      linarith
    have hna_spec := naEqOfRate_cube witnessTextS2.naParams (le_of_lt hqb.1) hr1
    have hVi_spec := inhRoot_spec witnessTextS2 (le_of_lt hqb.1)
    have hQ_half : witnessTextS2.Qmax_e / 2 < qe := by
      have hmid : corticalQ (witnessTextS2.excSig witnessN2Point.sigma_e witnessN2Point.sigma_e_pos)
          (-(117 : ℝ) / 2) = witnessTextS2.Qmax_e / 2 := by
        unfold corticalQ CorticalColumnParams.excSig witnessTextS2; simp; ring
      rw [← hmid]
      exact corticalQ_strictMono _ hVe_gt
    refine ⟨Ve, inhRoot witnessTextS2 qe, naEqOfRate witnessTextS2.naParams qe,
      hVe_gt, hVe_lt, ?_, hQ_half⟩
    refine ⟨hna_spec.1, hVi_spec.2.2.2, ?_, hVe_eq⟩
    unfold naDot; rw [hna_spec.2.2]; simp
  · unfold SlowFastJacobian2D.disc SlowFastJacobian2D.tr SlowFastJacobian2D.det witnessWakeNode2D
    norm_num
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold SlowFastJacobian2D.tr witnessNearHopfFocus2D; norm_num
    · unfold SlowFastJacobian2D.det witnessNearHopfFocus2D; norm_num
    · unfold SlowFastJacobian2D.disc SlowFastJacobian2D.tr SlowFastJacobian2D.det
        witnessNearHopfFocus2D; norm_num
    · unfold SlowFastJacobian2D.focusOmega SlowFastJacobian2D.tr SlowFastJacobian2D.det
        witnessNearHopfFocus2D
      apply div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  · refine ⟨?_, ?_, ?_⟩
    · unfold SlowFastJacobian2D.tr witnessHopf2D; norm_num
    · unfold SlowFastJacobian2D.det witnessHopf2D; norm_num
    · have hHopf := (solution_slow_fast_fold_hopf_bt_and_erratum5.2.2.2.1 witnessHopf2D
        witnessHopf2D.hopfOmega (by
          unfold SlowFastJacobian2D.hopfOmega SlowFastJacobian2D.adaptLoopGain witnessHopf2D
          exact Real.sqrt_pos.mpr (by norm_num))).mpr
      apply hHopf
      unfold SlowFastJacobian2D.adaptLoopGain witnessHopf2D
      refine ⟨by norm_num, by norm_num, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold SlowFastJacobian2D.tr witnessBogdanovTakens2D; norm_num
    · unfold SlowFastJacobian2D.det witnessBogdanovTakens2D; norm_num
    · unfold SlowFastJacobian2D.det witnessNonBTCusp2D; norm_num
    · unfold SlowFastJacobian2D.tr witnessNonBTCusp2D; norm_num
    · unfold SlowFastJacobian2D.charPoly SlowFastJacobian2D.det SlowFastJacobian2D.tr
        witnessNonBTCusp2D
      norm_num

end

end BioProblems.SleepKComplexNeuralMass
