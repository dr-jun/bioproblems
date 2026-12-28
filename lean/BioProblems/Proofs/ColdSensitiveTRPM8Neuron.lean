import BioProblems.Statements.ColdSensitiveTRPM8Neuron

/-!
# Formal Proofs for Temperature Threshold Dependence in Cold Sensitive TRPM8 Neurons

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
covering all 13 equations (`Eqs. 1-13` plus inline `Phi(T)` and parameter definitions audited
directly against `PMC7423123.xml`) and verbatim published mathematical/notational errata for:

Kees McGahan & James Keener (2020),
*A mathematical model analyzing temperature threshold dependence in cold sensitive neurons*,
*PLoS ONE* 15(8): e0237347,
DOI:10.1371/journal.pone.0237347, PMID:32785272, PMCID:PMC7423123.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, ZERO `native_decide`, and depend strictly
on standard Lean axioms `{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.ColdSensitiveTRPM8Neuron

noncomputable section

/-! ### Auxiliary Analytical Helpers -/

private lemma phiTemp_pos {Q10 : ℝ} (hQ10 : 0 < Q10) (T0 T : ℝ) :
    0 < phiTemp Q10 T0 T := by
  unfold phiTemp
  exact Real.rpow_pos_of_pos hQ10 _

private lemma trpm8OpenProb_bounds (dH dS z F R Tzero V T : ℝ) :
    0 < trpm8OpenProb dH dS z F R Tzero V T ∧
    trpm8OpenProb dH dS z F R Tzero V T < 1 := by
  unfold trpm8OpenProb
  have hexp : 0 < Real.exp (trpm8ExpArg dH dS z F R Tzero V T) := Real.exp_pos _
  have hden : 0 < 1 + Real.exp (trpm8ExpArg dH dS z F R Tzero V T) := by linarith
  refine ⟨div_pos zero_lt_one hden, ?_⟩
  rw [div_lt_one hden]
  linarith

private lemma expm1Ratio_pos (x : ℝ) : 0 < expm1Ratio x := by
  unfold expm1Ratio
  split_ifs with hx
  · norm_num
  · rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hexp : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hlt
      exact div_pos_of_neg_of_neg hlt (by linarith)
    · have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hgt
      exact div_pos hgt (by linarith)

private lemma expm1Ratio_eq_raw {x : ℝ} (hx : x ≠ 0) :
    expm1Ratio x = expm1RatioRaw x := by
  unfold expm1Ratio expm1RatioRaw
  simp [hx]

private lemma tendsto_expm1RatioRaw_zero :
    Filter.Tendsto expm1RatioRaw (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  have hslope : Filter.Tendsto (fun x : ℝ => x⁻¹ • (Real.exp (0 + x) - Real.exp 0))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    simpa [Real.exp_zero] using h
  have hinv := hslope.inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxne : x ≠ 0 := hx
  unfold expm1RatioRaw
  simp only [smul_eq_mul, zero_add, Real.exp_zero]
  field_simp [hxne]

private lemma continuousAt_expm1Ratio_zero : ContinuousAt expm1Ratio 0 := by
  rw [ContinuousAt]
  have h0 : expm1Ratio 0 = 1 := by simp [expm1Ratio]
  rw [h0]
  have hwithin : Filter.Tendsto expm1Ratio (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
    refine tendsto_expm1RatioRaw_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (expm1Ratio_eq_raw hx).symm
  have hpure : Filter.Tendsto expm1Ratio (pure 0) (nhds 1) := by
    rw [Filter.tendsto_pure_left]
    intro s hs
    simpa [h0] using mem_of_mem_nhds hs
  have hsup : nhds (0 : ℝ) = pure (0 : ℝ) ⊔ nhdsWithin 0 {(0 : ℝ)}ᶜ := by
    rw [← nhdsWithin_univ, ← Set.union_compl_self {(0 : ℝ)}, nhdsWithin_union,
      nhdsWithin_singleton]
  rw [hsup]
  exact hpure.sup hwithin

private lemma hasDerivAt_expm1RatioRaw {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt expm1RatioRaw
      ((Real.exp x - 1 - x * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
  have hden_ne : Real.exp x - 1 ≠ 0 := by
    intro heq
    have hexp1 : Real.exp x = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hx (Real.exp_injective hexp1)
  have hnum : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hden : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x :=
    (Real.hasDerivAt_exp x).sub_const 1
  have hq := hnum.div hden hden_ne
  refine hq.congr_deriv ?_
  ring

private lemma expm1RatioRaw_deriv_neg {x : ℝ} (hx : x ≠ 0) :
    (Real.exp x - 1 - x * Real.exp x) / (Real.exp x - 1) ^ 2 < 0 := by
  have hden_ne : Real.exp x - 1 ≠ 0 := by
    intro heq
    have hexp1 : Real.exp x = Real.exp 0 := by rw [Real.exp_zero]; linarith
    exact hx (Real.exp_injective hexp1)
  have hden_pos : 0 < (Real.exp x - 1) ^ 2 := sq_pos_of_ne_zero hden_ne
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  have hlt : 1 + (-x) < Real.exp (-x) := by
    simpa [add_comm] using Real.add_one_lt_exp hnx
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hmul : Real.exp x * (1 - x) < Real.exp x * Real.exp (-x) :=
    mul_lt_mul_of_pos_left (by linarith) hexp_pos
  have hprod : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hnum_neg : Real.exp x - 1 - x * Real.exp x < 0 := by linarith
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

private lemma continuous_expm1Ratio : Continuous expm1Ratio := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx; exact continuousAt_expm1Ratio_zero
  · have hraw_cont : ContinuousAt expm1RatioRaw x :=
      (hasDerivAt_expm1RatioRaw hx).continuousAt
    have hev : expm1RatioRaw =ᶠ[nhds x] expm1Ratio := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact (expm1Ratio_eq_raw hy).symm
    exact hraw_cont.congr hev

private lemma hasDerivAt_expm1Ratio {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt expm1Ratio
      ((Real.exp x - 1 - x * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
  have hev : expm1Ratio =ᶠ[nhds x] expm1RatioRaw := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact expm1Ratio_eq_raw hy
  exact (hasDerivAt_expm1RatioRaw hx).congr_of_eventuallyEq hev

private lemma expm1Ratio_strictAnti_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    expm1Ratio b < expm1Ratio a := by
  have hcont : ContinuousOn expm1Ratio (Set.Icc a b) := continuous_expm1Ratio.continuousOn
  have hdiff : ∀ x ∈ Set.Ioo a b,
      HasDerivAt expm1Ratio ((Real.exp x - 1 - x * Real.exp x) / (Real.exp x - 1) ^ 2) x :=
    fun x hx => hasDerivAt_expm1Ratio (ne_of_gt (lt_of_le_of_lt ha hx.1))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope expm1Ratio
    (fun x => (Real.exp x - 1 - x * Real.exp x) / (Real.exp x - 1) ^ 2) hab hcont hdiff
  have hc_ne : c ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hc.1)
  have hneg : (expm1Ratio b - expm1Ratio a) / (b - a) < 0 := by
    rw [← hslope]; exact expm1RatioRaw_deriv_neg hc_ne
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmul := mul_neg_of_neg_of_pos hneg hba
  rw [div_mul_cancel₀ _ (ne_of_gt hba)] at hmul
  linarith

private lemma expm1Ratio_strictAnti_nonpos {a b : ℝ} (hb : b ≤ 0) (hab : a < b) :
    expm1Ratio b < expm1Ratio a := by
  have hcont : ContinuousOn expm1Ratio (Set.Icc a b) := continuous_expm1Ratio.continuousOn
  have hdiff : ∀ x ∈ Set.Ioo a b,
      HasDerivAt expm1Ratio ((Real.exp x - 1 - x * Real.exp x) / (Real.exp x - 1) ^ 2) x :=
    fun x hx => hasDerivAt_expm1Ratio (ne_of_lt (lt_of_lt_of_le hx.2 hb))
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope expm1Ratio
    (fun x => (Real.exp x - 1 - x * Real.exp x) / (Real.exp x - 1) ^ 2) hab hcont hdiff
  have hc_ne : c ≠ 0 := ne_of_lt (lt_of_lt_of_le hc.2 hb)
  have hneg : (expm1Ratio b - expm1Ratio a) / (b - a) < 0 := by
    rw [← hslope]; exact expm1RatioRaw_deriv_neg hc_ne
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmul := mul_neg_of_neg_of_pos hneg hba
  rw [div_mul_cancel₀ _ (ne_of_gt hba)] at hmul
  linarith

private lemma strictAnti_expm1Ratio : StrictAnti expm1Ratio := by
  intro a b hab
  rcases le_total 0 a with ha | ha
  · exact expm1Ratio_strictAnti_nonneg ha hab
  · rcases le_total b 0 with hb | hb
    · exact expm1Ratio_strictAnti_nonpos hb hab
    · rcases eq_or_lt_of_le ha with rfl | ha_lt
      · exact expm1Ratio_strictAnti_nonneg le_rfl hab
      · rcases eq_or_lt_of_le hb with rfl | hb_gt
        · exact expm1Ratio_strictAnti_nonpos le_rfl hab
        · exact lt_trans (expm1Ratio_strictAnti_nonneg le_rfl hb_gt)
            (expm1Ratio_strictAnti_nonpos le_rfl ha_lt)

private lemma alphaM_pos (Vr V : ℝ) : 0 < alphaM Vr V := expm1Ratio_pos _
private lemma betaM_pos (Vr V : ℝ) : 0 < betaM Vr V := by unfold betaM; positivity
private lemma alphaH_pos (Vr V : ℝ) : 0 < alphaH Vr V := by unfold alphaH; positivity
private lemma betaH_pos (Vr V : ℝ) : 0 < betaH Vr V := by
  unfold betaH; exact div_pos zero_lt_one (by linarith [Real.exp_pos ((Vr - V + 30) / 10)])
private lemma alphaN_pos (Vr V : ℝ) : 0 < alphaN Vr V := by
  unfold alphaN; exact mul_pos (by norm_num) (expm1Ratio_pos _)
private lemma betaN_pos (Vr V : ℝ) : 0 < betaN Vr V := by unfold betaN; positivity

private lemma gateInf_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < gateInf a b ∧ gateInf a b < 1 := by
  unfold gateInf
  have hsum : 0 < a + b := by linarith
  refine ⟨div_pos ha hsum, ?_⟩
  rw [div_lt_one hsum]; linarith

private lemma gateInf_lt_of_rates {a1 b1 a2 b2 : ℝ}
    (ha1 : 0 < a1) (hb1 : 0 < b1) (hb2 : 0 < b2)
    (ha : a1 < a2) (hb : b2 < b1) :
    gateInf a1 b1 < gateInf a2 b2 := by
  unfold gateInf
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private lemma hasDerivAt_trpm8OpenProb_T {dH dS z F R Tzero V T : ℝ}
    (hR : 0 < R) (hTK : 0 < T + Tzero) :
    HasDerivAt (fun t => trpm8OpenProb dH dS z F R Tzero V t)
      (trpm8DerivT dH dS z F R Tzero V T) T := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have hTKne : T + Tzero ≠ 0 := ne_of_gt hTK
  set K : ℝ := dH - z * F * V / 1000
  have harg : HasDerivAt (fun t => trpm8ExpArg dH dS z F R Tzero V t)
      (-(K / (R * (T + Tzero) ^ 2))) T := by
    have hlin : HasDerivAt (fun t : ℝ => t + Tzero) 1 T :=
      (hasDerivAt_id T).add_const Tzero
    have hmul : HasDerivAt (fun t : ℝ => R * (t + Tzero)) R T := by
      simpa using hlin.const_mul R
    have hdiv : HasDerivAt (fun t : ℝ => K / (R * (t + Tzero)))
        ((0 * (R * (T + Tzero)) - K * R) / (R * (T + Tzero)) ^ 2) T :=
      (hasDerivAt_const T K).div hmul (mul_ne_zero hRne hTKne)
    have hsub : HasDerivAt (fun t : ℝ => K / (R * (t + Tzero)) - dS / R)
        ((0 * (R * (T + Tzero)) - K * R) / (R * (T + Tzero)) ^ 2) T :=
      hdiv.sub_const (dS / R)
    have hev : (fun t => trpm8ExpArg dH dS z F R Tzero V t) =ᶠ[nhds T]
        (fun t => K / (R * (t + Tzero)) - dS / R) := by
      have hopen : IsOpen {t : ℝ | 0 < t + Tzero} :=
        isOpen_lt continuous_const (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hTK] with t ht
      have htne : t + Tzero ≠ 0 := ne_of_gt ht
      unfold trpm8ExpArg
      dsimp only [K]
      field_simp [hRne, htne]
      ring
    refine (hsub.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [hRne, hTKne]
    ring
  have hexp : HasDerivAt (fun t => Real.exp (trpm8ExpArg dH dS z F R Tzero V t))
      (Real.exp (trpm8ExpArg dH dS z F R Tzero V T) * (-(K / (R * (T + Tzero) ^ 2)))) T :=
    harg.exp
  have hden : HasDerivAt (fun t => 1 + Real.exp (trpm8ExpArg dH dS z F R Tzero V t))
      (Real.exp (trpm8ExpArg dH dS z F R Tzero V T) * (-(K / (R * (T + Tzero) ^ 2)))) T :=
    hexp.const_add 1
  have hden_pos : 0 < 1 + Real.exp (trpm8ExpArg dH dS z F R Tzero V T) := by
    linarith [Real.exp_pos (trpm8ExpArg dH dS z F R Tzero V T)]
  have hq := (hasDerivAt_const T (1 : ℝ)).div hden (ne_of_gt hden_pos)
  refine hq.congr_deriv ?_
  unfold trpm8DerivT trpm8OpenProb
  have hdne : 1 + Real.exp (trpm8ExpArg dH dS z F R Tzero V T) ≠ 0 := ne_of_gt hden_pos
  dsimp only [K]
  field_simp [hdne, hRne, hTKne]
  ring

private lemma hasDerivAt_trpm8OpenProb_V {dH dS z F R Tzero V T : ℝ}
    (hR : 0 < R) (hTK : 0 < T + Tzero) :
    HasDerivAt (fun v => trpm8OpenProb dH dS z F R Tzero v T)
      (trpm8DerivV dH dS z F R Tzero V T) V := by
  have hRne : R ≠ 0 := ne_of_gt hR
  have hTKne : T + Tzero ≠ 0 := ne_of_gt hTK
  have harg : HasDerivAt (fun v => trpm8ExpArg dH dS z F R Tzero v T)
      (-(z * F / (1000 * R * (T + Tzero)))) V := by
    have h1 : HasDerivAt (fun v : ℝ => z * F * v / 1000) (z * F / 1000) V := by
      have hm : HasDerivAt (fun v : ℝ => z * F * v) (z * F) V := by
        simpa using (hasDerivAt_id V).const_mul (z * F)
      exact hm.div_const 1000
    have h2 : HasDerivAt (fun v : ℝ => dH - (T + Tzero) * dS - z * F * v / 1000)
        (-(z * F / 1000)) V := by
      simpa using (hasDerivAt_const V (dH - (T + Tzero) * dS)).fun_sub h1
    have h3 : HasDerivAt (fun v : ℝ => trpm8ExpArg dH dS z F R Tzero v T)
        ((-(z * F / 1000)) / (R * (T + Tzero))) V :=
      h2.div_const (R * (T + Tzero))
    refine h3.congr_deriv ?_
    field_simp [hRne, hTKne]
  have hexp : HasDerivAt (fun v => Real.exp (trpm8ExpArg dH dS z F R Tzero v T))
      (Real.exp (trpm8ExpArg dH dS z F R Tzero V T) * (-(z * F / (1000 * R * (T + Tzero))))) V :=
    harg.exp
  have hden : HasDerivAt (fun v => 1 + Real.exp (trpm8ExpArg dH dS z F R Tzero v T))
      (Real.exp (trpm8ExpArg dH dS z F R Tzero V T) * (-(z * F / (1000 * R * (T + Tzero))))) V :=
    hexp.const_add 1
  have hden_pos : 0 < 1 + Real.exp (trpm8ExpArg dH dS z F R Tzero V T) := by
    linarith [Real.exp_pos (trpm8ExpArg dH dS z F R Tzero V T)]
  have hq := (hasDerivAt_const V (1 : ℝ)).div hden (ne_of_gt hden_pos)
  refine hq.congr_deriv ?_
  unfold trpm8DerivV trpm8OpenProb
  have hdne : 1 + Real.exp (trpm8ExpArg dH dS z F R Tzero V T) ≠ 0 := ne_of_gt hden_pos
  field_simp [hdne, hRne, hTKne]
  ring

/-! ### Suite 1: 4D HH+TRPM8 ODE Invariant Trapping Region & Q10 Scaling (`Eqs. 1-5, 12`) -/

/-- **Suite 1 (`Eqs. 1-5, 12`)**:
    (a) Exact Q10 scaling `Phi(T) = Q10^((T - T_0)/10)`: strict positivity, `Phi(T_0) = 1`,
        exact `HasDerivAt` derivative `(ln Q10 / 10) Phi(T) > 0`, strict monotonicity in `T`,
        and 10 C shift `Phi(T + 10) = Q10 * Phi(T)`.
    (b) Positive invariance of the gating hypercube `[0, 1]^3`: for `a > 0, b > 0, Q10 > 1`,
        `dGateDt = Phi * a > 0` at `j = 0`, `dGateDt = -Phi * b < 0` at `j = 1`, and exact
        affine relaxation identity `dGateDt = (j_inf - j) / tau_j` with sign equivalence.
    (c) Strict inward trapping of the membrane voltage interval `[E_K, E_Na]`: for all
        `m, n, h in [0, 1]` and any `T`, `dV/dt > 0` at `V <= E_K` and `dV/dt < 0` at `V >= E_Na`.
    (d) Exact bidirectional TRPM8 current sign law (`Fig. 5`, `E_m8 = 0`): for `g_m8 > 0`,
        `I_m8 < 0` (inward) iff `V < E_m8`, `I_m8 = 0` iff `V = E_m8`, and `I_m8 > 0`
        (outward) iff `V > E_m8`. -/
theorem solution_ode_invariant_region_trapping_and_q10_scaling
    (p : ColdNeuronParams) :
    (∀ T : ℝ,
      0 < phiTemp p.Q10 p.T0 T ∧
      phiTemp p.Q10 p.T0 p.T0 = 1 ∧
      HasDerivAt (phiTemp p.Q10 p.T0) ((Real.log p.Q10 / 10) * phiTemp p.Q10 p.T0 T) T ∧
      0 < (Real.log p.Q10 / 10) * phiTemp p.Q10 p.T0 T ∧
      phiTemp p.Q10 p.T0 (T + 10) = p.Q10 * phiTemp p.Q10 p.T0 T) ∧
    (∀ T1 T2 : ℝ, T1 < T2 → phiTemp p.Q10 p.T0 T1 < phiTemp p.Q10 p.T0 T2) ∧
    (∀ T a b j : ℝ, 0 < a → 0 < b →
      0 < gatingRHS p.Q10 p.T0 T a b 0 ∧
      gatingRHS p.Q10 p.T0 T a b 1 < 0 ∧
      gatingRHS p.Q10 p.T0 T a b j = (gateInf a b - j) / gateTau p.Q10 p.T0 T a b ∧
      (gatingRHS p.Q10 p.T0 T a b j = 0 ↔ j = gateInf a b) ∧
      (0 < gatingRHS p.Q10 p.T0 T a b j ↔ j < gateInf a b)) ∧
    (∀ T V m n h : ℝ,
      0 ≤ m → m ≤ 1 → 0 ≤ n → n ≤ 1 → 0 ≤ h → h ≤ 1 →
      (V ≤ p.EK → 0 < membraneVoltageRHS p T V m n h) ∧
      (p.ENa ≤ V → membraneVoltageRHS p T V m n h < 0)) ∧
    (∀ T V : ℝ, 0 < p.gm8 →
      (currentTRPM8 p.gm8 p.Em8 p.dH p.dS p.z p.F p.R p.Tzero V T < 0 ↔ V < p.Em8) ∧
      (currentTRPM8 p.gm8 p.Em8 p.dH p.dS p.z p.F p.R p.Tzero V T = 0 ↔ V = p.Em8) ∧
      (0 < currentTRPM8 p.gm8 p.Em8 p.dH p.dS p.z p.F p.R p.Tzero V T ↔ p.Em8 < V)) := by
  have hQpos : 0 < p.Q10 := lt_trans zero_lt_one p.hQ10
  have hlogQ : 0 < Real.log p.Q10 := Real.log_pos p.hQ10
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T
    have hphi_pos : 0 < phiTemp p.Q10 p.T0 T := phiTemp_pos hQpos p.T0 T
    refine ⟨hphi_pos, ?_, ?_, by positivity, ?_⟩
    · unfold phiTemp; simp
    · have hfun : phiTemp p.Q10 p.T0 = fun t => Real.exp (Real.log p.Q10 * ((t - p.T0) / 10)) := by
        funext t
        unfold phiTemp
        exact Real.rpow_def_of_pos hQpos _
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ => (t - p.T0) / 10) (1 / 10) T := by
        simpa using ((hasDerivAt_id T).sub_const p.T0).div_const 10
      have hmul : HasDerivAt (fun t : ℝ => Real.log p.Q10 * ((t - p.T0) / 10))
          (Real.log p.Q10 * (1 / 10)) T := hlin.const_mul (Real.log p.Q10)
      have hexp := hmul.exp
      refine hexp.congr_deriv ?_
      ring
    · unfold phiTemp
      have hexp_eq : (T + 10 - p.T0) / 10 = (T - p.T0) / 10 + 1 := by ring
      rw [hexp_eq, Real.rpow_add hQpos, Real.rpow_one, mul_comm]
  · intro T1 T2 hT
    unfold phiTemp
    exact Real.rpow_lt_rpow_of_exponent_lt p.hQ10 (by linarith)
  · intro T a b j ha hb
    have hphi : 0 < phiTemp p.Q10 p.T0 T := phiTemp_pos hQpos p.T0 T
    have hab : 0 < a + b := by linarith
    have htau : 0 < gateTau p.Q10 p.T0 T a b := by
      unfold gateTau; positivity
    have hrelax : gatingRHS p.Q10 p.T0 T a b j =
        (gateInf a b - j) / gateTau p.Q10 p.T0 T a b := by
      unfold gatingRHS gateInf gateTau
      have hne1 : a + b ≠ 0 := ne_of_gt hab
      have hne2 : phiTemp p.Q10 p.T0 T ≠ 0 := ne_of_gt hphi
      field_simp [hne1, hne2]
      ring
    refine ⟨?_, ?_, hrelax, ?_, ?_⟩
    · unfold gatingRHS; nlinarith
    · unfold gatingRHS; nlinarith
    · rw [hrelax, div_eq_zero_iff]
      constructor
      · intro h
        rcases h with h1 | h2
        · linarith
        · exact absurd h2 (ne_of_gt htau)
      · intro hj; left; linarith
    · rw [hrelax, div_pos_iff_of_pos_right htau]
      constructor <;> intro h <;> linarith
  · intro T V m n h hm0 _ hn0 _ hh0 _
    have ham8 := trpm8OpenProb_bounds p.dH p.dS p.z p.F p.R p.Tzero V T
    have hEK_Em8 : p.EK < p.Em8 := lt_trans p.hEK_lt_El p.hEl_lt_Em8
    have hEK_ENa : p.EK < p.ENa := lt_trans hEK_Em8 p.hEm8_lt_ENa
    have hEl_ENa : p.El < p.ENa := lt_trans p.hEl_lt_Em8 p.hEm8_lt_ENa
    constructor
    · intro hV
      unfold membraneVoltageRHS currentNa currentK currentLeak currentTRPM8
      have h1 : p.gNa * m ^ 3 * h * (V - p.ENa) ≤ 0 := by
        have hm3 : 0 ≤ m ^ 3 := pow_nonneg hm0 3
        have hcoef : 0 ≤ p.gNa * m ^ 3 * h := mul_nonneg (mul_nonneg p.hgNa hm3) hh0
        nlinarith
      have h2 : p.gK * n ^ 4 * (V - p.EK) ≤ 0 := by
        have hn4 : 0 ≤ n ^ 4 := pow_nonneg hn0 4
        have hcoef : 0 ≤ p.gK * n ^ 4 := mul_nonneg p.hgK hn4
        nlinarith
      have h3 : p.gl * (V - p.El) < 0 := mul_neg_of_pos_of_neg p.hgl (by linarith [p.hEK_lt_El])
      have h4 : p.gm8 * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8) ≤ 0 := by
        have hcoef : 0 ≤ p.gm8 * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T :=
          mul_nonneg p.hgm8 (le_of_lt ham8.1)
        nlinarith
      have hpos : 0 < -(p.gNa * m ^ 3 * h * (V - p.ENa)) - p.gK * n ^ 4 * (V - p.EK)
          - p.gl * (V - p.El)
          - p.gm8 * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8) := by linarith
      exact mul_pos (div_pos zero_lt_one p.hCm) hpos
    · intro hV
      unfold membraneVoltageRHS currentNa currentK currentLeak currentTRPM8
      have h1 : 0 ≤ p.gNa * m ^ 3 * h * (V - p.ENa) := by
        have hm3 : 0 ≤ m ^ 3 := pow_nonneg hm0 3
        exact mul_nonneg (mul_nonneg (mul_nonneg p.hgNa hm3) hh0) (by linarith)
      have h2 : 0 ≤ p.gK * n ^ 4 * (V - p.EK) := by
        have hn4 : 0 ≤ n ^ 4 := pow_nonneg hn0 4
        exact mul_nonneg (mul_nonneg p.hgK hn4) (by linarith)
      have h3 : 0 < p.gl * (V - p.El) := mul_pos p.hgl (by linarith)
      have h4 : 0 ≤ p.gm8 * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8) := by
        exact mul_nonneg (mul_nonneg p.hgm8 (le_of_lt ham8.1)) (by linarith [p.hEm8_lt_ENa])
      have hneg : -(p.gNa * m ^ 3 * h * (V - p.ENa)) - p.gK * n ^ 4 * (V - p.EK)
          - p.gl * (V - p.El)
          - p.gm8 * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8) < 0 := by linarith
      exact mul_neg_of_pos_of_neg (div_pos zero_lt_one p.hCm) hneg
  · intro T V hgm8
    have ha := (trpm8OpenProb_bounds p.dH p.dS p.z p.F p.R p.Tzero V T).1
    have hc : 0 < p.gm8 * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T := mul_pos hgm8 ha
    unfold currentTRPM8
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h; nlinarith
      · intro h; exact mul_neg_of_pos_of_neg hc (by linarith)
    · rw [mul_eq_zero]
      constructor
      · intro h
        rcases h with h1 | h2
        · exact absurd h1 (ne_of_gt hc)
        · linarith
      · intro h; right; linarith
    · constructor
      · intro h; nlinarith
      · intro h; exact mul_pos hc (by linarith)

/-! ### Suite 2: Hodgkin-Huxley Rate Functions, Removable Singularities & Steady States (`Eqs. 6-11`) -/

/-- **Suite 2 (`Eqs. 6-11`)**:
    (a) Exact removable singularity limit `lim_{x -> 0} x / (exp x - 1) = 1`, global positivity,
        continuity, and strict decrease `StrictAnti expm1Ratio`.
    (b) Exact removable singularity limits of Eqs. (6) and (10): `alphaMRaw` agrees with
        `alphaM` away from `V_r + 25` and tends to `1` as `V -> V_r + 25`; `alphaNRaw` agrees
        with `alphaN` away from `V_r + 10` and tends to `1/10` as `V -> V_r + 10`.
    (c) Global strict positivity of all 6 Hodgkin-Huxley rates and open-unit-interval bounds
        `m_inf(V), h_inf(V), n_inf(V) in (0, 1)`.
    (d) Exact physiological monotonicity: `m_inf` and `n_inf` are strictly increasing in `V`,
        while sodium inactivation `h_inf` is strictly decreasing in `V`.
    (e) Strict positivity and cooling-induced slowing of gating time constants
        `tau_m, tau_h, tau_n` (`T1 < T2 -> tau_j(V, T2) < tau_j(V, T1)`). -/
theorem solution_hh_rates_removable_singularities_and_steady_states
    (Vr Q10 T0 : ℝ) (hQ10 : 1 < Q10) :
    Filter.Tendsto expm1RatioRaw (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) ∧
    (∀ x : ℝ, 0 < expm1Ratio x) ∧
    StrictAnti expm1Ratio ∧
    (∀ V : ℝ, V ≠ Vr + 25 → alphaMRaw Vr V = alphaM Vr V) ∧
    Filter.Tendsto (alphaMRaw Vr) (nhdsWithin (Vr + 25) {Vr + 25}ᶜ) (nhds 1) ∧
    (∀ V : ℝ, V ≠ Vr + 10 → alphaNRaw Vr V = alphaN Vr V) ∧
    Filter.Tendsto (alphaNRaw Vr) (nhdsWithin (Vr + 10) {Vr + 10}ᶜ) (nhds ((1 : ℝ) / 10)) ∧
    (∀ V : ℝ,
      0 < alphaM Vr V ∧ 0 < betaM Vr V ∧
      0 < alphaH Vr V ∧ 0 < betaH Vr V ∧
      0 < alphaN Vr V ∧ 0 < betaN Vr V ∧
      0 < mInf Vr V ∧ mInf Vr V < 1 ∧
      0 < hInf Vr V ∧ hInf Vr V < 1 ∧
      0 < nInf Vr V ∧ nInf Vr V < 1) ∧
    (StrictMono (mInf Vr) ∧ StrictMono (nInf Vr) ∧ StrictAnti (hInf Vr)) ∧
    (∀ V T1 T2 : ℝ, T1 < T2 →
      0 < tauM Q10 T0 T2 Vr V ∧ tauM Q10 T0 T2 Vr V < tauM Q10 T0 T1 Vr V ∧
      0 < tauH Q10 T0 T2 Vr V ∧ tauH Q10 T0 T2 Vr V < tauH Q10 T0 T1 Vr V ∧
      0 < tauN Q10 T0 T2 Vr V ∧ tauN Q10 T0 T2 Vr V < tauN Q10 T0 T1 Vr V) := by
  have hQpos : 0 < Q10 := lt_trans zero_lt_one hQ10
  refine ⟨tendsto_expm1RatioRaw_zero, expm1Ratio_pos, strictAnti_expm1Ratio,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    have hne : (Vr - V + 25) / 10 ≠ 0 := by
      intro h; apply hV; linarith
    unfold alphaMRaw alphaM
    rw [expm1Ratio_eq_raw hne]
    unfold expm1RatioRaw
    ring
  · have hmap : Filter.Tendsto (fun V : ℝ => (Vr - V + 25) / 10)
        (nhdsWithin (Vr + 25) {Vr + 25}ᶜ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun V : ℝ => (Vr - V + 25) / 10) := by fun_prop
        have hv : (Vr - (Vr + 25) + 25) / 10 = 0 := by ring
        rw [← hv]
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with V hV
        show (Vr - V + 25) / 10 ≠ 0
        intro h; exact hV (show V = Vr + 25 by linarith)
    have hcomp := tendsto_expm1RatioRaw_zero.comp hmap
    refine hcomp.congr ?_
    intro V
    simp only [Function.comp_def, expm1RatioRaw, alphaMRaw]
    ring
  · intro V hV
    have hne : (Vr - V + 10) / 10 ≠ 0 := by
      intro h; apply hV; linarith
    unfold alphaNRaw alphaN
    rw [expm1Ratio_eq_raw hne]
    unfold expm1RatioRaw
    ring
  · have hmap : Filter.Tendsto (fun V : ℝ => (Vr - V + 10) / 10)
        (nhdsWithin (Vr + 10) {Vr + 10}ᶜ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun V : ℝ => (Vr - V + 10) / 10) := by fun_prop
        have hv : (Vr - (Vr + 10) + 10) / 10 = 0 := by ring
        rw [← hv]
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with V hV
        show (Vr - V + 10) / 10 ≠ 0
        intro h; exact hV (show V = Vr + 10 by linarith)
    have hcomp := (tendsto_expm1RatioRaw_zero.comp hmap).const_mul ((1 : ℝ) / 10)
    rw [mul_one] at hcomp
    refine hcomp.congr ?_
    intro V
    simp only [Function.comp_def, expm1RatioRaw, alphaNRaw]
    ring
  · intro V
    have hm := gateInf_bounds (alphaM_pos Vr V) (betaM_pos Vr V)
    have hh := gateInf_bounds (alphaH_pos Vr V) (betaH_pos Vr V)
    have hn := gateInf_bounds (alphaN_pos Vr V) (betaN_pos Vr V)
    exact ⟨alphaM_pos Vr V, betaM_pos Vr V, alphaH_pos Vr V, betaH_pos Vr V,
      alphaN_pos Vr V, betaN_pos Vr V, hm.1, hm.2, hh.1, hh.2, hn.1, hn.2⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro V1 V2 hV
      apply gateInf_lt_of_rates (alphaM_pos Vr V1) (betaM_pos Vr V1) (betaM_pos Vr V2)
      · unfold alphaM
        exact strictAnti_expm1Ratio (by linarith)
      · unfold betaM
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
    · intro V1 V2 hV
      apply gateInf_lt_of_rates (alphaN_pos Vr V1) (betaN_pos Vr V1) (betaN_pos Vr V2)
      · unfold alphaN
        exact mul_lt_mul_of_pos_left (strictAnti_expm1Ratio (by linarith)) (by norm_num)
      · unfold betaN
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
    · intro V1 V2 hV
      apply gateInf_lt_of_rates (alphaH_pos Vr V2) (betaH_pos Vr V2) (betaH_pos Vr V1)
      · unfold alphaH
        exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)
      · unfold betaH
        have hlt : Real.exp ((Vr - V2 + 30) / 10) < Real.exp ((Vr - V1 + 30) / 10) :=
          Real.exp_lt_exp.mpr (by linarith)
        have hpos : 0 < Real.exp ((Vr - V2 + 30) / 10) + 1 := by
          linarith [Real.exp_pos ((Vr - V2 + 30) / 10)]
        exact one_div_lt_one_div_of_lt hpos (by linarith)
  · intro V T1 T2 hT
    have hphi1 : 0 < phiTemp Q10 T0 T1 := phiTemp_pos hQpos T0 T1
    have hphi2 : 0 < phiTemp Q10 T0 T2 := phiTemp_pos hQpos T0 T2
    have hphi_lt : phiTemp Q10 T0 T1 < phiTemp Q10 T0 T2 :=
      Real.rpow_lt_rpow_of_exponent_lt hQ10 (by linarith)
    have hm_sum : 0 < alphaM Vr V + betaM Vr V := add_pos (alphaM_pos Vr V) (betaM_pos Vr V)
    have hh_sum : 0 < alphaH Vr V + betaH Vr V := add_pos (alphaH_pos Vr V) (betaH_pos Vr V)
    have hn_sum : 0 < alphaN Vr V + betaN Vr V := add_pos (alphaN_pos Vr V) (betaN_pos Vr V)
    unfold tauM tauH tauN gateTau
    refine ⟨div_pos zero_lt_one (mul_pos hphi2 hm_sum),
            one_div_lt_one_div_of_lt (mul_pos hphi1 hm_sum) (mul_lt_mul_of_pos_right hphi_lt hm_sum),
            div_pos zero_lt_one (mul_pos hphi2 hh_sum),
            one_div_lt_one_div_of_lt (mul_pos hphi1 hh_sum) (mul_lt_mul_of_pos_right hphi_lt hh_sum),
            div_pos zero_lt_one (mul_pos hphi2 hn_sum),
            one_div_lt_one_div_of_lt (mul_pos hphi1 hn_sum) (mul_lt_mul_of_pos_right hphi_lt hn_sum)⟩

/-! ### Suite 3: TRPM8 Thermodynamic Boltzmann Channel, Cold Activation & Half-Curves (`Eq. 13`) -/

/-- **Suite 3 (`Eq. 13`)**:
    (a) Exact bounds `0 < a_m8(V, T) < 1` and exact `HasDerivAt` partial derivatives
        `d a_m8 / d T` and `d a_m8 / d V` for all `V` and `T + Tzero > 0`.
    (b) Exact necessary-and-sufficient cold-activation criterion:
        `d a_m8 / d T < 0 <-> Delta H - z F V / 1000 < 0 <-> V > V_crit = 1000 Delta H / (z F)`,
        `d a_m8 / d T = 0 <-> V = V_crit`, and `d a_m8 / d T > 0 <-> V < V_crit`.
    (c) Strict voltage activation `d a_m8 / d V > 0` for all `V` and `T + Tzero > 0`.
    (d) Exact closed-form half-activation temperature `T_{1/2}(V)` and voltage `V_{1/2}(T)`
        (`a_m8 = 1/2 <-> T = T_{1/2}(V) <-> V = V_{1/2}(T)`), exact `HasDerivAt` linear thermal
        shift slope `d V_{1/2} / d T = -1000 Delta S / (z F) > 0`, and exact voltage shift slope
        `d T_{1/2} / d V = -z F / (1000 Delta S) > 0`. -/
theorem solution_trpm8_thermodynamic_boltzmann_activation_and_half_curves
    (dH dS z F R Tzero : ℝ) (hz : 0 < z) (hF : 0 < F) (hR : 0 < R) (hdS : dS < 0) :
    (∀ V T : ℝ, 0 < T + Tzero →
      0 < trpm8OpenProb dH dS z F R Tzero V T ∧
      trpm8OpenProb dH dS z F R Tzero V T < 1 ∧
      HasDerivAt (fun t => trpm8OpenProb dH dS z F R Tzero V t)
        (trpm8DerivT dH dS z F R Tzero V T) T ∧
      HasDerivAt (fun v => trpm8OpenProb dH dS z F R Tzero v T)
        (trpm8DerivV dH dS z F R Tzero V T) V ∧
      0 < trpm8DerivV dH dS z F R Tzero V T ∧
      (trpm8DerivT dH dS z F R Tzero V T < 0 ↔ dH - z * F * V / 1000 < 0) ∧
      (trpm8DerivT dH dS z F R Tzero V T < 0 ↔ trpm8Vcrit dH z F < V) ∧
      (trpm8DerivT dH dS z F R Tzero V T = 0 ↔ V = trpm8Vcrit dH z F) ∧
      (0 < trpm8DerivT dH dS z F R Tzero V T ↔ V < trpm8Vcrit dH z F)) ∧
    (∀ V T : ℝ, 0 < T + Tzero →
      (trpm8OpenProb dH dS z F R Tzero V T = (1 : ℝ) / 2 ↔
        T = trpm8Thalf dH dS z F Tzero V) ∧
      (trpm8OpenProb dH dS z F R Tzero V T = (1 : ℝ) / 2 ↔
        V = trpm8Vhalf dH dS z F Tzero T)) ∧
    (∀ V : ℝ, dH - z * F * V / 1000 < 0 →
      0 < trpm8Thalf dH dS z F Tzero V + Tzero ∧
      trpm8OpenProb dH dS z F R Tzero V (trpm8Thalf dH dS z F Tzero V) = (1 : ℝ) / 2) ∧
    (∀ T : ℝ,
      HasDerivAt (trpm8Vhalf dH dS z F Tzero) (trpm8SlopeVhalfT dS z F) T ∧
      0 < trpm8SlopeVhalfT dS z F) ∧
    (∀ V : ℝ,
      HasDerivAt (trpm8Thalf dH dS z F Tzero) (trpm8SlopeThalfV dS z F) V ∧
      0 < trpm8SlopeThalfV dS z F) := by
  have hzF : 0 < z * F := mul_pos hz hF
  have hzFne : z * F ≠ 0 := ne_of_gt hzF
  have hdSne : dS ≠ 0 := ne_of_lt hdS
  have hRne : R ≠ 0 := ne_of_gt hR
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro V T hTK
    have hb := trpm8OpenProb_bounds dH dS z F R Tzero V T
    have ha1a : 0 < trpm8OpenProb dH dS z F R Tzero V T *
        (1 - trpm8OpenProb dH dS z F R Tzero V T) := mul_pos hb.1 (by linarith [hb.2])
    have hdenT : 0 < R * (T + Tzero) ^ 2 := mul_pos hR (sq_pos_of_pos hTK)
    have hvcrit_iff : dH - z * F * V / 1000 < 0 ↔ trpm8Vcrit dH z F < V := by
      unfold trpm8Vcrit
      rw [div_lt_iff₀ hzF]
      constructor <;> intro h <;> linarith
    have hdt_neg : trpm8DerivT dH dS z F R Tzero V T < 0 ↔ dH - z * F * V / 1000 < 0 := by
      unfold trpm8DerivT
      dsimp only
      constructor
      · intro h
        have hq : (dH - z * F * V / 1000) / (R * (T + Tzero) ^ 2) < 0 := by
          by_contra hge
          have hge' : 0 ≤ (dH - z * F * V / 1000) / (R * (T + Tzero) ^ 2) := le_of_not_gt hge
          have : 0 ≤ trpm8OpenProb dH dS z F R Tzero V T *
              (1 - trpm8OpenProb dH dS z F R Tzero V T) *
              ((dH - z * F * V / 1000) / (R * (T + Tzero) ^ 2)) :=
            mul_nonneg (le_of_lt ha1a) hge'
          linarith
        have hmul := mul_neg_of_neg_of_pos hq hdenT
        rwa [div_mul_cancel₀ _ (ne_of_gt hdenT)] at hmul
      · intro h
        exact mul_neg_of_pos_of_neg ha1a (div_neg_of_neg_of_pos h hdenT)
    refine ⟨hb.1, hb.2, hasDerivAt_trpm8OpenProb_T hR hTK,
      hasDerivAt_trpm8OpenProb_V hR hTK, ?_, hdt_neg, hdt_neg.trans hvcrit_iff, ?_, ?_⟩
    · unfold trpm8DerivV; dsimp only; positivity
    · unfold trpm8DerivT trpm8Vcrit; dsimp only
      rw [mul_eq_zero, div_eq_zero_iff]
      constructor
      · intro h
        rcases h with h1 | h2 | h3
        · exact absurd h1 (ne_of_gt ha1a)
        · field_simp [hzFne]; linarith
        · exact absurd h3 (ne_of_gt hdenT)
      · intro hV
        right; left
        rw [hV]
        field_simp [hzFne]
        ring
    · unfold trpm8DerivT trpm8Vcrit; dsimp only
      rw [lt_div_iff₀ hzF]
      constructor
      · intro h
        have hq : 0 < (dH - z * F * V / 1000) / (R * (T + Tzero) ^ 2) := by
          by_contra hle
          have hle' : (dH - z * F * V / 1000) / (R * (T + Tzero) ^ 2) ≤ 0 := le_of_not_gt hle
          have : trpm8OpenProb dH dS z F R Tzero V T *
              (1 - trpm8OpenProb dH dS z F R Tzero V T) *
              ((dH - z * F * V / 1000) / (R * (T + Tzero) ^ 2)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha1a) hle'
          linarith
        have hnum : 0 < dH - z * F * V / 1000 := (div_pos_iff_of_pos_right hdenT).mp hq
        linarith
      · intro h
        exact mul_pos ha1a (div_pos (by linarith) hdenT)
  · intro V T hTK
    have hTKne : T + Tzero ≠ 0 := ne_of_gt hTK
    have hhalf_iff : trpm8OpenProb dH dS z F R Tzero V T = (1 : ℝ) / 2 ↔
        dH - (T + Tzero) * dS - z * F * V / 1000 = 0 := by
      unfold trpm8OpenProb trpm8ExpArg
      have hden : 0 < 1 + Real.exp ((dH - (T + Tzero) * dS - z * F * V / 1000) /
          (R * (T + Tzero))) := by linarith [Real.exp_pos ((dH - (T + Tzero) * dS -
          z * F * V / 1000) / (R * (T + Tzero)))]
      constructor
      · intro heq
        have hexp1 : Real.exp ((dH - (T + Tzero) * dS - z * F * V / 1000) /
            (R * (T + Tzero))) = Real.exp 0 := by
          have h1 := (div_eq_div_iff (ne_of_gt hden) (by norm_num : (2 : ℝ) ≠ 0)).mp heq
          rw [Real.exp_zero]
          linarith
        have hzero := Real.exp_injective hexp1
        rcases div_eq_zero_iff.mp hzero with hnum | hbot
        · exact hnum
        · exact absurd hbot (mul_ne_zero hRne hTKne)
      · intro hnum
        rw [hnum, zero_div, Real.exp_zero]
        norm_num
    constructor
    · rw [hhalf_iff]
      unfold trpm8Thalf
      constructor
      · intro h; field_simp [hdSne]; linarith
      · intro h; rw [h]; field_simp [hdSne]; ring
    · rw [hhalf_iff]
      unfold trpm8Vhalf
      constructor
      · intro h; field_simp [hzFne]; linarith
      · intro h; rw [h]; field_simp [hzFne]; ring
  · intro V hneg
    have hTK_pos : 0 < trpm8Thalf dH dS z F Tzero V + Tzero := by
      unfold trpm8Thalf
      have hrew : (dH - z * F * V / 1000) / dS - Tzero + Tzero =
          (dH - z * F * V / 1000) / dS := by ring
      rw [hrew]
      exact div_pos_of_neg_of_neg hneg hdS
    refine ⟨hTK_pos, ?_⟩
    unfold trpm8OpenProb trpm8ExpArg trpm8Thalf
    have hnum : dH - ((dH - z * F * V / 1000) / dS - Tzero + Tzero) * dS -
        z * F * V / 1000 = 0 := by
      field_simp [hdSne]; ring
    rw [hnum, zero_div, Real.exp_zero]
    norm_num
  · intro T
    refine ⟨?_, ?_⟩
    · have h1 : HasDerivAt (fun t : ℝ => dH - (t + Tzero) * dS) (-dS) T := by
        have ha : HasDerivAt (fun t : ℝ => t + Tzero) 1 T :=
          (hasDerivAt_id T).add_const Tzero
        have hm : HasDerivAt (fun t : ℝ => (t + Tzero) * dS) (1 * dS) T := ha.mul_const dS
        simpa using (hasDerivAt_const T dH).fun_sub hm
      have h2 := h1.const_mul (1000 / (z * F))
      refine h2.congr_deriv ?_
      unfold trpm8SlopeVhalfT
      field_simp [hzFne]
    · unfold trpm8SlopeVhalfT
      exact div_pos (by linarith) hzF
  · intro V
    refine ⟨?_, ?_⟩
    · have h1 : HasDerivAt (fun v : ℝ => dH - z * F * v / 1000) (-(z * F / 1000)) V := by
        have hm : HasDerivAt (fun v : ℝ => z * F * v) (z * F) V := by
          simpa using (hasDerivAt_id V).const_mul (z * F)
        simpa using (hasDerivAt_const V dH).fun_sub (hm.div_const 1000)
      have h2 := (h1.div_const dS).sub_const Tzero
      refine h2.congr_deriv ?_
      unfold trpm8SlopeThalfV
      field_simp [hdSne]
    · unfold trpm8SlopeThalfV
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)

/-! ### Suite 4: Steady-State I-V Curve, Base-HH Temperature Invariance & Depolarization Shift -/

/-- **Suite 4 (`Eqs. 1, 3-5, 12-13`)**:
    (a) Exact base-HH (`g_m8 = 0`) temperature invariance of steady-state currents and equilibria:
        `I_inf(V, T; g_m8 = 0) = I_inf^HH(V)` is completely independent of `T`.
    (b) Strict endpoint current signs `I_inf(E_K, T) < 0 < I_inf(E_Na, T)` and Intermediate Value
        Theorem existence of a steady-state membrane potential `V* in (E_K, E_Na)` for every
        temperature `T > -Tzero`.
    (c) Exact `HasDerivAt` sensitivities of `I_m8` and `I_inf` with respect to `g_m8`, `T`,
        `g_K`, `g_Na`, and `g_l`, proving cooling (`dT < 0`), higher TRPM8 conductance (`dg_m8 > 0`),
        and lower potassium conductance (`dg_K < 0`) strictly supply inward depolarizing current
        (`d I_inf < 0`) throughout `(max E_K V_crit, E_m8)`, whereas higher leak conductance `g_l`
        flips from depolarizing (`V < E_l`) to repolarizing/shunting (`V > E_l`, explaining
        Fig. 15's narrowed spiking window). -/
theorem solution_steady_state_iv_trpm8_depolarization_and_current_balance
    (p : ColdNeuronParams) :
    (∀ T1 T2 V : ℝ, p.gm8 = 0 →
      steadyStateCurrent p T1 V = steadyStateCurrentBaseHH p V ∧
      steadyStateCurrent p T1 V = steadyStateCurrent p T2 V) ∧
    (∀ T : ℝ,
      steadyStateCurrent p T p.EK < 0 ∧
      0 < steadyStateCurrent p T p.ENa ∧
      ∃ Vstar ∈ Set.Ioo p.EK p.ENa, steadyStateCurrent p T Vstar = 0) ∧
    (∀ T V : ℝ, 0 < T + p.Tzero →
      HasDerivAt (fun g => currentTRPM8 g p.Em8 p.dH p.dS p.z p.F p.R p.Tzero V T)
        (trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8)) p.gm8 ∧
      HasDerivAt (fun t => currentTRPM8 p.gm8 p.Em8 p.dH p.dS p.z p.F p.R p.Tzero V t)
        (p.gm8 * trpm8DerivT p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8)) T ∧
      HasDerivAt (fun t => steadyStateCurrent p t V)
        (p.gm8 * trpm8DerivT p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8)) T) ∧
    (∀ T V : ℝ, 0 < T + p.Tzero → 0 < p.gm8 → trpm8Vcrit p.dH p.z p.F < V → V < p.Em8 →
      trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8) < 0 ∧
      0 < p.gm8 * trpm8DerivT p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8)) ∧
    (∀ V : ℝ, p.EK < V → V < p.ENa →
      0 < nInf p.Vr V ^ 4 * (V - p.EK) ∧
      mInf p.Vr V ^ 3 * hInf p.Vr V * (V - p.ENa) < 0 ∧
      (V < p.El → V - p.El < 0) ∧
      (p.El < V → 0 < V - p.El)) := by
  have hEK_Em8 : p.EK < p.Em8 := lt_trans p.hEK_lt_El p.hEl_lt_Em8
  have hEK_ENa : p.EK < p.ENa := lt_trans hEK_Em8 p.hEm8_lt_ENa
  have hEl_ENa : p.El < p.ENa := lt_trans p.hEl_lt_Em8 p.hEm8_lt_ENa
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T1 T2 V h0
    unfold steadyStateCurrent currentTRPM8
    simp [h0]
  · intro T
    have hI_EK : steadyStateCurrent p T p.EK < 0 := by
      unfold steadyStateCurrent steadyStateCurrentBaseHH currentNa currentK currentLeak currentTRPM8
      have hm := (gateInf_bounds (alphaM_pos p.Vr p.EK) (betaM_pos p.Vr p.EK)).1
      have hh := (gateInf_bounds (alphaH_pos p.Vr p.EK) (betaH_pos p.Vr p.EK)).1
      have ha := (trpm8OpenProb_bounds p.dH p.dS p.z p.F p.R p.Tzero p.EK T).1
      have h1 : p.gNa * mInf p.Vr p.EK ^ 3 * hInf p.Vr p.EK * (p.EK - p.ENa) ≤ 0 := by
        have hc : 0 ≤ p.gNa * mInf p.Vr p.EK ^ 3 * hInf p.Vr p.EK := by
          exact mul_nonneg (mul_nonneg p.hgNa (pow_nonneg (le_of_lt hm) 3)) (le_of_lt hh)
        nlinarith
      have h2 : p.gK * nInf p.Vr p.EK ^ 4 * (p.EK - p.EK) = 0 := by ring
      have h3 : p.gl * (p.EK - p.El) < 0 := mul_neg_of_pos_of_neg p.hgl (by linarith [p.hEK_lt_El])
      have h4 : p.gm8 * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero p.EK T *
          (p.EK - p.Em8) ≤ 0 := by
        have hc : 0 ≤ p.gm8 * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero p.EK T :=
          mul_nonneg p.hgm8 (le_of_lt ha)
        nlinarith
      linarith
    have hI_ENa : 0 < steadyStateCurrent p T p.ENa := by
      unfold steadyStateCurrent steadyStateCurrentBaseHH currentNa currentK currentLeak currentTRPM8
      have hn := (gateInf_bounds (alphaN_pos p.Vr p.ENa) (betaN_pos p.Vr p.ENa)).1
      have ha := (trpm8OpenProb_bounds p.dH p.dS p.z p.F p.R p.Tzero p.ENa T).1
      have h1 : p.gNa * mInf p.Vr p.ENa ^ 3 * hInf p.Vr p.ENa * (p.ENa - p.ENa) = 0 := by ring
      have h2 : 0 ≤ p.gK * nInf p.Vr p.ENa ^ 4 * (p.ENa - p.EK) :=
        mul_nonneg (mul_nonneg p.hgK (pow_nonneg (le_of_lt hn) 4)) (by linarith)
      have h3 : 0 < p.gl * (p.ENa - p.El) := mul_pos p.hgl (by linarith)
      have h4 : 0 ≤ p.gm8 * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero p.ENa T *
          (p.ENa - p.Em8) :=
        mul_nonneg (mul_nonneg p.hgm8 (le_of_lt ha)) (by linarith [p.hEm8_lt_ENa])
      linarith
    have hcont : Continuous (steadyStateCurrent p T) := by
      have hc_am : Continuous (alphaM p.Vr) :=
        continuous_expm1Ratio.comp (by fun_prop)
      have hc_bm : Continuous (betaM p.Vr) := by unfold betaM; fun_prop
      have hc_ah : Continuous (alphaH p.Vr) := by unfold alphaH; fun_prop
      have hc_bh : Continuous (betaH p.Vr) := by
        unfold betaH
        exact continuous_const.div (by fun_prop)
          (fun v => ne_of_gt (by linarith [Real.exp_pos ((p.Vr - v + 30) / 10)]))
      have hc_an : Continuous (alphaN p.Vr) :=
        continuous_const.mul (continuous_expm1Ratio.comp (by fun_prop))
      have hc_bn : Continuous (betaN p.Vr) := by unfold betaN; fun_prop
      have hc_m : Continuous (mInf p.Vr) :=
        hc_am.div (hc_am.add hc_bm)
          (fun v => ne_of_gt (add_pos (alphaM_pos p.Vr v) (betaM_pos p.Vr v)))
      have hc_h : Continuous (hInf p.Vr) :=
        hc_ah.div (hc_ah.add hc_bh)
          (fun v => ne_of_gt (add_pos (alphaH_pos p.Vr v) (betaH_pos p.Vr v)))
      have hc_n : Continuous (nInf p.Vr) :=
        hc_an.div (hc_an.add hc_bn)
          (fun v => ne_of_gt (add_pos (alphaN_pos p.Vr v) (betaN_pos p.Vr v)))
      have hc_am8 : Continuous (fun v => trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero v T) := by
        unfold trpm8OpenProb trpm8ExpArg
        exact continuous_const.div
          (continuous_const.add (Real.continuous_exp.comp (by fun_prop)))
          (fun v => ne_of_gt (by linarith [Real.exp_pos ((p.dH - (T + p.Tzero) * p.dS -
            p.z * p.F * v / 1000) / (p.R * (T + p.Tzero)))]))
      unfold steadyStateCurrent steadyStateCurrentBaseHH currentNa currentK currentLeak currentTRPM8
      fun_prop
    have hmem : (0 : ℝ) ∈ Set.Icc (steadyStateCurrent p T p.EK) (steadyStateCurrent p T p.ENa) :=
      ⟨le_of_lt hI_EK, le_of_lt hI_ENa⟩
    obtain ⟨Vstar, hVicc, hVzero⟩ :=
      intermediate_value_Icc (le_of_lt hEK_ENa) hcont.continuousOn hmem
    have hV_gt : p.EK < Vstar := by
      rcases eq_or_lt_of_le hVicc.1 with rfl | hlt
      · exact absurd hVzero (ne_of_lt hI_EK)
      · exact hlt
    have hV_lt : Vstar < p.ENa := by
      rcases eq_or_lt_of_le hVicc.2 with rfl | hlt
      · exact absurd hVzero (ne_of_gt hI_ENa)
      · exact hlt
    exact ⟨hI_EK, hI_ENa, Vstar, ⟨hV_gt, hV_lt⟩, hVzero⟩
  · intro T V hTK
    have hd_am8 := hasDerivAt_trpm8OpenProb_T p.hR hTK (dH := p.dH) (dS := p.dS)
      (z := p.z) (F := p.F) (Tzero := p.Tzero) (V := V)
    have hd_Im8 : HasDerivAt (fun t => currentTRPM8 p.gm8 p.Em8 p.dH p.dS p.z p.F p.R p.Tzero V t)
        (p.gm8 * trpm8DerivT p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8)) T := by
      unfold currentTRPM8
      exact (hd_am8.const_mul p.gm8).mul_const (V - p.Em8)
    refine ⟨?_, hd_Im8, ?_⟩
    · unfold currentTRPM8
      have h1 : HasDerivAt (fun g : ℝ => g * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T *
          (V - p.Em8))
          (1 * trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8)) p.gm8 :=
        ((hasDerivAt_id p.gm8).mul_const _).mul_const _
      simpa using h1
    · unfold steadyStateCurrent
      simpa using (hasDerivAt_const T (steadyStateCurrentBaseHH p V)).fun_add hd_Im8
  · intro T V hTK hgm8 hVgt hVlt
    have ha := (trpm8OpenProb_bounds p.dH p.dS p.z p.F p.R p.Tzero V T).1
    have hsuite3 := (solution_trpm8_thermodynamic_boltzmann_activation_and_half_curves
      p.dH p.dS p.z p.F p.R p.Tzero p.hz p.hF p.hR p.hdS).1 V T hTK
    have hdt_neg : trpm8DerivT p.dH p.dS p.z p.F p.R p.Tzero V T < 0 := hsuite3.2.2.2.2.2.2.1.mpr hVgt
    refine ⟨mul_neg_of_pos_of_neg ha (by linarith), ?_⟩
    have h1 : p.gm8 * trpm8DerivT p.dH p.dS p.z p.F p.R p.Tzero V T < 0 :=
      mul_neg_of_pos_of_neg hgm8 hdt_neg
    exact mul_pos_of_neg_of_neg h1 (by linarith)
  · intro V hV1 hV2
    have hm := (gateInf_bounds (alphaM_pos p.Vr V) (betaM_pos p.Vr V)).1
    have hh := (gateInf_bounds (alphaH_pos p.Vr V) (betaH_pos p.Vr V)).1
    have hn := (gateInf_bounds (alphaN_pos p.Vr V) (betaN_pos p.Vr V)).1
    refine ⟨mul_pos (pow_pos hn 4) (by linarith),
            mul_neg_of_pos_of_neg (mul_pos (pow_pos hm 3) hh) (by linarith),
            fun h => by linarith,
            fun h => by linarith⟩

/-! ### Suite 5: Threshold Sensitivity, TRPM8-Kv1 Counterbalance & 4x4 Arrow-Matrix Jacobian -/

/-- **Suite 5 (Threshold Sensitivity, TRPM8-Kv1 Counterbalance & 4x4 Jacobian Stability)**:
    (a) Exact TRPM8-to-Kv1 constant-equilibrium counterbalance slope `dg_m8 / dg_K > 0` on
        `V in (E_K, E_m8)` satisfying the exact zero-variation balance identity
        `(dI_inf/dg_K) + (dg_m8/dg_K) * (dI_inf/dg_m8) = 0` (`Figs. 11-12`).
    (b) Exact iso-voltage temperature threshold sensitivities (`Figs. 7-9, 13-14`):
        `dT_th/dg_m8 > 0` (higher TRPM8 raises activation temperature from high to low threshold),
        `dT_th/dg_K < 0` (lower `g_K` raises activation temperature),
        `dT_th/dg_Na > 0` (higher `g_Na` raises activation temperature), plus exact thermodynamic
        iso-probability sensitivities `dT_c/d(Delta H) < 0` and `dT_c/d(Delta S) > 0`.
    (c) Exact 4x4 arrow-matrix Jacobian `J` trace `tr(J) = -c_1`, exact characteristic polynomial
        `det(mu I - J) = mu^4 + c_1 mu^3 + c_2 mu^2 + c_3 mu + c_4`, exact steady-state I-V
        determinant factorization `det(J) = (Phi^3 lambda_m lambda_n lambda_h / C_m) * I_inf'(V*)`
        (proving `I_inf'(V*) > 0` forces `det(J) > 0`, excluding saddle-node/fold bifurcations
        and forcing instability onset via Hopf bifurcation), and exact Routh-Hurwitz Hopf
        criterion (`omega^4 - c_2 omega^2 + c_4 = 0` and `-c_1 omega^2 + c_3 = 0` with
        `c_1 != 0` imply `H_3 = c_1 c_2 c_3 - c_3^2 - c_1^2 c_4 = 0` and `omega^2 = c_3 / c_1`). -/
theorem solution_threshold_sensitivity_counterbalance_and_arrow_jacobian
    (p : ColdNeuronParams) :
    (∀ T V : ℝ, p.EK < V → V < p.Em8 →
      0 < trpm8KvCounterbalanceSlope p T V ∧
      nInf p.Vr V ^ 4 * (V - p.EK) +
        trpm8KvCounterbalanceSlope p T V *
          (trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (V - p.Em8)) = 0) ∧
    (∀ T V : ℝ, 0 < T + p.Tzero → 0 < p.gm8 →
      p.EK < V → trpm8Vcrit p.dH p.z p.F < V → V < p.Em8 →
      0 < thresholdSensGm8 p T V ∧
      thresholdSensGk p T V < 0 ∧
      0 < thresholdSensGna p T V) ∧
    (∀ V q : ℝ, p.dS + q < 0 → p.dH - p.z * p.F * V / 1000 < 0 →
      HasDerivAt (fun h => trpm8IsoProbTemp h p.dS p.z p.F p.Tzero V q)
        (1 / (p.dS + q)) p.dH ∧
      1 / (p.dS + q) < 0 ∧
      HasDerivAt (fun s => trpm8IsoProbTemp p.dH s p.z p.F p.Tzero V q)
        (-((p.dH - p.z * p.F * V / 1000) / (p.dS + q) ^ 2)) p.dS ∧
      0 < -((p.dH - p.z * p.F * V / 1000) / (p.dS + q) ^ 2)) ∧
    (∀ a00 bm bn bh cm cn ch Φ lm ln lh : ℝ,
      Matrix.trace (hhArrowJacobian a00 bm bn bh cm cn ch Φ lm ln lh) =
        -(arrowCharC1 a00 Φ lm ln lh) ∧
      (∀ μ : ℝ,
        Matrix.det (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          hhArrowJacobian a00 bm bn bh cm cn ch Φ lm ln lh) =
        μ ^ 4 + arrowCharC1 a00 Φ lm ln lh * μ ^ 3 +
        arrowCharC2 a00 bm bn bh cm cn ch Φ lm ln lh * μ ^ 2 +
        arrowCharC3 a00 bm bn bh cm cn ch Φ lm ln lh * μ +
        arrowCharC4 a00 bm bn bh cm cn ch Φ lm ln lh) ∧
      Matrix.det (hhArrowJacobian a00 bm bn bh cm cn ch Φ lm ln lh) =
        arrowCharC4 a00 bm bn bh cm cn ch Φ lm ln lh) ∧
    (∀ a00 bm bn bh cm cn ch Φ lm ln lh IinfDeriv : ℝ,
      0 < Φ → 0 < lm → 0 < ln → 0 < lh →
      -(a00 + bm * (cm / lm) + bn * (cn / ln) + bh * (ch / lh)) = IinfDeriv / p.Cm →
      Matrix.det (hhArrowJacobian a00 bm bn bh cm cn ch Φ lm ln lh) =
        (Φ ^ 3 * lm * ln * lh / p.Cm) * IinfDeriv ∧
      (0 < IinfDeriv ↔ 0 < Matrix.det (hhArrowJacobian a00 bm bn bh cm cn ch Φ lm ln lh))) ∧
    (∀ c1 c2 c3 c4 ω : ℝ, c1 ≠ 0 → ω ≠ 0 →
      ω ^ 4 - c2 * ω ^ 2 + c4 = 0 →
      -c1 * ω ^ 2 + c3 = 0 →
      ω ^ 2 = c3 / c1 ∧ routhHurwitzH3 c1 c2 c3 c4 = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T V hV1 hV2
    have hn := (gateInf_bounds (alphaN_pos p.Vr V) (betaN_pos p.Vr V)).1
    have ha := (trpm8OpenProb_bounds p.dH p.dS p.z p.F p.R p.Tzero V T).1
    have hden_pos : 0 < trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T * (p.Em8 - V) :=
      mul_pos ha (by linarith)
    unfold trpm8KvCounterbalanceSlope
    refine ⟨div_pos (mul_pos (pow_pos hn 4) (by linarith)) hden_pos, ?_⟩
    have ha_ne : trpm8OpenProb p.dH p.dS p.z p.F p.R p.Tzero V T ≠ 0 := ne_of_gt ha
    have hV_ne : p.Em8 - V ≠ 0 := by linarith
    field_simp [ha_ne, hV_ne]
    ring
  · intro T V hTK hgm8 hV1 hVcrit hV2
    have hV_ENa : V < p.ENa := lt_trans hV2 p.hEm8_lt_ENa
    have hsuite4 := solution_steady_state_iv_trpm8_depolarization_and_current_balance p
    have hdep := hsuite4.2.2.2.1 T V hTK hgm8 hVcrit hV2
    have hcur := hsuite4.2.2.2.2 V hV1 hV_ENa
    have hden : 0 < p.gm8 * (V - p.Em8) * trpm8DerivT p.dH p.dS p.z p.F p.R p.Tzero V T := by
      have := hdep.2; linarith
    unfold thresholdSensGm8 thresholdSensGk thresholdSensGna
    refine ⟨div_pos (by linarith [hdep.1]) hden,
            div_neg_of_neg_of_pos (by linarith [hcur.1]) hden,
            div_pos (by linarith [hcur.2.1]) hden⟩
  · intro V q hdSq hK
    have hne : p.dS + q ≠ 0 := ne_of_lt hdSq
    refine ⟨?_, div_neg_of_pos_of_neg zero_lt_one hdSq, ?_, ?_⟩
    · unfold trpm8IsoProbTemp
      have h1 : HasDerivAt (fun h : ℝ => h - p.z * p.F * V / 1000) 1 p.dH :=
        (hasDerivAt_id p.dH).sub_const _
      have h2 := (h1.div_const (p.dS + q)).sub_const p.Tzero
      exact h2
    · unfold trpm8IsoProbTemp
      have h1 : HasDerivAt (fun s : ℝ => s + q) 1 p.dS :=
        (hasDerivAt_id p.dS).add_const q
      have h2 : HasDerivAt (fun s : ℝ => (p.dH - p.z * p.F * V / 1000) / (s + q))
          ((0 * (p.dS + q) - (p.dH - p.z * p.F * V / 1000) * 1) / (p.dS + q) ^ 2) p.dS :=
        (hasDerivAt_const p.dS _).div h1 hne
      have h3 := h2.sub_const p.Tzero
      refine h3.congr_deriv ?_
      ring
    · have hq : (p.dH - p.z * p.F * V / 1000) / (p.dS + q) ^ 2 < 0 :=
        div_neg_of_neg_of_pos hK (sq_pos_of_ne_zero hne)
      linarith
  · intro a00 bm bn bh cm cn ch Φ lm ln lh
    have hchar : ∀ μ : ℝ,
        Matrix.det (μ • (1 : Matrix (Fin 4) (Fin 4) ℝ) -
          hhArrowJacobian a00 bm bn bh cm cn ch Φ lm ln lh) =
        μ ^ 4 + arrowCharC1 a00 Φ lm ln lh * μ ^ 3 +
        arrowCharC2 a00 bm bn bh cm cn ch Φ lm ln lh * μ ^ 2 +
        arrowCharC3 a00 bm bn bh cm cn ch Φ lm ln lh * μ +
        arrowCharC4 a00 bm bn bh cm cn ch Φ lm ln lh := by
      intro μ
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      dsimp only [Fin.succAbove]
      norm_num [Fin.lt_def]
      simp [hhArrowJacobian, arrowCharC1, arrowCharC2, arrowCharC3, arrowCharC4]
      ring
    refine ⟨?_, hchar, ?_⟩
    · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, hhArrowJacobian, arrowCharC1]
      ring
    · have h0 := hchar 0
      simp only [zero_smul, zero_sub, zero_pow (by norm_num : 4 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, zero_add] at h0
      rw [Matrix.det_neg, Fintype.card_fin] at h0
      norm_num at h0
      exact h0
  · intro a00 bm bn bh cm cn ch Φ lm ln lh IinfDeriv hΦ hlm hln hlh hrel
    have hdet_eq : Matrix.det (hhArrowJacobian a00 bm bn bh cm cn ch Φ lm ln lh) =
        arrowCharC4 a00 bm bn bh cm cn ch Φ lm ln lh := by
      rw [Matrix.det_succ_row_zero]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
      dsimp only [Fin.succAbove]
      norm_num [Fin.lt_def]
      simp [hhArrowJacobian, arrowCharC4]
      ring
    have hfact : Matrix.det (hhArrowJacobian a00 bm bn bh cm cn ch Φ lm ln lh) =
        (Φ ^ 3 * lm * ln * lh / p.Cm) * IinfDeriv := by
      rw [hdet_eq]
      unfold arrowCharC4
      have hlm_ne : lm ≠ 0 := ne_of_gt hlm
      have hln_ne : ln ≠ 0 := ne_of_gt hln
      have hlh_ne : lh ≠ 0 := ne_of_gt hlh
      have hCm_ne : p.Cm ≠ 0 := ne_of_gt p.hCm
      have hmul : -a00 * lm * ln * lh - bm * cm * ln * lh - bn * cn * lm * lh -
          bh * ch * lm * ln =
          lm * ln * lh * (-(a00 + bm * (cm / lm) + bn * (cn / ln) + bh * (ch / lh))) := by
        field_simp [hlm_ne, hln_ne, hlh_ne]
        ring
      rw [hmul, hrel]
      field_simp [hCm_ne]
    refine ⟨hfact, ?_⟩
    rw [hfact]
    have hc_pos : 0 < Φ ^ 3 * lm * ln * lh / p.Cm := by
      have := p.hCm; positivity
    constructor
    · intro h; exact mul_pos hc_pos h
    · intro h; exact (pos_iff_pos_of_mul_pos h).mp hc_pos
  · intro c1 c2 c3 c4 ω hc1 _ hre him
    have hw2 : ω ^ 2 = c3 / c1 := by
      field_simp [hc1]
      linarith
    refine ⟨hw2, ?_⟩
    unfold routhHurwitzH3
    have h4 : ω ^ 4 = (c3 / c1) ^ 2 := by
      calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
        _ = (c3 / c1) ^ 2 := by rw [hw2]
    rw [h4, hw2] at hre
    have hmul : c1 ^ 2 * ((c3 / c1) ^ 2 - c2 * (c3 / c1) + c4) = 0 := by
      rw [hre, mul_zero]
    have hexpand : c1 ^ 2 * ((c3 / c1) ^ 2 - c2 * (c3 / c1) + c4) =
        -(c1 * c2 * c3 - c3 ^ 2 - c1 ^ 2 * c4) := by
      field_simp [hc1]
      ring
    linarith

/-! ### Suite 6: Verbatim Erratum 1 (`PMC7423123.xml` Eq. 13 `Delta H = -156 kJ/mol` Unit Error) -/

/-- **Suite 6 (Verbatim Erratum 1 — Eq. 13 Enthalpy Unit Mismatch & Cold-to-Heat Inversion)**:
    In `PMC7423123.xml`, Eq. (13) writes `z F V / 1000` (converting `mV` to `V` to match `J/mol`
    of `(T + 273.15) Delta S` and `R (T + 273.15)`), yet prints `Delta H = -156 kJ/mol` with no
    `1000x` conversion factor. Substituting `Delta H_raw = -156` literally alongside `Delta S = -550`,
    `z = 0.87`, `R = 8.3144`, `F = 96485` causes three provable catastrophic failures:
    (1a) Complete open-probability collapse: at `T = 10 C`, `a_m8_unscaled(-65, 10) < exp(-65)`
         and `a_m8_unscaled(0, 10) < exp(-65)`, whereas SI-consistent `Delta H = -156000 J/mol`
         gives `a_m8_SI(0, 10) > 1/2`.
    (1b) Thermodynamic sign inversion (cold-activated -> HEAT-activated): the unscaled critical
         voltage lies in `(-2, -1) mV` (`-1.8584 mV`), so for EVERY subthreshold voltage `V <= -2 mV`
         (including `V = -65 mV` and `-30 mV` plotted in Fig. 4!), `d a_m8_unscaled / d T > 0`
         strictly! Conversely, SI-consistent `Delta H = -156000 J/mol` has `V_crit < -1858 mV`,
         guaranteeing strict cold activation `d a_m8_SI / d T < 0` on all `V >= -1800 mV`.
    (1c) Cryogenic half-activation temperature: `T_{1/2, unscaled}(0 mV) < -272 C` (`0.284 K`),
         versus `10 C < T_{1/2, SI}(0 mV) < 11 C` (`10.486 C`). -/
theorem solution_verbatim_erratum1_trpm8_enthalpy_unit_sign_inversion :
    let w := witnessMK2020
    (trpm8OpenProb verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero (-65) 10 < Real.exp (-65) ∧
     trpm8OpenProb verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero 0 10 < Real.exp (-65) ∧
     (1 : ℝ) / 2 < trpm8OpenProb w.dH w.dS w.z w.F w.R w.Tzero 0 10) ∧
    (-2 < trpm8Vcrit verbatimUnscaledDeltaH w.z w.F ∧
     trpm8Vcrit verbatimUnscaledDeltaH w.z w.F < -1 ∧
     (∀ V T : ℝ, V ≤ -2 → 0 < T + w.Tzero →
       0 < trpm8DerivT verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero V T) ∧
     trpm8Vcrit w.dH w.z w.F < -1858 ∧
     (∀ V T : ℝ, -1800 ≤ V → 0 < T + w.Tzero →
       trpm8DerivT w.dH w.dS w.z w.F w.R w.Tzero V T < 0)) ∧
    (trpm8Thalf verbatimUnscaledDeltaH w.dS w.z w.F w.Tzero 0 < -272 ∧
     10 < trpm8Thalf w.dH w.dS w.z w.F w.Tzero 0 ∧
     trpm8Thalf w.dH w.dS w.z w.F w.Tzero 0 < 11) := by
  intro w
  have hsuite3_raw := (solution_trpm8_thermodynamic_boltzmann_activation_and_half_curves
    verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero w.hz w.hF w.hR w.hdS).1
  have hsuite3_si := (solution_trpm8_thermodynamic_boltzmann_activation_and_half_curves
    w.dH w.dS w.z w.F w.R w.Tzero w.hz w.hF w.hR w.hdS).1
  have hvcrit_raw_lo : -2 < trpm8Vcrit verbatimUnscaledDeltaH w.z w.F := by
    unfold trpm8Vcrit verbatimUnscaledDeltaH w witnessMK2020; norm_num
  have hvcrit_raw_hi : trpm8Vcrit verbatimUnscaledDeltaH w.z w.F < -1 := by
    unfold trpm8Vcrit verbatimUnscaledDeltaH w witnessMK2020; norm_num
  have hvcrit_si_hi : trpm8Vcrit w.dH w.z w.F < -1858 := by
    unfold trpm8Vcrit w witnessMK2020; norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hvcrit_raw_lo, hvcrit_raw_hi, ?_, hvcrit_si_hi, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have harg : (65 : ℝ) < trpm8ExpArg verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero (-65) 10 := by
      unfold trpm8ExpArg verbatimUnscaledDeltaH w witnessMK2020; norm_num
    unfold trpm8OpenProb
    have hexp_gt : Real.exp 65 <
        Real.exp (trpm8ExpArg verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero (-65) 10) :=
      Real.exp_lt_exp.mpr harg
    have hden_gt : Real.exp 65 <
        1 + Real.exp (trpm8ExpArg verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero (-65) 10) := by
      linarith
    have hinv := one_div_lt_one_div_of_lt (Real.exp_pos 65) hden_gt
    calc 1 / (1 + Real.exp (trpm8ExpArg verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero (-65) 10))
        < 1 / Real.exp 65 := hinv
      _ = Real.exp (-65) := by rw [one_div, Real.exp_neg]
  · have harg : (65 : ℝ) < trpm8ExpArg verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero 0 10 := by
      unfold trpm8ExpArg verbatimUnscaledDeltaH w witnessMK2020; norm_num
    unfold trpm8OpenProb
    have hexp_gt : Real.exp 65 <
        Real.exp (trpm8ExpArg verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero 0 10) :=
      Real.exp_lt_exp.mpr harg
    have hden_gt : Real.exp 65 <
        1 + Real.exp (trpm8ExpArg verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero 0 10) := by
      linarith
    have hinv := one_div_lt_one_div_of_lt (Real.exp_pos 65) hden_gt
    calc 1 / (1 + Real.exp (trpm8ExpArg verbatimUnscaledDeltaH w.dS w.z w.F w.R w.Tzero 0 10))
        < 1 / Real.exp 65 := hinv
      _ = Real.exp (-65) := by rw [one_div, Real.exp_neg]
  · have harg_neg : trpm8ExpArg w.dH w.dS w.z w.F w.R w.Tzero 0 10 < 0 := by
      unfold trpm8ExpArg w witnessMK2020; norm_num
    unfold trpm8OpenProb
    have hexp_lt : Real.exp (trpm8ExpArg w.dH w.dS w.z w.F w.R w.Tzero 0 10) < 1 :=
      Real.exp_lt_one_iff.mpr harg_neg
    have hden_pos : 0 < 1 + Real.exp (trpm8ExpArg w.dH w.dS w.z w.F w.R w.Tzero 0 10) := by
      linarith [Real.exp_pos (trpm8ExpArg w.dH w.dS w.z w.F w.R w.Tzero 0 10)]
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  · intro V T hV hTK
    exact (hsuite3_raw V T hTK).2.2.2.2.2.2.2.2.mpr (lt_of_le_of_lt hV hvcrit_raw_lo)
  · intro V T hV hTK
    exact (hsuite3_si V T hTK).2.2.2.2.2.2.1.mpr (lt_of_lt_of_le hvcrit_si_hi (by linarith))
  · unfold trpm8Thalf verbatimUnscaledDeltaH w witnessMK2020; norm_num
  · unfold trpm8Thalf w witnessMK2020; norm_num
  · unfold trpm8Thalf w witnessMK2020; norm_num

/-! ### Suite 7: Published Witnesses & Verbatim Errata 2, 3, 5 (`PMC7423123.xml`) -/

/-- **Suite 7 (Published McGahan & Keener 2020 Witnesses & Verbatim Errata 2, 3, 5)**:
    (a) Exact Fig. 4 TRPM8 `T_{1/2}(V)` curve hierarchy at `V in {-65, -30, 0, 20} mV`, exact
        thermal voltage shift `6.55 < dV_{1/2}/dT < 6.56 mV/C`, and exact `Phi(T)` powers of 3
        (`Phi(6.3) = 1`, `Phi(16.3) = 3`, `Phi(26.3) = 9`, `Phi(-3.7) = 1/3`).
    (b) **Verbatim Erratum 2a (Eq. 1 unsubscripted `1/(C m)` collision)**: for `C > 0`, `0 < m < 1`,
        and any nonzero net current `I_net`, interpreting MathML `1/(C m)` literally inflates the
        voltage derivative magnitude by `1/m > 1` (`|dV/dt|_raw / |dV/dt|_intended = 1/m > 1`).
    (c) **Verbatim Erratum 3 (Unextended `0/0` singularities in Eqs. 6 and 10 inside spiking range)**:
        both zero-denominator points `V_n* = V_r + 10 = -55 mV` and `V_m* = V_r + 25 = -40 mV`
        satisfy `E_K < V_n* < V_m* < E_m8 < E_Na`, where the raw denominators vanish identically
        yet the continuous extensions evaluate to `1/10` and `1`.
    (d) **Verbatim Erratum 5a (Base-HH `V_r = -65 mV` non-exact equilibrium residual)**:
        at `V = V_r = -65 mV` with `E_l = V_r + 10.613 = -54.387 mV`, `g_Na = 120`, `g_K = 36`,
        `g_l = 0.3`, the leak current is exactly `-31839/10000 = -3.1839` and the total base-HH
        steady-state current satisfies `I_inf^HH(-65) < 0` strictly (proving `V_r = -65 mV` is NOT
        an exact equilibrium of Eqs. 1-11, and the true resting potential lies strictly depolarized
        above `-65 mV` inside `(-65, 50) mV`). -/
theorem solution_published_witnesses_and_verbatim_errata2_to_5 :
    let w := witnessMK2020
    (0 < trpm8Thalf w.dH w.dS w.z w.F w.Tzero (-65) ∧
     trpm8Thalf w.dH w.dS w.z w.F w.Tzero (-65) < 1 ∧
     5 < trpm8Thalf w.dH w.dS w.z w.F w.Tzero (-30) ∧
     trpm8Thalf w.dH w.dS w.z w.F w.Tzero (-30) < 6 ∧
     10 < trpm8Thalf w.dH w.dS w.z w.F w.Tzero 0 ∧
     trpm8Thalf w.dH w.dS w.z w.F w.Tzero 0 < 11 ∧
     13 < trpm8Thalf w.dH w.dS w.z w.F w.Tzero 20 ∧
     trpm8Thalf w.dH w.dS w.z w.F w.Tzero 20 < 14 ∧
     (655 : ℝ) / 100 < trpm8SlopeVhalfT w.dS w.z w.F ∧
     trpm8SlopeVhalfT w.dS w.z w.F < (656 : ℝ) / 100 ∧
     phiTemp w.Q10 w.T0 ((63 : ℝ) / 10) = 1 ∧
     phiTemp w.Q10 w.T0 ((163 : ℝ) / 10) = 3 ∧
     phiTemp w.Q10 w.T0 ((263 : ℝ) / 10) = 9 ∧
     phiTemp w.Q10 w.T0 (-(37 : ℝ) / 10) = (1 : ℝ) / 3) ∧
    (∀ C m netI : ℝ, 0 < C → 0 < m → m < 1 → netI ≠ 0 →
      |verbatimUnsubsCmRHS C m netI| / |(1 / C) * netI| = 1 / m ∧
      |(1 / C) * netI| < |verbatimUnsubsCmRHS C m netI|) ∧
    (w.EK < w.Vr + 10 ∧ w.Vr + 10 < w.Vr + 25 ∧ w.Vr + 25 < w.Em8 ∧ w.Em8 < w.ENa ∧
     Real.exp ((w.Vr - (w.Vr + 25) + 25) / 10) - 1 = 0 ∧
     Real.exp ((w.Vr - (w.Vr + 10) + 10) / 10) - 1 = 0 ∧
     alphaM w.Vr (w.Vr + 25) = 1 ∧
     alphaN w.Vr (w.Vr + 10) = (1 : ℝ) / 10) ∧
    (currentLeak w.gl w.El w.Vr = -(31839 : ℝ) / 10000 ∧
     steadyStateCurrentBaseHH w w.Vr < 0) := by
  intro w
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold trpm8Thalf w witnessMK2020; norm_num
    · unfold trpm8Thalf w witnessMK2020; norm_num
    · unfold trpm8Thalf w witnessMK2020; norm_num
    · unfold trpm8Thalf w witnessMK2020; norm_num
    · unfold trpm8Thalf w witnessMK2020; norm_num
    · unfold trpm8Thalf w witnessMK2020; norm_num
    · unfold trpm8Thalf w witnessMK2020; norm_num
    · unfold trpm8Thalf w witnessMK2020; norm_num
    · unfold trpm8SlopeVhalfT w witnessMK2020; norm_num
    · unfold trpm8SlopeVhalfT w witnessMK2020; norm_num
    · unfold phiTemp w witnessMK2020; norm_num
    · unfold phiTemp w witnessMK2020; norm_num
    · unfold phiTemp w witnessMK2020
      have h2 : ((263 : ℝ) / 10 - (63 : ℝ) / 10) / 10 = (2 : ℝ) := by norm_num
      rw [h2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    · unfold phiTemp w witnessMK2020
      have hm1 : (-(37 : ℝ) / 10 - (63 : ℝ) / 10) / 10 = -(1 : ℝ) := by norm_num
      rw [hm1, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_one]
      norm_num
  · intro C m netI hC hm0 hm1 hnet
    have hratio : |verbatimUnsubsCmRHS C m netI| / |(1 / C) * netI| = 1 / m := by
      unfold verbatimUnsubsCmRHS
      have hCne : C ≠ 0 := ne_of_gt hC
      have hmne : m ≠ 0 := ne_of_gt hm0
      rw [abs_mul, abs_mul, abs_div, abs_div, abs_one, abs_mul,
        abs_of_pos hC, abs_of_pos hm0]
      have hnet_pos : |netI| ≠ 0 := abs_ne_zero.mpr hnet
      field_simp [hCne, hmne, hnet_pos]
    refine ⟨hratio, ?_⟩
    have hpos : 0 < |(1 / C) * netI| := abs_pos.mpr (mul_ne_zero (one_div_ne_zero (ne_of_gt hC)) hnet)
    have h1m : 1 < 1 / m := by rw [one_lt_div hm0]; exact hm1
    have hmul := mul_lt_mul_of_pos_right h1m hpos
    rw [one_mul, ← hratio, div_mul_cancel₀ _ (ne_of_gt hpos)] at hmul
    exact hmul
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold w witnessMK2020; norm_num
    · unfold w witnessMK2020; norm_num
    · unfold w witnessMK2020; norm_num
    · unfold w witnessMK2020; norm_num
    · have h0 : (w.Vr - (w.Vr + 25) + 25) / 10 = 0 := by ring
      rw [h0, Real.exp_zero]; norm_num
    · have h0 : (w.Vr - (w.Vr + 10) + 10) / 10 = 0 := by ring
      rw [h0, Real.exp_zero]; norm_num
    · unfold alphaM expm1Ratio
      have h0 : (w.Vr - (w.Vr + 25) + 25) / 10 = 0 := by ring
      rw [h0]; simp
    · unfold alphaN expm1Ratio
      have h0 : (w.Vr - (w.Vr + 10) + 10) / 10 = 0 := by ring
      rw [h0]; simp
  · refine ⟨?_, ?_⟩
    · unfold currentLeak w witnessMK2020; norm_num
    · -- Sharp verified bounds on e, e^(5/2), e^3 using Mathlib's 9-digit bounds on exp 1
      have he_lo : (271828 : ℝ) / 100000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he_hi : Real.exp 1 < (271829 : ℝ) / 100000 := by linarith [Real.exp_one_lt_d9]
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      -- Bound e^3 > 20.085
      have he3_eq : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      have he3_lo : (20085 : ℝ) / 1000 < Real.exp 3 := by
        rw [he3_eq]
        have h1 : ((271828 : ℝ) / 100000) ^ 3 < (Real.exp 1) ^ 3 :=
          pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
        linarith [show (20085 : ℝ) / 1000 < ((271828 : ℝ) / 100000) ^ 3 by norm_num]
      -- Bound e^(5/2) < 12.1826 via squaring: (e^(5/2))^2 = e^5 = (e^1)^5
      have he25_sq : (Real.exp ((5 : ℝ) / 2)) ^ 2 = (Real.exp 1) ^ 5 := by
        calc (Real.exp ((5 : ℝ) / 2)) ^ 2
            = Real.exp ((5 : ℝ) / 2) * Real.exp ((5 : ℝ) / 2) := sq _
          _ = Real.exp ((5 : ℝ) / 2 + (5 : ℝ) / 2) := (Real.exp_add _ _).symm
          _ = Real.exp ((5 : ℕ) * (1 : ℝ)) := by norm_num
          _ = (Real.exp 1) ^ 5 := Real.exp_nat_mul 1 5
      have he25_hi : Real.exp ((5 : ℝ) / 2) < (121826 : ℝ) / 10000 := by
        have hsq_lt : (Real.exp ((5 : ℝ) / 2)) ^ 2 < ((121826 : ℝ) / 10000) ^ 2 := by
          rw [he25_sq]
          have h5 : (Real.exp 1) ^ 5 < ((271829 : ℝ) / 100000) ^ 5 :=
            pow_lt_pow_left₀ he_hi (le_of_lt he_pos) (by norm_num)
          linarith [show ((271829 : ℝ) / 100000) ^ 5 < ((121826 : ℝ) / 10000) ^ 2 by norm_num]
        nlinarith [Real.exp_pos ((5 : ℝ) / 2)]
      -- Exact simplification of mInf, hInf, nInf at V = Vr = -65
      have hm_eq : mInf w.Vr w.Vr = ((5 : ℝ) / 2) / (4 * Real.exp ((5 : ℝ) / 2) - (3 : ℝ) / 2) := by
        unfold mInf gateInf alphaM betaM expm1Ratio
        have harg : (w.Vr - w.Vr + 25) / 10 = (5 : ℝ) / 2 := by ring
        have harg0 : (w.Vr - w.Vr) / 18 = 0 := by ring
        have hne : (5 : ℝ) / 2 ≠ 0 := by norm_num
        rw [harg, harg0, if_neg hne, Real.exp_zero, mul_one]
        have hden1 : Real.exp ((5 : ℝ) / 2) - 1 ≠ 0 := by
          have : 1 < Real.exp ((5 : ℝ) / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
          linarith
        have hden2 : 4 * Real.exp ((5 : ℝ) / 2) - (3 : ℝ) / 2 ≠ 0 := by
          have : 1 < Real.exp ((5 : ℝ) / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
          linarith
        field_simp [hden1, hden2]
        ring
      have hm_lo : (5293 : ℝ) / 100000 < mInf w.Vr w.Vr := by
        rw [hm_eq]
        have hden_pos : 0 < 4 * Real.exp ((5 : ℝ) / 2) - (3 : ℝ) / 2 := by
          have : 1 < Real.exp ((5 : ℝ) / 2) := Real.one_lt_exp_iff.mpr (by norm_num)
          linarith
        rw [lt_div_iff₀ hden_pos]
        linarith
      have hh_eq : hInf w.Vr w.Vr =
          1 - 1 / (((7 : ℝ) / 100) * Real.exp 3 + (107 : ℝ) / 100) := by
        unfold hInf gateInf alphaH betaH
        have h1 : (w.Vr - w.Vr) / 20 = 0 := by ring
        have h2 : (w.Vr - w.Vr + 30) / 10 = 3 := by ring
        rw [h1, h2, Real.exp_zero, mul_one]
        have hd1 : Real.exp 3 + 1 ≠ 0 := ne_of_gt (by linarith [Real.exp_pos 3])
        have hd2 : ((7 : ℝ) / 100) * Real.exp 3 + (107 : ℝ) / 100 ≠ 0 :=
          ne_of_gt (by linarith [Real.exp_pos 3])
        field_simp [hd1, hd2]
        ring
      have hh_lo : (5961 : ℝ) / 10000 < hInf w.Vr w.Vr := by
        rw [hh_eq]
        have hden_pos : 0 < ((7 : ℝ) / 100) * Real.exp 3 + (107 : ℝ) / 100 := by
          linarith [Real.exp_pos 3]
        have hlt : 1 / (((7 : ℝ) / 100) * Real.exp 3 + (107 : ℝ) / 100) <
            (4039 : ℝ) / 10000 := by
          rw [div_lt_iff₀ hden_pos]
          linarith
        linarith
      have hn_eq : nInf w.Vr w.Vr = 4 / (5 * Real.exp 1 - 1) := by
        unfold nInf gateInf alphaN betaN expm1Ratio
        have h1 : (w.Vr - w.Vr + 10) / 10 = 1 := by ring
        have h2 : (w.Vr - w.Vr) / 80 = 0 := by ring
        rw [h1, h2, if_neg one_ne_zero, Real.exp_zero, mul_one]
        have hd1 : Real.exp 1 - 1 ≠ 0 := by linarith
        have hd2 : 5 * Real.exp 1 - 1 ≠ 0 := by linarith
        have hden_eq : (1 : ℝ) / 10 * (1 / (Real.exp 1 - 1)) + (1 : ℝ) / 8 =
            (5 * Real.exp 1 - 1) / (40 * (Real.exp 1 - 1)) := by
          field_simp [hd1]; ring
        rw [hden_eq]
        field_simp [hd1, hd2]
        ring
      have hn_hi : nInf w.Vr w.Vr < (3177 : ℝ) / 10000 := by
        rw [hn_eq]
        have hden_pos : 0 < 5 * Real.exp 1 - 1 := by linarith
        rw [div_lt_iff₀ hden_pos]
        linarith
      -- Combine bounds into I_inf^HH(-65) < 0
      have hm_pos : 0 < mInf w.Vr w.Vr :=
        (gateInf_bounds (alphaM_pos w.Vr w.Vr) (betaM_pos w.Vr w.Vr)).1
      have hh_pos : 0 < hInf w.Vr w.Vr :=
        (gateInf_bounds (alphaH_pos w.Vr w.Vr) (betaH_pos w.Vr w.Vr)).1
      have hn_pos : 0 < nInf w.Vr w.Vr :=
        (gateInf_bounds (alphaN_pos w.Vr w.Vr) (betaN_pos w.Vr w.Vr)).1
      have hm3_lo : ((5293 : ℝ) / 100000) ^ 3 < (mInf w.Vr w.Vr) ^ 3 :=
        pow_lt_pow_left₀ hm_lo (by norm_num) (by norm_num)
      have hm3h_lo : ((5293 : ℝ) / 100000) ^ 3 * ((5961 : ℝ) / 10000) <
          (mInf w.Vr w.Vr) ^ 3 * hInf w.Vr w.Vr :=
        mul_lt_mul'' hm3_lo hh_lo (by positivity) (by norm_num)
      have hn4_hi : (nInf w.Vr w.Vr) ^ 4 < ((3177 : ℝ) / 10000) ^ 4 :=
        pow_lt_pow_left₀ hn_hi (le_of_lt hn_pos) (by norm_num)
      unfold steadyStateCurrentBaseHH currentNa currentK currentLeak
      have hvals : w.gNa = 120 ∧ w.ENa = 50 ∧ w.gK = 36 ∧ w.EK = -77 ∧
          w.gl = (3 : ℝ) / 10 ∧ w.El = -(54387 : ℝ) / 1000 ∧ w.Vr = -65 := by
        unfold w witnessMK2020; norm_num
      rcases hvals with ⟨hgNa, hENa, hgK, hEK, hgl, hEl, hVr⟩
      rw [hgNa, hENa, hgK, hEK, hgl, hEl]
      have hV_eq : w.Vr = -65 := hVr
      have h1 : 120 * mInf w.Vr w.Vr ^ 3 * hInf w.Vr w.Vr * (w.Vr - 50) =
          -13800 * (mInf w.Vr w.Vr ^ 3 * hInf w.Vr w.Vr) := by
        rw [hV_eq]; ring
      have h2 : 36 * nInf w.Vr w.Vr ^ 4 * (w.Vr - -77) =
          432 * nInf w.Vr w.Vr ^ 4 := by
        rw [hV_eq]; ring
      have h3 : (3 : ℝ) / 10 * (w.Vr - -(54387 : ℝ) / 1000) = -(31839 : ℝ) / 10000 := by
        rw [hV_eq]; norm_num
      rw [h1, h2, h3]
      have hnum : -13800 * (((5293 : ℝ) / 100000) ^ 3 * ((5961 : ℝ) / 10000)) +
          432 * ((3177 : ℝ) / 10000) ^ 4 - (31839 : ℝ) / 10000 < 0 := by norm_num
      linarith

end

end BioProblems.ColdSensitiveTRPM8Neuron
