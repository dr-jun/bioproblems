import BioProblems.Statements.ActionPotentialInitiationClasses

/-!
# Formal Proofs for Biophysical Basis of Three Distinct Action Potential Initiation Mechanisms

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites for:
S. A. Prescott, Y. De Koninck & T. J. Sejnowski (2008),
*Biophysical Basis for Three Distinct Dynamical Mechanisms of Action Potential Initiation*,
*PLoS Computational Biology* 4(10): e1000198, DOI:10.1371/journal.pcbi.1000198,
`PMC2551735`, `PMID:18846205`.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, ZERO `native_decide`, and depend strictly
on standard Lean axioms `{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.ActionPotentialInitiationClasses

noncomputable section

/-! ### Auxiliary Hyperbolic, Analytic & Monotonicity Lemmas -/

private lemma cosh_pos (x : ℝ) : 0 < Real.cosh x :=
  lt_of_lt_of_le zero_lt_one (Real.one_le_cosh x)

private lemma hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  have hc_ne : Real.cosh x ≠ 0 := ne_of_gt (cosh_pos x)
  have hdiv : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / (Real.cosh x) ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc_ne
  have hfun : (fun t => Real.sinh t / Real.cosh t) = Real.tanh := by
    funext t; exact (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hfun] at hdiv
  have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have h := Real.cosh_sq_sub_sinh_sq x
    nlinarith
  rw [hnum] at hdiv
  exact hdiv

private lemma tanh_bounds (x : ℝ) : -1 < Real.tanh x ∧ Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hd : 0 < (Real.exp x + Real.exp (-x)) / 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hd]; linarith
  · rw [div_lt_iff₀ hd]; linarith

private lemma half_one_add_tanh_eq_inv (x : ℝ) :
    (1 + Real.tanh x) / 2 = (1 + Real.exp (-2 * x))⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h1 : 0 < Real.exp x := Real.exp_pos x
  have h2 : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hd1 : (Real.exp x + Real.exp (-x)) / 2 ≠ 0 := ne_of_gt (by linarith)
  have hd2 : 1 + Real.exp (-2 * x) ≠ 0 := ne_of_gt (by linarith [Real.exp_pos (-2 * x)])
  have hexp : Real.exp (-2 * x) = Real.exp (-x) * (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
  rw [hexp]
  have hx_ne : Real.exp x ≠ 0 := ne_of_gt h1
  field_simp [hd1, hd2, hx_ne]
  ring

private lemma sigGate_eq_y4 (V beta gamma : ℝ) :
    let y := Real.exp ((V - beta) / (2 * gamma))
    sigGate V beta gamma = y ^ 4 / (1 + y ^ 4) := by
  intro y
  unfold sigGate
  rw [half_one_add_tanh_eq_inv]
  have hy_pos : 0 < y := Real.exp_pos _
  have hy4 : y ^ 4 = Real.exp (2 * ((V - beta) / gamma)) := by
    change (Real.exp ((V - beta) / (2 * gamma))) ^ 4 = _
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hneg : Real.exp (-2 * ((V - beta) / gamma)) = (y ^ 4)⁻¹ := by
    rw [hy4, ← Real.exp_neg]; congr 1; ring
  rw [hneg]
  have hy4_ne : y ^ 4 ≠ 0 := ne_of_gt (pow_pos hy_pos 4)
  have hd_ne : 1 + y ^ 4 ≠ 0 := ne_of_gt (by positivity)
  field_simp [hy4_ne, hd_ne]; ring

private lemma sigGate_core (V beta gamma : ℝ) (hg : 0 < gamma) :
    0 < sigGate V beta gamma ∧ sigGate V beta gamma < 1 ∧
    sigGate V beta gamma = (1 + Real.exp (-2 * ((V - beta) / gamma)))⁻¹ ∧
    HasDerivAt (fun v => sigGate v beta gamma) (sigGateDeriv V beta gamma) V ∧
    sigGateDeriv V beta gamma = (2 / gamma) * sigGate V beta gamma * (1 - sigGate V beta gamma) ∧
    0 < sigGateDeriv V beta gamma := by
  have ht := tanh_bounds ((V - beta) / gamma)
  have hs_pos : 0 < sigGate V beta gamma := by unfold sigGate; linarith
  have hs_lt1 : sigGate V beta gamma < 1 := by unfold sigGate; linarith
  have hinv : sigGate V beta gamma = (1 + Real.exp (-2 * ((V - beta) / gamma)))⁻¹ := by
    unfold sigGate; exact half_one_add_tanh_eq_inv _
  have hlin : HasDerivAt (fun v => (v - beta) / gamma) (1 / gamma) V := by
    have h1 : HasDerivAt (fun v => v - beta) 1 V := (hasDerivAt_id V).sub_const beta
    simpa [div_eq_mul_inv] using h1.div_const gamma
  have htanh : HasDerivAt (fun v => Real.tanh ((v - beta) / gamma))
      ((1 / (Real.cosh ((V - beta) / gamma)) ^ 2) * (1 / gamma)) V := by
    simpa [Function.comp_def] using (hasDerivAt_tanh_real ((V - beta) / gamma)).comp V hlin
  have hderiv : HasDerivAt (fun v => sigGate v beta gamma) (sigGateDeriv V beta gamma) V := by
    have h1 : HasDerivAt (fun v => (1 + Real.tanh ((v - beta) / gamma)) / 2)
        (((1 / (Real.cosh ((V - beta) / gamma)) ^ 2) * (1 / gamma)) / 2) V :=
      (htanh.const_add 1).div_const 2
    have heq : ((1 / (Real.cosh ((V - beta) / gamma)) ^ 2) * (1 / gamma)) / 2 =
        sigGateDeriv V beta gamma := by
      unfold sigGateDeriv
      have hc_ne : Real.cosh ((V - beta) / gamma) ≠ 0 := ne_of_gt (cosh_pos _)
      have hg_ne : gamma ≠ 0 := ne_of_gt hg
      field_simp [hc_ne, hg_ne]
    rw [heq] at h1
    exact h1
  have hprod : sigGateDeriv V beta gamma =
      (2 / gamma) * sigGate V beta gamma * (1 - sigGate V beta gamma) := by
    unfold sigGateDeriv sigGate
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc_ne : Real.cosh ((V - beta) / gamma) ≠ 0 := ne_of_gt (cosh_pos _)
    have hg_ne : gamma ≠ 0 := ne_of_gt hg
    have hid : Real.cosh ((V - beta) / gamma) ^ 2 - Real.sinh ((V - beta) / gamma) ^ 2 = 1 :=
      Real.cosh_sq_sub_sinh_sq _
    field_simp [hc_ne, hg_ne]
    nlinarith
  have hd_pos : 0 < sigGateDeriv V beta gamma := by
    unfold sigGateDeriv
    have hc_pos : 0 < Real.cosh ((V - beta) / gamma) := cosh_pos _
    positivity
  exact ⟨hs_pos, hs_lt1, hinv, hderiv, hprod, hd_pos⟩

private lemma sigGate_strictMono_V {beta gamma : ℝ} (hg : 0 < gamma) :
    StrictMono (fun V => sigGate V beta gamma) := by
  apply strictMono_of_deriv_pos
  intro V
  have hd := (sigGate_core V beta gamma hg).2.2.2.1
  rw [hd.deriv]
  exact (sigGate_core V beta gamma hg).2.2.2.2.2

private lemma sigGate_mono_V {beta gamma : ℝ} (hg : 0 < gamma) {V1 V2 : ℝ} (h : V1 ≤ V2) :
    sigGate V1 beta gamma ≤ sigGate V2 beta gamma :=
  (sigGate_strictMono_V hg).monotone h

private lemma cosh_strictAntiOn_Iic {x1 x2 : ℝ} (h12 : x1 ≤ x2) (hx2 : x2 ≤ 0) :
    Real.cosh x2 ≤ Real.cosh x1 := by
  have h1 : 0 ≤ -x2 := by linarith
  have h2 : -x2 ≤ -x1 := by linarith
  rw [← Real.cosh_neg x2, ← Real.cosh_neg x1]
  have hd : ∀ t ∈ Set.Icc (-x2) (-x1), 0 ≤ deriv Real.cosh t := by
    intro t ht
    rw [(Real.hasDerivAt_cosh t).deriv]
    have ht0 : 0 ≤ t := le_trans h1 ht.1
    rw [Real.sinh_eq]
    have hge : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcont : ContinuousOn Real.cosh (Set.Icc (-x2) (-x1)) := Real.continuous_cosh.continuousOn
  have hdiff : DifferentiableOn ℝ Real.cosh (interior (Set.Icc (-x2) (-x1))) :=
    Real.differentiable_cosh.differentiableOn
  exact monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont hdiff
    (fun t ht => hd t (interior_subset ht)) (Set.left_mem_Icc.mpr h2) (Set.right_mem_Icc.mpr h2) h2

private lemma sigGateDeriv_mono_le_beta {beta gamma V1 V2 : ℝ} (hg : 0 < gamma)
    (h12 : V1 ≤ V2) (hV2 : V2 ≤ beta) :
    sigGateDeriv V1 beta gamma ≤ sigGateDeriv V2 beta gamma := by
  unfold sigGateDeriv
  have hx12 : (V1 - beta) / gamma ≤ (V2 - beta) / gamma :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hg)
  have hx2 : (V2 - beta) / gamma ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hg)
  have hc : Real.cosh ((V2 - beta) / gamma) ≤ Real.cosh ((V1 - beta) / gamma) :=
    cosh_strictAntiOn_Iic hx12 hx2
  have hc_pos2 : 0 < Real.cosh ((V2 - beta) / gamma) := cosh_pos _
  have hsq : Real.cosh ((V2 - beta) / gamma) ^ 2 ≤ Real.cosh ((V1 - beta) / gamma) ^ 2 :=
    sq_le_sq' (by linarith) hc
  have hd_pos : 0 < 2 * gamma * Real.cosh ((V2 - beta) / gamma) ^ 2 := by positivity
  exact one_div_le_one_div_of_le hd_pos (mul_le_mul_of_nonneg_left hsq (by positivity))

private lemma inv_tauGate_eq_cosh (V beta gamma : ℝ) :
    (tauGate V beta gamma)⁻¹ = Real.cosh ((V - beta) / (2 * gamma)) := by
  unfold tauGate; rw [one_div, inv_inv]

private lemma div_tauGate_eq_mul_cosh (phi V beta gamma : ℝ) :
    phi / tauGate V beta gamma = phi * Real.cosh ((V - beta) / (2 * gamma)) := by
  rw [div_eq_mul_inv, inv_tauGate_eq_cosh]

private lemma inv_tauGate_anti_le_beta {beta gamma V1 V2 : ℝ} (hg : 0 < gamma)
    (h12 : V1 ≤ V2) (hV2 : V2 ≤ beta) :
    (tauGate V2 beta gamma)⁻¹ ≤ (tauGate V1 beta gamma)⁻¹ := by
  rw [inv_tauGate_eq_cosh, inv_tauGate_eq_cosh]
  have h2g : 0 < 2 * gamma := by linarith
  exact cosh_strictAntiOn_Iic
    (div_le_div_of_nonneg_right (by linarith) (le_of_lt h2g))
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt h2g))

private lemma tauGate_bounds {V beta gamma : ℝ} (hg : 0 < gamma) :
    0 < tauGate V beta gamma ∧ tauGate V beta gamma ≤ 1 ∧
    tauGate beta beta gamma = 1 ∧ (tauGate V beta gamma = 1 ↔ V = beta) := by
  unfold tauGate
  have hc_ge : 1 ≤ Real.cosh ((V - beta) / (2 * gamma)) := Real.one_le_cosh _
  have hc_pos : 0 < Real.cosh ((V - beta) / (2 * gamma)) := cosh_pos _
  refine ⟨div_pos one_pos hc_pos, (div_le_one hc_pos).mpr hc_ge, ?_, ?_⟩
  · simp
  · constructor
    · intro h
      have hcosh1 : Real.cosh ((V - beta) / (2 * gamma)) = 1 := by
        have h1 : 1 = 1 * Real.cosh ((V - beta) / (2 * gamma)) :=
          (div_eq_iff (ne_of_gt hc_pos)).mp h
        linarith
      have harg0 : (V - beta) / (2 * gamma) = 0 := by
        by_contra hne
        have hexp_sq : (Real.exp ((V - beta) / (2 * gamma)) - 1) ^ 2 > 0 := by
          apply sq_pos_of_ne_zero
          intro h0
          have he1 : Real.exp ((V - beta) / (2 * gamma)) = 1 := by linarith
          exact hne (Real.exp_injective (by simpa [Real.exp_zero] using he1))
        have hc_gt : 1 < Real.cosh ((V - beta) / (2 * gamma)) := by
          rw [Real.cosh_eq]
          have he_pos : 0 < Real.exp ((V - beta) / (2 * gamma)) := Real.exp_pos _
          have hprod : Real.exp ((V - beta) / (2 * gamma)) * Real.exp (-((V - beta) / (2 * gamma))) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith
        linarith
      have h2g : 2 * gamma ≠ 0 := ne_of_gt (by linarith)
      have hsub0 : V - beta = 0 := (div_eq_zero_iff.mp harg0).resolve_right h2g
      linarith
    · intro h; subst h; simp

private lemma continuous_sigGate (beta gamma : ℝ) : Continuous (fun V => sigGate V beta gamma) := by
  unfold sigGate
  have hlin : Continuous (fun V => (V - beta) / gamma) :=
    (continuous_id.sub continuous_const).div_const gamma
  have htanh : Continuous (fun V => Real.tanh ((V - beta) / gamma)) := by
    have hfun : (fun V => Real.tanh ((V - beta) / gamma)) =
        (fun V => Real.sinh ((V - beta) / gamma) / Real.cosh ((V - beta) / gamma)) := by
      funext V; exact Real.tanh_eq_sinh_div_cosh _
    rw [hfun]
    exact (Real.continuous_sinh.comp hlin).div (Real.continuous_cosh.comp hlin)
      (fun V => ne_of_gt (cosh_pos _))
  exact (continuous_const.add htanh).div_const 2

private lemma continuous_sigGateDeriv (beta gamma : ℝ) (hg : 0 < gamma) :
    Continuous (fun V => sigGateDeriv V beta gamma) := by
  unfold sigGateDeriv
  have hlin : Continuous (fun V => (V - beta) / gamma) :=
    (continuous_id.sub continuous_const).div_const gamma
  exact continuous_const.div
    (continuous_const.mul ((Real.continuous_cosh.comp hlin).pow 2))
    (fun V => ne_of_gt (by have := cosh_pos ((V - beta) / gamma); positivity))

private lemma continuous_tauGate (beta gamma : ℝ) :
    Continuous (fun V => tauGate V beta gamma) := by
  unfold tauGate
  have hlin : Continuous (fun V => (V - beta) / (2 * gamma)) :=
    (continuous_id.sub continuous_const).div_const (2 * gamma)
  exact continuous_const.div (Real.continuous_cosh.comp hlin)
    (fun V => ne_of_gt (cosh_pos _))

private lemma continuous_dI_inst (p : MorrisLecar2DParams) (hp : p.IsAdmissible) :
    Continuous (dI_inst p) := by
  unfold dI_inst mInfDeriv mInf
  exact continuous_const.add
    (continuous_const.mul
      (((continuous_sigGateDeriv p.beta_m p.gamma_m hp.2.2.2.2.2.1).mul
        (continuous_id.sub continuous_const)).add (continuous_sigGate p.beta_m p.gamma_m)))

private lemma continuous_dI_ss (p : MorrisLecar2DParams) (hp : p.IsAdmissible) :
    Continuous (dI_ss p) := by
  unfold dI_ss wInfDeriv wInf
  exact (continuous_dI_inst p hp).add
    (continuous_const.mul
      (((continuous_sigGateDeriv p.beta_w p.gamma_w hp.2.2.2.2.2.2.1).mul
        (continuous_id.sub continuous_const)).add (continuous_sigGate p.beta_w p.gamma_w)))

private lemma continuous_jacTrace (p : MorrisLecar2DParams) (hp : p.IsAdmissible) :
    Continuous (jacTrace p) := by
  unfold jacTrace jac11 jac22 wInf tauW
  have h1 : Continuous (fun V => -(dI_inst p V + p.g_slow * sigGate V p.beta_w p.gamma_w) / p.C) :=
    (((continuous_dI_inst p hp).add (continuous_const.mul (continuous_sigGate p.beta_w p.gamma_w))).neg).div_const p.C
  have h2 : Continuous (fun V => -(p.phi_w / tauGate V p.beta_w p.gamma_w)) :=
    (continuous_const.div (continuous_tauGate p.beta_w p.gamma_w)
      (fun V => ne_of_gt (tauGate_bounds hp.2.2.2.2.2.2.1).1)).neg
  exact h1.add h2

private lemma continuous_jacDet (p : MorrisLecar2DParams) (hp : p.IsAdmissible) :
    Continuous (jacDet p) := by
  unfold jacDet jac11 jac12 jac21 jac22 wInf wInfDeriv tauW
  have htau_ne : ∀ V, tauGate V p.beta_w p.gamma_w ≠ 0 :=
    fun V => ne_of_gt (tauGate_bounds hp.2.2.2.2.2.2.1).1
  have h11 : Continuous (fun V => -(dI_inst p V + p.g_slow * sigGate V p.beta_w p.gamma_w) / p.C) :=
    (((continuous_dI_inst p hp).add (continuous_const.mul (continuous_sigGate p.beta_w p.gamma_w))).neg).div_const p.C
  have h12 : Continuous (fun V => -p.g_slow * (V - p.E_K) / p.C) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).div_const p.C
  have h21 : Continuous (fun V => (p.phi_w / tauGate V p.beta_w p.gamma_w) * sigGateDeriv V p.beta_w p.gamma_w) :=
    (continuous_const.div (continuous_tauGate p.beta_w p.gamma_w) htau_ne).mul
      (continuous_sigGateDeriv p.beta_w p.gamma_w hp.2.2.2.2.2.2.1)
  have h22 : Continuous (fun V => -(p.phi_w / tauGate V p.beta_w p.gamma_w)) :=
    (continuous_const.div (continuous_tauGate p.beta_w p.gamma_w) htau_ne).neg
  exact (h11.mul h22).sub (h12.mul h21)

private lemma ivt_zero_of_lt_gt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨le_of_lt ha, le_of_lt hb⟩
  rcases intermediate_value_Icc (le_of_lt hab) hf h0 with ⟨x, hx, hfx⟩
  refine ⟨x, ⟨?_, ?_⟩, hfx⟩
  · exact lt_of_le_of_ne hx.1 (fun h => by subst h; linarith)
  · exact lt_of_le_of_ne hx.2 (fun h => by subst h; linarith)

private lemma ivt_zero_of_gt_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (ha : 0 < f a) (hb : f b < 0) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨le_of_lt hb, le_of_lt ha⟩
  rcases intermediate_value_Icc' (le_of_lt hab) hf h0 with ⟨x, hx, hfx⟩
  refine ⟨x, ⟨?_, ?_⟩, hfx⟩
  · exact lt_of_le_of_ne hx.1 (fun h => by subst h; linarith)
  · exact lt_of_le_of_ne hx.2 (fun h => by subst h; linarith)

/-! ### Reusable Verified Rational Taylor-Bracket Engine for `Real.exp` & Gates -/

private lemma exp_bounds_small {u : ℝ} (hlo : -1 ≤ u) (hhi : u ≤ 1) :
    (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) - u ^ 6 * (7 / 4320) ≤ Real.exp u ∧
    Real.exp u ≤ (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120) + u ^ 6 * (7 / 4320) := by
  have habs : |u| ≤ 1 := abs_le.mpr ⟨hlo, hhi⟩
  have hb := Real.exp_bound habs (n := 6) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 6, u ^ m / (m.factorial : ℝ)) =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have herr : |u| ^ 6 * (((Nat.succ 6 : ℕ) : ℝ) / (((Nat.factorial 6 : ℕ) : ℝ) * ((6 : ℕ) : ℝ))) =
      u ^ 6 * (7 / 4320) := by
    have h6 : |u| ^ 6 = u ^ 6 := by
      have : |u| ^ 2 = u ^ 2 := sq_abs u
      calc |u| ^ 6 = (|u| ^ 2) ^ 3 := by ring
        _ = (u ^ 2) ^ 3 := by rw [this]
        _ = u ^ 6 := by ring
    rw [h6]
    norm_num [Nat.factorial]
  rw [hsum, herr, abs_sub_le_iff] at hb
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

private lemma exp_bracket_k {x lo hi : ℝ} (k : ℕ) (hk : 0 < k)
    (hu_lo : -1 ≤ x / k) (hu_hi : x / k ≤ 1)
    (hlo_pos : 0 ≤ (1 + (x / k) + (x / k) ^ 2 / 2 + (x / k) ^ 3 / 6 + (x / k) ^ 4 / 24 + (x / k) ^ 5 / 120) - (x / k) ^ 6 * (7 / 4320))
    (ha : lo ≤ ((1 + (x / k) + (x / k) ^ 2 / 2 + (x / k) ^ 3 / 6 + (x / k) ^ 4 / 24 + (x / k) ^ 5 / 120) - (x / k) ^ 6 * (7 / 4320)) ^ k)
    (hb : ((1 + (x / k) + (x / k) ^ 2 / 2 + (x / k) ^ 3 / 6 + (x / k) ^ 4 / 24 + (x / k) ^ 5 / 120) + (x / k) ^ 6 * (7 / 4320)) ^ k ≤ hi) :
    lo ≤ Real.exp x ∧ Real.exp x ≤ hi := by
  have hbnd := exp_bounds_small hu_lo hu_hi
  have hexp_eq : Real.exp x = (Real.exp (x / k)) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    field_simp [hk_ne]
  rw [hexp_eq]
  constructor
  · exact le_trans ha (pow_le_pow_left₀ hlo_pos hbnd.1 k)
  · exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbnd.2 k) hb

private lemma gate_bounds_le1 {V beta gamma a b : ℝ} (hg : 0 < gamma)
    (ha : 0 < a) (hb1 : b ≤ 1)
    (hlo : a ≤ Real.exp ((V - beta) / (2 * gamma)))
    (hhi : Real.exp ((V - beta) / (2 * gamma)) ≤ b) :
    a ^ 4 / (1 + a ^ 4) ≤ sigGate V beta gamma ∧
    sigGate V beta gamma ≤ b ^ 4 / (1 + b ^ 4) ∧
    (2 * a ^ 4) / (gamma * (1 + a ^ 4) ^ 2) ≤ sigGateDeriv V beta gamma ∧
    sigGateDeriv V beta gamma ≤ (2 * b ^ 4) / (gamma * (1 + b ^ 4) ^ 2) ∧
    (b + b⁻¹) / 2 ≤ (tauGate V beta gamma)⁻¹ ∧
    (tauGate V beta gamma)⁻¹ ≤ (a + a⁻¹) / 2 := by
  set y := Real.exp ((V - beta) / (2 * gamma))
  have hy_pos : 0 < y := Real.exp_pos _
  have hy_le1 : y ≤ 1 := le_trans hhi hb1
  have hab : a ≤ b := le_trans hlo hhi
  have ha1 : a ≤ 1 := le_trans hab hb1
  have ha4_le : a ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (le_of_lt ha) hlo 4
  have hy4_le : y ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (le_of_lt hy_pos) hhi 4
  have hb4_le1 : b ^ 4 ≤ 1 := by
    have := pow_le_pow_left₀ (le_of_lt (lt_of_lt_of_le ha hab)) hb1 4; simpa using this
  have hy4_le1 : y ^ 4 ≤ 1 := le_trans hy4_le hb4_le1
  have ha4_le1 : a ^ 4 ≤ 1 := le_trans ha4_le hy4_le1
  have ha4_pos : 0 < a ^ 4 := pow_pos ha 4
  have hy4_pos : 0 < y ^ 4 := pow_pos hy_pos 4
  have hb4_pos : 0 < b ^ 4 := pow_pos (lt_of_lt_of_le ha hab) 4
  have hs_eq : sigGate V beta gamma = y ^ 4 / (1 + y ^ 4) := sigGate_eq_y4 V beta gamma
  have hd_eq : sigGateDeriv V beta gamma = (2 * y ^ 4) / (gamma * (1 + y ^ 4) ^ 2) := by
    rw [(sigGate_core V beta gamma hg).2.2.2.2.1, hs_eq]
    have hd_ne : 1 + y ^ 4 ≠ 0 := ne_of_gt (by linarith)
    have hg_ne : gamma ≠ 0 := ne_of_gt hg
    field_simp [hd_ne, hg_ne]; ring
  have hinv_eq : (tauGate V beta gamma)⁻¹ = (y + y⁻¹) / 2 := by
    rw [inv_tauGate_eq_cosh, Real.cosh_eq, Real.exp_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs_eq, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [hs_eq, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [hd_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : a ^ 4 * (1 + y ^ 4) ^ 2 ≤ y ^ 4 * (1 + a ^ 4) ^ 2 := by
      have : (y ^ 4 - a ^ 4) * (1 - a ^ 4 * y ^ 4) ≥ 0 :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    nlinarith
  · rw [hd_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : y ^ 4 * (1 + b ^ 4) ^ 2 ≤ b ^ 4 * (1 + y ^ 4) ^ 2 := by
      have : (b ^ 4 - y ^ 4) * (1 - y ^ 4 * b ^ 4) ≥ 0 :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    nlinarith
  · rw [hinv_eq]
    have hb_pos : 0 < b := lt_of_lt_of_le ha hab
    have h1 : b + b⁻¹ ≤ y + y⁻¹ := by
      have hdiff : (y + y⁻¹) - (b + b⁻¹) = (b - y) * (1 - y * b) / (y * b) := by
        field_simp [ne_of_gt hy_pos, ne_of_gt hb_pos]; ring
      have hnn : 0 ≤ (b - y) * (1 - y * b) / (y * b) :=
        div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos hy_pos hb_pos).le
      linarith
    linarith
  · rw [hinv_eq]
    have h1 : y + y⁻¹ ≤ a + a⁻¹ := by
      have hdiff : (a + a⁻¹) - (y + y⁻¹) = (y - a) * (1 - a * y) / (a * y) := by
        field_simp [ne_of_gt hy_pos, ne_of_gt ha]; ring
      have hnn : 0 ≤ (y - a) * (1 - a * y) / (a * y) :=
        div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (mul_pos ha hy_pos).le
      linarith
    linarith

private lemma gate_bounds_ge1 {V beta gamma a b : ℝ} (hg : 0 < gamma)
    (ha1 : 1 ≤ a)
    (hlo : a ≤ Real.exp ((V - beta) / (2 * gamma)))
    (hhi : Real.exp ((V - beta) / (2 * gamma)) ≤ b) :
    a ^ 4 / (1 + a ^ 4) ≤ sigGate V beta gamma ∧
    sigGate V beta gamma ≤ b ^ 4 / (1 + b ^ 4) ∧
    (2 * b ^ 4) / (gamma * (1 + b ^ 4) ^ 2) ≤ sigGateDeriv V beta gamma ∧
    sigGateDeriv V beta gamma ≤ (2 * a ^ 4) / (gamma * (1 + a ^ 4) ^ 2) := by
  set y := Real.exp ((V - beta) / (2 * gamma))
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hy_pos : 0 < y := Real.exp_pos _
  have hab : a ≤ b := le_trans hlo hhi
  have hy1 : 1 ≤ y := le_trans ha1 hlo
  have ha4_ge1 : 1 ≤ a ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) ha1 4; simpa using this
  have ha4_le : a ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (le_of_lt ha_pos) hlo 4
  have hy4_le : y ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (le_of_lt hy_pos) hhi 4
  have hy4_ge1 : 1 ≤ y ^ 4 := le_trans ha4_ge1 ha4_le
  have hs_eq : sigGate V beta gamma = y ^ 4 / (1 + y ^ 4) := sigGate_eq_y4 V beta gamma
  have hd_eq : sigGateDeriv V beta gamma = (2 * y ^ 4) / (gamma * (1 + y ^ 4) ^ 2) := by
    rw [(sigGate_core V beta gamma hg).2.2.2.2.1, hs_eq]
    have hd_ne : 1 + y ^ 4 ≠ 0 := ne_of_gt (by linarith)
    have hg_ne : gamma ≠ 0 := ne_of_gt hg
    field_simp [hd_ne, hg_ne]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hs_eq, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [hs_eq, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · rw [hd_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : b ^ 4 * (1 + y ^ 4) ^ 2 ≤ y ^ 4 * (1 + b ^ 4) ^ 2 := by
      have : (b ^ 4 - y ^ 4) * (y ^ 4 * b ^ 4 - 1) ≥ 0 :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    nlinarith
  · rw [hd_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : y ^ 4 * (1 + a ^ 4) ^ 2 ≤ a ^ 4 * (1 + y ^ 4) ^ 2 := by
      have : (y ^ 4 - a ^ 4) * (a ^ 4 * y ^ 4 - 1) ≥ 0 :=
        mul_nonneg (by linarith) (by nlinarith)
      nlinarith
    nlinarith

/-! ### Theorem 1: 2D Gating Bounds, Exact Derivatives, Equilibrium Reduction & `phi_w` Invariance -/

theorem solution_2d_gating_equilibrium_and_phi_invariance :
    Target2DGatingEquilibriumAndPhiInvariance := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V beta gamma hg
    exact sigGate_core V beta gamma hg
  · intro p hp V
    have hgw := hp.2.2.2.2.2.2.1
    have hphi := hp.2.1
    have ht := tauGate_bounds (V := V) (beta := p.beta_w) hgw
    refine ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2, ?_⟩
    unfold tauW
    rw [div_tauGate_eq_mul_cosh]
    exact le_mul_of_one_le_right (le_of_lt hphi) (Real.one_le_cosh _)
  · intro p hp I_stim V w
    have hC := hp.1
    have hphi := hp.2.1
    have htau := (tauGate_bounds (V := V) (beta := p.beta_w) hp.2.2.2.2.2.2.1).1
    unfold IsEquilibrium2D dVdt dwdt I_ss
    constructor
    · rintro ⟨hV, hw⟩
      have hw_eq : w = wInf p V := by
        have h1 : (wInf p V - w) / tauW p V = 0 :=
          (mul_eq_zero.mp hw).resolve_left (ne_of_gt hphi)
        have h2 : wInf p V - w = 0 := (div_eq_zero_iff.mp h1).resolve_right (ne_of_gt htau)
        linarith
      subst hw_eq
      have h3 : I_stim - I_ion p V (wInf p V) = 0 :=
        (div_eq_zero_iff.mp hV).resolve_right (ne_of_gt hC)
      exact ⟨rfl, by linarith⟩
    · rintro ⟨rfl, hI⟩
      exact ⟨by rw [hI, sub_self, zero_div], by simp⟩
  · intro p phi1 phi2 hp hphi1 hlt p1 p2 V
    have hC := hp.1
    have htau := (tauGate_bounds (V := V) (beta := p.beta_w) hp.2.2.2.2.2.2.1).1
    have hIss : I_ss p1 V = I_ss p2 V := rfl
    have hdIss : dI_ss p1 V = dI_ss p2 V := rfl
    have hdet1 : jacDet p1 V = (phi1 / (p.C * tauW p V)) * dI_ss p V := by
      unfold jacDet jac11 jac12 jac21 jac22 dI_ss
      change (-(dI_inst p V + p.g_slow * wInf p V) / p.C) * (-(phi1 / tauW p V)) -
        (-p.g_slow * (V - p.E_K) / p.C) * ((phi1 / tauW p V) * wInfDeriv p V) = _
      have hC_ne : p.C ≠ 0 := ne_of_gt hC
      have ht_ne : tauW p V ≠ 0 := ne_of_gt htau
      field_simp [hC_ne, ht_ne]; ring
    have hdet2 : jacDet p2 V = (phi2 / (p.C * tauW p V)) * dI_ss p V := by
      unfold jacDet jac11 jac12 jac21 jac22 dI_ss
      change (-(dI_inst p V + p.g_slow * wInf p V) / p.C) * (-(phi2 / tauW p V)) -
        (-p.g_slow * (V - p.E_K) / p.C) * ((phi2 / tauW p V) * wInfDeriv p V) = _
      have hC_ne : p.C ≠ 0 := ne_of_gt hC
      have ht_ne : tauW p V ≠ 0 := ne_of_gt htau
      field_simp [hC_ne, ht_ne]; ring
    have hphi2 : 0 < phi2 := lt_trans hphi1 hlt
    have hdet_iff : jacDet p1 V = 0 ↔ jacDet p2 V = 0 := by
      rw [hdet1, hdet2]
      have hc1 : phi1 / (p.C * tauW p V) ≠ 0 := ne_of_gt (div_pos hphi1 (mul_pos hC htau))
      have hc2 : phi2 / (p.C * tauW p V) ≠ 0 := ne_of_gt (div_pos hphi2 (mul_pos hC htau))
      simp [mul_eq_zero, hc1, hc2]
    have htr : jacTrace p2 V < jacTrace p1 V := by
      unfold jacTrace jac11 jac22
      change -(dI_inst p V + p.g_slow * wInf p V) / p.C + -(phi2 / tauW p V) <
        -(dI_inst p V + p.g_slow * wInf p V) / p.C + -(phi1 / tauW p V)
      have hdiv : phi1 / tauW p V < phi2 / tauW p V := div_lt_div_of_pos_right hlt htau
      linarith
    exact ⟨hIss, hdIss, hdet_iff, htr⟩

/-! ### Theorem 2: Exact 2x2 Jacobian, Nullcline Geometry & Tangency Impossibility (Erratum 2) -/

theorem solution_2d_jacobian_nullcline_geometry_and_tangency_impossibility :
    Target2DJacobianNullclineGeometryAndTangencyImpossibility := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp I_stim V
    have hC := hp.1
    have hgm := hp.2.2.2.2.2.1
    have hgw := hp.2.2.2.2.2.2.1
    have hm_d : HasDerivAt (mInf p) (mInfDeriv p V) V :=
      (sigGate_core V p.beta_m p.gamma_m hgm).2.2.2.1
    have hw_d : HasDerivAt (wInf p) (wInfDeriv p V) V :=
      (sigGate_core V p.beta_w p.gamma_w hgw).2.2.2.1
    have hI_leak_d : HasDerivAt (I_leak p) p.g_leak V := by
      unfold I_leak
      simpa using ((hasDerivAt_id V).sub_const p.E_leak).const_mul p.g_leak
    have hI_fast_d : HasDerivAt (I_fast p) (p.g_fast * (mInfDeriv p V * (V - p.E_Na) + mInf p V)) V := by
      unfold I_fast
      have h1 : HasDerivAt (fun v => mInf p v * (v - p.E_Na))
          (mInfDeriv p V * (V - p.E_Na) + mInf p V * 1) V :=
        hm_d.mul ((hasDerivAt_id V).sub_const p.E_Na)
      have h2 := h1.const_mul p.g_fast
      have hfun : (fun v => p.g_fast * (mInf p v * (v - p.E_Na))) =
          (fun v => p.g_fast * mInf p v * (v - p.E_Na)) := by funext v; ring
      rw [hfun, mul_one] at h2
      exact h2
    have hI_inst_d : HasDerivAt (I_inst p) (dI_inst p V) V := by
      unfold I_inst dI_inst
      exact hI_leak_d.add hI_fast_d
    have hI_slow_ss_d : HasDerivAt (fun v => I_slow p v (wInf p v))
        (p.g_slow * (wInfDeriv p V * (V - p.E_K) + wInf p V)) V := by
      unfold I_slow
      have h1 : HasDerivAt (fun v => wInf p v * (v - p.E_K))
          (wInfDeriv p V * (V - p.E_K) + wInf p V * 1) V :=
        hw_d.mul ((hasDerivAt_id V).sub_const p.E_K)
      have h2 := h1.const_mul p.g_slow
      have hfun : (fun v => p.g_slow * (wInf p v * (v - p.E_K))) =
          (fun v => p.g_slow * wInf p v * (v - p.E_K)) := by funext v; ring
      rw [hfun, mul_one] at h2
      exact h2
    have hI_ss_d : HasDerivAt (I_ss p) (dI_ss p V) V := by
      unfold I_ss I_ion dI_ss
      exact hI_inst_d.add hI_slow_ss_d
    have hJ11 : HasDerivAt (fun v => dVdt p I_stim v (wInf p V)) (jac11 p V) V := by
      unfold dVdt I_ion I_slow jac11
      have hsw : HasDerivAt (fun v => p.g_slow * wInf p V * (v - p.E_K)) (p.g_slow * wInf p V) V := by
        simpa using ((hasDerivAt_id V).sub_const p.E_K).const_mul (p.g_slow * wInf p V)
      have hnum : HasDerivAt (fun v => I_stim - (I_inst p v + p.g_slow * wInf p V * (v - p.E_K)))
          (-(dI_inst p V + p.g_slow * wInf p V)) V := by
        simpa using (hI_inst_d.add hsw).const_sub I_stim
      exact hnum.div_const p.C
    have hJ12 : HasDerivAt (fun w => dVdt p I_stim V w) (jac12 p V) (wInf p V) := by
      unfold dVdt I_ion I_slow jac12
      have hsw : HasDerivAt (fun w => p.g_slow * w * (V - p.E_K)) (p.g_slow * (V - p.E_K)) (wInf p V) := by
        have h1 : HasDerivAt (fun w => w * (p.g_slow * (V - p.E_K))) (1 * (p.g_slow * (V - p.E_K))) (wInf p V) :=
          (hasDerivAt_id (wInf p V)).mul_const (p.g_slow * (V - p.E_K))
        have hfun : (fun w => w * (p.g_slow * (V - p.E_K))) = (fun w => p.g_slow * w * (V - p.E_K)) := by
          funext w; ring
        rw [hfun, one_mul] at h1
        exact h1
      have hnum : HasDerivAt (fun w => I_stim - (I_inst p V + p.g_slow * w * (V - p.E_K)))
          (-p.g_slow * (V - p.E_K)) (wInf p V) := by
        have h := (hsw.const_add (I_inst p V)).const_sub I_stim
        have heq : -(p.g_slow * (V - p.E_K)) = -p.g_slow * (V - p.E_K) := by ring
        rw [heq] at h
        exact h
      exact hnum.div_const p.C
    have hJ21 : HasDerivAt (fun v => dwdt p v (wInf p V)) (jac21 p V) V := by
      unfold dwdt jac21
      have hlin : HasDerivAt (fun v => (v - p.beta_w) / (2 * p.gamma_w)) (1 / (2 * p.gamma_w)) V := by
        simpa using ((hasDerivAt_id V).sub_const p.beta_w).div_const (2 * p.gamma_w)
      have hcosh : HasDerivAt (fun v => Real.cosh ((v - p.beta_w) / (2 * p.gamma_w)))
          (Real.sinh ((V - p.beta_w) / (2 * p.gamma_w)) * (1 / (2 * p.gamma_w))) V := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cosh _).comp V hlin
      have hsub : HasDerivAt (fun v => wInf p v - wInf p V) (wInfDeriv p V) V :=
        hw_d.sub_const (wInf p V)
      have hprod : HasDerivAt (fun v => (wInf p v - wInf p V) * Real.cosh ((v - p.beta_w) / (2 * p.gamma_w)))
          (wInfDeriv p V * Real.cosh ((V - p.beta_w) / (2 * p.gamma_w)) +
            (wInf p V - wInf p V) * (Real.sinh ((V - p.beta_w) / (2 * p.gamma_w)) * (1 / (2 * p.gamma_w)))) V :=
        hsub.mul hcosh
      have hfun : (fun v => (wInf p v - wInf p V) * Real.cosh ((v - p.beta_w) / (2 * p.gamma_w))) =
          (fun v => (wInf p v - wInf p V) / tauW p v) := by
        funext v
        unfold tauW
        rw [div_tauGate_eq_mul_cosh]
      rw [hfun] at hprod
      have h2 := hprod.const_mul p.phi_w
      have hderiv_eq : p.phi_w * (wInfDeriv p V * Real.cosh ((V - p.beta_w) / (2 * p.gamma_w)) +
          (wInf p V - wInf p V) * (Real.sinh ((V - p.beta_w) / (2 * p.gamma_w)) * (1 / (2 * p.gamma_w)))) =
          (p.phi_w / tauW p V) * wInfDeriv p V := by
        rw [sub_self, zero_mul, add_zero]
        unfold tauW
        rw [div_tauGate_eq_mul_cosh]; ring
      rw [hderiv_eq] at h2
      exact h2
    have hJ22 : HasDerivAt (fun w => dwdt p V w) (jac22 p V) (wInf p V) := by
      unfold dwdt jac22
      have h1 : HasDerivAt (fun w => (wInf p V - w) / tauW p V) (-1 / tauW p V) (wInf p V) :=
        ((hasDerivAt_id (wInf p V)).const_sub (wInf p V)).div_const (tauW p V)
      have h2 := h1.const_mul p.phi_w
      have heq : p.phi_w * (-1 / tauW p V) = -(p.phi_w / tauW p V) := by ring
      rw [heq] at h2
      exact h2
    exact ⟨hI_inst_d, hI_ss_d, hJ11, hJ12, hJ21, hJ22⟩
  · intro p hp V
    have hC := hp.1
    have hphi := hp.2.1
    have hgs := hp.2.2.2.1
    have hgw := hp.2.2.2.2.2.2.1
    have htau := (tauGate_bounds (V := V) (beta := p.beta_w) hgw).1
    have hw_pos := (sigGate_core V p.beta_w p.gamma_w hgw).1
    have hdet : jacDet p V = (p.phi_w / (p.C * tauW p V)) * dI_ss p V := by
      unfold jacDet jac11 jac12 jac21 jac22 dI_ss
      have hC_ne : p.C ≠ 0 := ne_of_gt hC
      have ht_ne : tauW p V ≠ 0 := ne_of_gt htau
      field_simp [hC_ne, ht_ne]; ring
    have hc_pos : 0 < p.phi_w / (p.C * tauW p V) := div_pos hphi (mul_pos hC htau)
    have htr : jacTrace p V = paperTraceProxy p V - p.g_slow * wInf p V / p.C := by
      unfold jacTrace jac11 jac22 paperTraceProxy
      have hC_ne : p.C ≠ 0 := ne_of_gt hC
      field_simp [hC_ne]; ring
    refine ⟨hdet, ?_, ?_, htr, div_pos (mul_pos hgs hw_pos) hC⟩
    · rw [hdet]; simp [mul_eq_zero, ne_of_gt hc_pos]
    · rw [hdet]; exact mul_pos_iff_of_pos_left hc_pos
  · intro p hp V hVK I0
    have hC := hp.1
    have hphi := hp.2.1
    have hgs := hp.2.2.2.1
    have hgm := hp.2.2.2.2.2.1
    have hgw := hp.2.2.2.2.2.2.1
    have htau : 0 < tauW p V := (tauGate_bounds (V := V) (beta := p.beta_w) hgw).1
    have hVK_pos : 0 < V - p.E_K := by linarith
    have hden_pos : 0 < p.g_slow * (V - p.E_K) := mul_pos hgs hVK_pos
    have hI_inst_d : HasDerivAt (I_inst p) (dI_inst p V) V := by
      have hm_d := (sigGate_core V p.beta_m p.gamma_m hgm).2.2.2.1
      unfold I_inst I_leak I_fast dI_inst
      have hL : HasDerivAt (fun v => p.g_leak * (v - p.E_leak)) p.g_leak V := by
        simpa using ((hasDerivAt_id V).sub_const p.E_leak).const_mul p.g_leak
      have hF : HasDerivAt (fun v => p.g_fast * mInf p v * (v - p.E_Na))
          (p.g_fast * (mInfDeriv p V * (V - p.E_Na) + mInf p V)) V := by
        have h1 : HasDerivAt (fun v => mInf p v * (v - p.E_Na))
            (mInfDeriv p V * (V - p.E_Na) + mInf p V * 1) V :=
          hm_d.mul ((hasDerivAt_id V).sub_const p.E_Na)
        have h2 := h1.const_mul p.g_fast
        have hfun : (fun v => p.g_fast * (mInf p v * (v - p.E_Na))) =
            (fun v => p.g_fast * mInf p v * (v - p.E_Na)) := by funext v; ring
        rw [hfun, mul_one] at h2; exact h2
      exact hL.add hF
    have hwV_d : HasDerivAt (wVNull p I0) (dwVNull p I0 V) V := by
      unfold wVNull dwVNull
      have hnum : HasDerivAt (fun v => I0 - I_inst p v) (-dI_inst p V) V := hI_inst_d.const_sub I0
      have hden : HasDerivAt (fun v => p.g_slow * (v - p.E_K)) p.g_slow V := by
        simpa using ((hasDerivAt_id V).sub_const p.E_K).const_mul p.g_slow
      have hq := hnum.div hden (ne_of_gt hden_pos)
      have hderiv_eq : (-dI_inst p V * (p.g_slow * (V - p.E_K)) - (I0 - I_inst p V) * p.g_slow) /
          (p.g_slow * (V - p.E_K)) ^ 2 =
          (-dI_inst p V * (V - p.E_K) - (I0 - I_inst p V)) / (p.g_slow * (V - p.E_K) ^ 2) := by
        have hgs_ne : p.g_slow ≠ 0 := ne_of_gt hgs
        have hVK_ne : V - p.E_K ≠ 0 := ne_of_gt hVK_pos
        field_simp [hgs_ne, hVK_ne]
      rw [hderiv_eq] at hq
      exact hq
    have hwV_eq : wVNull p I0 V = wInf p V := by
      unfold wVNull
      change (I_ss p V - I_inst p V) / (p.g_slow * (V - p.E_K)) = wInf p V
      unfold I_ss I_ion I_slow
      field_simp [ne_of_gt hgs, ne_of_gt hVK_pos]; ring
    have hdwV_J11 : dwVNull p I0 V = (p.C / (p.g_slow * (V - p.E_K))) * jac11 p V := by
      unfold dwVNull jac11
      change (-dI_inst p V * (V - p.E_K) - (I_ss p V - I_inst p V)) / (p.g_slow * (V - p.E_K) ^ 2) = _
      unfold I_ss I_ion I_slow
      field_simp [ne_of_gt hC, ne_of_gt hgs, ne_of_gt hVK_pos]; ring
    have hdiff_slope : wInfDeriv p V - dwVNull p I0 V = dI_ss p V / (p.g_slow * (V - p.E_K)) := by
      rw [hdwV_J11]
      unfold jac11 dI_ss
      field_simp [ne_of_gt hC, ne_of_gt hgs, ne_of_gt hVK_pos]; ring
    have hw'_pos : 0 < wInfDeriv p V := (sigGate_core V p.beta_w p.gamma_w hgw).2.2.2.2.2
    have hdet_eq : jacDet p V = (p.phi_w / (p.C * tauW p V)) * dI_ss p V := by
      unfold jacDet jac11 jac12 jac21 jac22 dI_ss
      field_simp [ne_of_gt hC, ne_of_gt htau]; ring
    have hdet_pos_iff : 0 < jacDet p V ↔ 0 < dI_ss p V := by
      rw [hdet_eq]; exact mul_pos_iff_of_pos_left (div_pos hphi (mul_pos hC htau))
    have hdet_zero_iff : jacDet p V = 0 ↔ dI_ss p V = 0 := by
      rw [hdet_eq]
      exact mul_eq_zero_iff_left (ne_of_gt (div_pos hphi (mul_pos hC htau)))
    have hJ22_neg : jac22 p V < 0 := by
      unfold jac22; linarith [div_pos hphi htau]
    refine ⟨hwV_d, hwV_eq, hdwV_J11, hdiff_slope, ?_, ?_, ?_, ?_⟩
    · intro hle
      have hJ11_le : jac11 p V ≤ 0 := by
        have hpos_coeff : 0 < p.C / (p.g_slow * (V - p.E_K)) := div_pos hC hden_pos
        rw [hdwV_J11] at hle
        exact nonpos_of_mul_nonpos_right hle hpos_coeff
      have htr_neg : jacTrace p V < 0 := by unfold jacTrace; linarith
      have hdIss_pos : 0 < dI_ss p V := by
        have h1 : 0 < wInfDeriv p V - dwVNull p I0 V := by linarith
        rw [hdiff_slope] at h1
        exact (div_pos_iff_of_pos_right hden_pos).mp h1
      exact ⟨htr_neg, hdet_pos_iff.mpr hdIss_pos⟩
    · rintro ⟨htr0, hdet_pos⟩
      have hJ11_eq : jac11 p V = p.phi_w / tauW p V := by
        unfold jacTrace jac22 at htr0; linarith
      have hdwV_val : dwVNull p I0 V = (p.C * p.phi_w) / (p.g_slow * (V - p.E_K) * tauW p V) := by
        rw [hdwV_J11, hJ11_eq]
        field_simp [ne_of_gt hgs, ne_of_gt hVK_pos, ne_of_gt htau]
      have hdwV_pos : 0 < dwVNull p I0 V := by
        rw [hdwV_val]; positivity
      have hdIss_pos : 0 < dI_ss p V := hdet_pos_iff.mp hdet_pos
      have hlt : dwVNull p I0 V < wInfDeriv p V := by
        have : 0 < wInfDeriv p V - dwVNull p I0 V := by
          rw [hdiff_slope]; exact div_pos hdIss_pos hden_pos
        linarith
      exact ⟨hdwV_pos, hlt, hdwV_val⟩
    · intro h0
      have hJ11_zero : jac11 p V = 0 := by
        rw [hdwV_J11] at h0
        exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt (div_pos hC hden_pos))
      have htr_eq : jacTrace p V = -(p.phi_w / tauW p V) := by
        unfold jacTrace jac22; rw [hJ11_zero, zero_add]
      have hdIss_pos : 0 < dI_ss p V := by
        have h1 : 0 < wInfDeriv p V - dwVNull p I0 V := by linarith
        rw [hdiff_slope] at h1
        exact (div_pos_iff_of_pos_right hden_pos).mp h1
      exact ⟨by linarith, htr_eq, by rw [htr_eq]; linarith [div_pos hphi htau], hdet_pos_iff.mpr hdIss_pos⟩
    · rintro ⟨hdet0, htr0⟩
      have hJ11_eq : jac11 p V = p.phi_w / tauW p V := by
        unfold jacTrace jac22 at htr0; linarith
      have hdwV_val : dwVNull p I0 V = (p.C * p.phi_w) / (p.g_slow * (V - p.E_K) * tauW p V) := by
        rw [hdwV_J11, hJ11_eq]
        field_simp [ne_of_gt hgs, ne_of_gt hVK_pos, ne_of_gt htau]
      have hdIss0 : dI_ss p V = 0 := hdet_zero_iff.mp hdet0
      have heq_slope : dwVNull p I0 V = wInfDeriv p V := by
        have h1 : wInfDeriv p V - dwVNull p I0 V = 0 := by rw [hdiff_slope, hdIss0, zero_div]
        linarith
      exact ⟨by rw [hdwV_val]; positivity, heq_slope, hdwV_val⟩

/-! ### Verified Rational Gate Brackets for Published Witnesses -/

private lemma exp_m_neg60 :
    (122 : ℝ) / 625 ≤ Real.exp (((-60 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-60 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 1953 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg50 :
    (2577 : ℝ) / 10000 ≤ Real.exp (((-50 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-50 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 2579 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg49 :
    (53 : ℝ) / 200 ≤ Real.exp (((-49 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-49 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 2651 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg46 :
    (36 : ℝ) / 125 ≤ Real.exp (((-46 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-46 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 1441 / 5000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg45 :
    (1481 : ℝ) / 5000 ≤ Real.exp (((-45 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-45 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 2963 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg40 :
    (3403 : ℝ) / 10000 ≤ Real.exp (((-40 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-40 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 851 / 2500 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg3925 :
    (139 : ℝ) / 400 ≤ Real.exp (((-157 / 4 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-157 / 4 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 869 / 2500 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg39 :
    (3499 : ℝ) / 10000 ≤ Real.exp (((-39 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-39 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 7 / 20 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg3875 :
    (3523 : ℝ) / 10000 ≤ Real.exp (((-155 / 4 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-155 / 4 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 881 / 2500 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg385 :
    (887 : ℝ) / 2500 ≤ Real.exp (((-77 / 2 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-77 / 2 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 3549 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg38 :
    (3597 : ℝ) / 10000 ≤ Real.exp (((-38 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-38 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 1799 / 5000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg37 :
    (3699 : ℝ) / 10000 ≤ Real.exp (((-37 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-37 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 37 / 100 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg36 :
    (3803 : ℝ) / 10000 ≤ Real.exp (((-36 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-36 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 951 / 2500 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg35 :
    (391 : ℝ) / 1000 ≤ Real.exp (((-35 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-35 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 3911 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg30 :
    (4493 : ℝ) / 10000 ≤ Real.exp (((-30 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-30 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 2247 / 5000 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_m_neg10 :
    (7831 : ℝ) / 10000 ≤ Real.exp (((-10 : ℝ) - (-6 / 5)) / (2 * 18)) ∧
    Real.exp (((-10 : ℝ) - (-6 / 5)) / (2 * 18)) ≤ 979 / 1250 :=
  exp_bracket_k 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w0_neg45 :
    (1053 : ℝ) / 10000 ≤ Real.exp (((-45 : ℝ) - 0) / (2 * 10)) ∧
    Real.exp (((-45 : ℝ) - 0) / (2 * 10)) ≤ 211 / 2000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w0_neg40 :
    (169 : ℝ) / 1250 ≤ Real.exp (((-40 : ℝ) - 0) / (2 * 10)) ∧
    Real.exp (((-40 : ℝ) - 0) / (2 * 10)) ≤ 677 / 5000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w0_neg38 :
    (299 : ℝ) / 2000 ≤ Real.exp (((-38 : ℝ) - 0) / (2 * 10)) ∧
    Real.exp (((-38 : ℝ) - 0) / (2 * 10)) ≤ 187 / 1250 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w0_neg37 :
    (393 : ℝ) / 2500 ≤ Real.exp (((-37 : ℝ) - 0) / (2 * 10)) ∧
    Real.exp (((-37 : ℝ) - 0) / (2 * 10)) ≤ 1573 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w0_neg30 :
    (2231 : ℝ) / 10000 ≤ Real.exp (((-30 : ℝ) - 0) / (2 * 10)) ∧
    Real.exp (((-30 : ℝ) - 0) / (2 * 10)) ≤ 279 / 1250 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w0_neg10 :
    (379 : ℝ) / 625 ≤ Real.exp (((-10 : ℝ) - 0) / (2 * 10)) ∧
    Real.exp (((-10 : ℝ) - 0) / (2 * 10)) ≤ 3033 / 5000 :=
  exp_bracket_k 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w13_neg40 :
    (162 : ℝ) / 625 ≤ Real.exp (((-40 : ℝ) - (-13)) / (2 * 10)) ∧
    Real.exp (((-40 : ℝ) - (-13)) / (2 * 10)) ≤ 2593 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w13_neg38 :
    (573 : ℝ) / 2000 ≤ Real.exp (((-38 : ℝ) - (-13)) / (2 * 10)) ∧
    Real.exp (((-38 : ℝ) - (-13)) / (2 * 10)) ≤ 1433 / 5000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w21_neg38 :
    (4273 : ℝ) / 10000 ≤ Real.exp (((-38 : ℝ) - (-21)) / (2 * 10)) ∧
    Real.exp (((-38 : ℝ) - (-21)) / (2 * 10)) ≤ 171 / 400 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w21_neg37 :
    (4493 : ℝ) / 10000 ≤ Real.exp (((-37 : ℝ) - (-21)) / (2 * 10)) ∧
    Real.exp (((-37 : ℝ) - (-21)) / (2 * 10)) ≤ 2247 / 5000 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w21_neg35 :
    (993 : ℝ) / 2000 ≤ Real.exp (((-35 : ℝ) - (-21)) / (2 * 10)) ∧
    Real.exp (((-35 : ℝ) - (-21)) / (2 * 10)) ≤ 2483 / 5000 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w10_neg60 :
    (819 : ℝ) / 10000 ≤ Real.exp (((-60 : ℝ) - (-10)) / (2 * 10)) ∧
    Real.exp (((-60 : ℝ) - (-10)) / (2 * 10)) ≤ 821 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w10_neg50 :
    (169 : ℝ) / 1250 ≤ Real.exp (((-50 : ℝ) - (-10)) / (2 * 10)) ∧
    Real.exp (((-50 : ℝ) - (-10)) / (2 * 10)) ≤ 677 / 5000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w10_neg49 :
    (711 : ℝ) / 5000 ≤ Real.exp (((-49 : ℝ) - (-10)) / (2 * 10)) ∧
    Real.exp (((-49 : ℝ) - (-10)) / (2 * 10)) ≤ 1423 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w10_neg46 :
    (413 : ℝ) / 2500 ≤ Real.exp (((-46 : ℝ) - (-10)) / (2 * 10)) ∧
    Real.exp (((-46 : ℝ) - (-10)) / (2 * 10)) ≤ 827 / 5000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w10_neg39 :
    (469 : ℝ) / 2000 ≤ Real.exp (((-39 : ℝ) - (-10)) / (2 * 10)) ∧
    Real.exp (((-39 : ℝ) - (-10)) / (2 * 10)) ≤ 1173 / 5000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w10_neg385 :
    (481 : ℝ) / 2000 ≤ Real.exp (((-77 / 2 : ℝ) - (-10)) / (2 * 10)) ∧
    Real.exp (((-77 / 2 : ℝ) - (-10)) / (2 * 10)) ≤ 1203 / 5000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w10_neg38 :
    (493 : ℝ) / 2000 ≤ Real.exp (((-38 : ℝ) - (-10)) / (2 * 10)) ∧
    Real.exp (((-38 : ℝ) - (-10)) / (2 * 10)) ≤ 1233 / 5000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w10_neg37 :
    (162 : ℝ) / 625 ≤ Real.exp (((-37 : ℝ) - (-10)) / (2 * 10)) ∧
    Real.exp (((-37 : ℝ) - (-10)) / (2 * 10)) ≤ 2593 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w10_neg36 :
    (109 : ℝ) / 400 ≤ Real.exp (((-36 : ℝ) - (-10)) / (2 * 10)) ∧
    Real.exp (((-36 : ℝ) - (-10)) / (2 * 10)) ≤ 1363 / 5000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w10_neg30 :
    (1839 : ℝ) / 5000 ≤ Real.exp (((-30 : ℝ) - (-10)) / (2 * 10)) ∧
    Real.exp (((-30 : ℝ) - (-10)) / (2 * 10)) ≤ 3679 / 10000 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w8d_neg3925 :
    (1623 : ℝ) / 5000 ≤ Real.exp (((-157 / 4 : ℝ) - (-10)) / (2 * 13)) ∧
    Real.exp (((-157 / 4 : ℝ) - (-10)) / (2 * 13)) ≤ 3247 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w8d_neg3875 :
    (3309 : ℝ) / 10000 ≤ Real.exp (((-155 / 4 : ℝ) - (-10)) / (2 * 13)) ∧
    Real.exp (((-155 / 4 : ℝ) - (-10)) / (2 * 13)) ≤ 331 / 1000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w8d_neg38 :
    (1703 : ℝ) / 5000 ≤ Real.exp (((-38 : ℝ) - (-10)) / (2 * 13)) ∧
    Real.exp (((-38 : ℝ) - (-10)) / (2 * 13)) ≤ 3407 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_w8d_neg36 :
    (1839 : ℝ) / 5000 ≤ Real.exp (((-36 : ℝ) - (-10)) / (2 * 13)) ∧
    Real.exp (((-36 : ℝ) - (-10)) / (2 * 13)) ≤ 3679 / 10000 :=
  exp_bracket_k 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_z_neg49 :
    (983 : ℝ) / 2500 ≤ Real.exp (((-49 : ℝ) - (-21)) / (2 * 15)) ∧
    Real.exp (((-49 : ℝ) - (-21)) / (2 * 15)) ≤ 3933 / 10000 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_z_neg46 :
    (869 : ℝ) / 2000 ≤ Real.exp (((-46 : ℝ) - (-21)) / (2 * 15)) ∧
    Real.exp (((-46 : ℝ) - (-21)) / (2 * 15)) ≤ 4347 / 10000 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_z_neg39 :
    (343 : ℝ) / 625 ≤ Real.exp (((-39 : ℝ) - (-21)) / (2 * 15)) ∧
    Real.exp (((-39 : ℝ) - (-21)) / (2 * 15)) ≤ 5489 / 10000 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_z_neg38 :
    (2837 : ℝ) / 5000 ≤ Real.exp (((-38 : ℝ) - (-21)) / (2 * 15)) ∧
    Real.exp (((-38 : ℝ) - (-21)) / (2 * 15)) ≤ 227 / 400 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_z_neg37 :
    (2933 : ℝ) / 5000 ≤ Real.exp (((-37 : ℝ) - (-21)) / (2 * 15)) ∧
    Real.exp (((-37 : ℝ) - (-21)) / (2 * 15)) ≤ 5867 / 10000 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_z_neg36 :
    (1213 : ℝ) / 2000 ≤ Real.exp (((-36 : ℝ) - (-21)) / (2 * 15)) ∧
    Real.exp (((-36 : ℝ) - (-21)) / (2 * 15)) ≤ 3033 / 5000 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_ws_neg50 :
    (321 : ℝ) / 250 ≤ Real.exp (((-50 : ℝ) - (-60)) / (2 * 20)) ∧
    Real.exp (((-50 : ℝ) - (-60)) / (2 * 20)) ≤ 12841 / 10000 :=
  exp_bracket_k 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma exp_ws_neg30 :
    (21169 : ℝ) / 10000 ≤ Real.exp (((-30 : ℝ) - (-60)) / (2 * 20)) ∧
    Real.exp (((-30 : ℝ) - (-60)) / (2 * 20)) ≤ 21171 / 10000 :=
  exp_bracket_k 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Reusable Monotonic Interval Helpers for `dI_ss` and `jacTrace` -/

private lemma dI_ss_interval_lb {p : MorrisLecar2DParams} (hp : p.IsAdmissible)
    {a b : ℝ} (hEK : p.E_K < a) (hbm : b ≤ p.beta_m) (hbw : b ≤ p.beta_w)
    (hNa : b ≤ p.E_Na) {V : ℝ} (hV : V ∈ Set.Icc a b) :
    p.g_leak + p.g_fast * mInf p a + p.g_fast * mInfDeriv p b * (a - p.E_Na) +
      p.g_slow * wInf p a + p.g_slow * wInfDeriv p a * (a - p.E_K) ≤ dI_ss p V := by
  have hgf := hp.2.2.1
  have hgs := hp.2.2.2.1
  have hgm := hp.2.2.2.2.2.1
  have hgw := hp.2.2.2.2.2.2.1
  have hm_ge : mInf p a ≤ mInf p V := sigGate_mono_V hgm hV.1
  have hw_ge : wInf p a ≤ wInf p V := sigGate_mono_V hgw hV.1
  have hdm_le : mInfDeriv p V ≤ mInfDeriv p b := sigGateDeriv_mono_le_beta hgm hV.2 hbm
  have hdm_pos : 0 < mInfDeriv p V := (sigGate_core V p.beta_m p.gamma_m hgm).2.2.2.2.2
  have hdw_ge : wInfDeriv p a ≤ wInfDeriv p V := sigGateDeriv_mono_le_beta hgw hV.1 (le_trans hV.2 hbw)
  have hdw_pos : 0 < wInfDeriv p a := (sigGate_core a p.beta_w p.gamma_w hgw).2.2.2.2.2
  have hVNa_le : V - p.E_Na ≤ 0 := by linarith [hV.2]
  have hfast_term : mInfDeriv p b * (a - p.E_Na) ≤ mInfDeriv p V * (V - p.E_Na) := by
    calc mInfDeriv p b * (a - p.E_Na)
        ≤ mInfDeriv p b * (V - p.E_Na) := by nlinarith [hV.1, hdm_le, hdm_pos]
      _ ≤ mInfDeriv p V * (V - p.E_Na) := by nlinarith [hVNa_le, hdm_le]
  have hslow_term : wInfDeriv p a * (a - p.E_K) ≤ wInfDeriv p V * (V - p.E_K) := by
    nlinarith [hV.1, hEK, hdw_ge, hdw_pos]
  unfold dI_ss dI_inst
  nlinarith

private lemma dI_ss_interval_ub {p : MorrisLecar2DParams} (hp : p.IsAdmissible)
    {a b : ℝ} (hEK : p.E_K < a) (hbm : b ≤ p.beta_m) (hbw : b ≤ p.beta_w)
    (hNa : b ≤ p.E_Na) {V : ℝ} (hV : V ∈ Set.Icc a b) :
    dI_ss p V ≤ p.g_leak + p.g_fast * mInf p b + p.g_fast * mInfDeriv p a * (b - p.E_Na) +
      p.g_slow * wInf p b + p.g_slow * wInfDeriv p b * (b - p.E_K) := by
  have hgf := hp.2.2.1
  have hgs := hp.2.2.2.1
  have hgm := hp.2.2.2.2.2.1
  have hgw := hp.2.2.2.2.2.2.1
  have hm_le : mInf p V ≤ mInf p b := sigGate_mono_V hgm hV.2
  have hw_le : wInf p V ≤ wInf p b := sigGate_mono_V hgw hV.2
  have hdm_ge : mInfDeriv p a ≤ mInfDeriv p V := sigGateDeriv_mono_le_beta hgm hV.1 (le_trans hV.2 hbm)
  have hdm_pos : 0 < mInfDeriv p a := (sigGate_core a p.beta_m p.gamma_m hgm).2.2.2.2.2
  have hdw_le : wInfDeriv p V ≤ wInfDeriv p b := sigGateDeriv_mono_le_beta hgw hV.2 hbw
  have hdw_pos : 0 < wInfDeriv p V := (sigGate_core V p.beta_w p.gamma_w hgw).2.2.2.2.2
  have hfast_term : mInfDeriv p V * (V - p.E_Na) ≤ mInfDeriv p a * (b - p.E_Na) := by
    calc mInfDeriv p V * (V - p.E_Na)
        ≤ mInfDeriv p V * (b - p.E_Na) := by nlinarith [hV.2, hdm_ge, hdm_pos]
      _ ≤ mInfDeriv p a * (b - p.E_Na) := by nlinarith [hNa, hdm_ge]
  have hslow_term : wInfDeriv p V * (V - p.E_K) ≤ wInfDeriv p b * (b - p.E_K) := by
    nlinarith [hV.1, hV.2, hEK, hdw_le, hdw_pos]
  unfold dI_ss dI_inst
  nlinarith

private lemma jacTrace_interval_ub {p : MorrisLecar2DParams} (hp : p.IsAdmissible)
    {a b : ℝ} (hbm : b ≤ p.beta_m) (hbw : b ≤ p.beta_w) (hNa : b ≤ p.E_Na)
    {V : ℝ} (hV : V ∈ Set.Icc a b) :
    jacTrace p V ≤
      -(p.g_leak + p.g_fast * mInf p a + p.g_fast * mInfDeriv p b * (a - p.E_Na) +
        p.g_slow * wInf p a) / p.C - p.phi_w / tauW p b := by
  have hC := hp.1
  have hphi := hp.2.1
  have hgf := hp.2.2.1
  have hgs := hp.2.2.2.1
  have hgm := hp.2.2.2.2.2.1
  have hgw := hp.2.2.2.2.2.2.1
  have hm_ge : mInf p a ≤ mInf p V := sigGate_mono_V hgm hV.1
  have hw_ge : wInf p a ≤ wInf p V := sigGate_mono_V hgw hV.1
  have hdm_le : mInfDeriv p V ≤ mInfDeriv p b := sigGateDeriv_mono_le_beta hgm hV.2 hbm
  have hdm_pos : 0 < mInfDeriv p V := (sigGate_core V p.beta_m p.gamma_m hgm).2.2.2.2.2
  have hfast_term : mInfDeriv p b * (a - p.E_Na) ≤ mInfDeriv p V * (V - p.E_Na) := by
    calc mInfDeriv p b * (a - p.E_Na)
        ≤ mInfDeriv p b * (V - p.E_Na) := by nlinarith [hV.1, hdm_le, hdm_pos]
      _ ≤ mInfDeriv p V * (V - p.E_Na) := by nlinarith [hV.2, hNa, hdm_le]
  have hinv_ge : (tauW p b)⁻¹ ≤ (tauW p V)⁻¹ := inv_tauGate_anti_le_beta hgw hV.2 hbw
  have hrate_ge : p.phi_w / tauW p b ≤ p.phi_w / tauW p V := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_ge (le_of_lt hphi)
  unfold jacTrace jac11 jac22 dI_inst
  have hnum : p.g_leak + p.g_fast * mInf p a + p.g_fast * mInfDeriv p b * (a - p.E_Na) + p.g_slow * wInf p a ≤
      p.g_leak + p.g_fast * (mInfDeriv p V * (V - p.E_Na) + mInf p V) + p.g_slow * wInf p V := by
    nlinarith
  have hdiv : -(p.g_leak + p.g_fast * (mInfDeriv p V * (V - p.E_Na) + mInf p V) + p.g_slow * wInf p V) / p.C ≤
      -(p.g_leak + p.g_fast * mInf p a + p.g_fast * mInfDeriv p b * (a - p.E_Na) + p.g_slow * wInf p a) / p.C :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hC)
  linarith

private lemma jacTrace_interval_lb {p : MorrisLecar2DParams} (hp : p.IsAdmissible)
    {a b : ℝ} (hbm : b ≤ p.beta_m) (hbw : b ≤ p.beta_w) (hNa : b ≤ p.E_Na)
    {V : ℝ} (hV : V ∈ Set.Icc a b) :
    -(p.g_leak + p.g_fast * mInf p b + p.g_fast * mInfDeriv p a * (b - p.E_Na) +
      p.g_slow * wInf p b) / p.C - p.phi_w / tauW p a ≤ jacTrace p V := by
  have hC := hp.1
  have hphi := hp.2.1
  have hgf := hp.2.2.1
  have hgs := hp.2.2.2.1
  have hgm := hp.2.2.2.2.2.1
  have hgw := hp.2.2.2.2.2.2.1
  have hm_le : mInf p V ≤ mInf p b := sigGate_mono_V hgm hV.2
  have hw_le : wInf p V ≤ wInf p b := sigGate_mono_V hgw hV.2
  have hdm_ge : mInfDeriv p a ≤ mInfDeriv p V := sigGateDeriv_mono_le_beta hgm hV.1 (le_trans hV.2 hbm)
  have hdm_pos : 0 < mInfDeriv p a := (sigGate_core a p.beta_m p.gamma_m hgm).2.2.2.2.2
  have hfast_term : mInfDeriv p V * (V - p.E_Na) ≤ mInfDeriv p a * (b - p.E_Na) := by
    calc mInfDeriv p V * (V - p.E_Na)
        ≤ mInfDeriv p V * (b - p.E_Na) := by nlinarith [hV.2, hdm_ge, hdm_pos]
      _ ≤ mInfDeriv p a * (b - p.E_Na) := by nlinarith [hNa, hdm_ge]
  have hinv_le : (tauW p V)⁻¹ ≤ (tauW p a)⁻¹ := inv_tauGate_anti_le_beta hgw hV.1 (le_trans hV.2 hbw)
  have hrate_le : p.phi_w / tauW p V ≤ p.phi_w / tauW p a := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_le (le_of_lt hphi)
  unfold jacTrace jac11 jac22 dI_inst
  have hnum : p.g_leak + p.g_fast * (mInfDeriv p V * (V - p.E_Na) + mInf p V) + p.g_slow * wInf p V ≤
      p.g_leak + p.g_fast * mInf p b + p.g_fast * mInfDeriv p a * (b - p.E_Na) + p.g_slow * wInf p b := by
    nlinarith
  have hdiv : -(p.g_leak + p.g_fast * mInf p b + p.g_fast * mInfDeriv p a * (b - p.E_Na) + p.g_slow * wInf p b) / p.C ≤
      -(p.g_leak + p.g_fast * (mInfDeriv p V * (V - p.E_Na) + mInf p V) + p.g_slow * wInf p V) / p.C :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hC)
  linarith

private lemma fast_deriv_term_lb {beta gamma a b V E_Na : ℝ} (hg : 0 < gamma)
    (hV : V ∈ Set.Icc a b) (hb : b ≤ beta) (hNa : b ≤ E_Na) :
    sigGateDeriv b beta gamma * (a - E_Na) ≤ sigGateDeriv V beta gamma * (V - E_Na) := by
  have hdm_le : sigGateDeriv V beta gamma ≤ sigGateDeriv b beta gamma :=
    sigGateDeriv_mono_le_beta hg hV.2 hb
  have hdm_pos : 0 < sigGateDeriv b beta gamma := (sigGate_core b beta gamma hg).2.2.2.2.2
  calc sigGateDeriv b beta gamma * (a - E_Na)
      ≤ sigGateDeriv b beta gamma * (V - E_Na) :=
        mul_le_mul_of_nonneg_left (by linarith [hV.1]) (le_of_lt hdm_pos)
    _ ≤ sigGateDeriv V beta gamma * (V - E_Na) :=
        mul_le_mul_of_nonpos_right hdm_le (by linarith [hV.2])

/-! ### Theorem 3: Verbatim Errata Audit (Errata 1a, 1b & 3) -/

theorem solution_verbatim_errata_stability_criterion_neutral_saddle_and_time_deriv :
    TargetVerbatimErrataStabilityCriterionNeutralSaddleAndTimeDeriv := by
  have hdet_iff := (solution_2d_jacobian_nullcline_geometry_and_tangency_impossibility).2.1
  have hnull := (solution_2d_jacobian_nullcline_geometry_and_tangency_impossibility).2.2
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Verbatim Erratum 1a on Class 3 (beta_w = -21 mV) at V = -38 mV
    have hm := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg38.1 exp_m_neg38.2
    have hw := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w21_neg38.1 exp_w21_neg38.2
    norm_num at hm hw
    have hp3 : witnessClass3.IsAdmissible := nonvacuous.2.2.1
    have hI_lo : (74 : ℝ) < I_ss witnessClass3 (-38) := by
      unfold I_ss I_ion I_inst I_leak I_fast I_slow mInf wInf witnessClass3 mkPublished2D
      dsimp only
      linarith [hm.1, hm.2.1, hw.1, hw.2.1]
    have hI_hi : I_ss witnessClass3 (-38) < 76 := by
      unfold I_ss I_ion I_inst I_leak I_fast I_slow mInf wInf witnessClass3 mkPublished2D
      dsimp only
      linarith [hm.1, hm.2.1, hw.1, hw.2.1]
    have hdIinst_hi : dI_inst witnessClass3 (-38) < -835 / 1000 := by
      unfold dI_inst mInf mInfDeriv witnessClass3 mkPublished2D
      dsimp only
      linarith [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]
    have hdIinst_lo : -85 / 100 < dI_inst witnessClass3 (-38) := by
      unfold dI_inst mInf mInfDeriv witnessClass3 mkPublished2D
      dsimp only
      linarith [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]
    have hrate_lo : (207 : ℝ) / 1000 < witnessClass3.phi_w / tauW witnessClass3 (-38) := by
      unfold tauW witnessClass3 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hw.2.2.2.2.1]
    have hrate_hi : witnessClass3.phi_w / tauW witnessClass3 (-38) < 208 / 1000 := by
      unfold tauW witnessClass3 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hw.2.2.2.2.2]
    have htr_neg : jacTrace witnessClass3 (-38) < 0 := by
      unfold jacTrace jac11 jac22 wInf witnessClass3 mkPublished2D
      dsimp only
      have h1 : (20 : ℝ) * sigGate (-38) (-21) 10 > 64 / 100 := by linarith [hw.1]
      have h2 : dI_inst witnessClass3 (-38) > -85 / 100 := hdIinst_lo
      have h3 : (3 : ℝ) / 20 / tauW witnessClass3 (-38) > 207 / 1000 := hrate_lo
      change -(dI_inst witnessClass3 (-38) + 20 * sigGate (-38) (-21) 10) / 2 +
        -((3 : ℝ) / 20 / tauW witnessClass3 (-38)) < 0
      linarith
    have hdIss_pos : 0 < dI_ss witnessClass3 (-38) := by
      unfold dI_ss wInf wInfDeriv witnessClass3 mkPublished2D
      dsimp only
      change dI_inst witnessClass3 (-38) +
        20 * (sigGateDeriv (-38) (-21) 10 * (-38 - -100) + sigGate (-38) (-21) 10) > 0
      linarith [hdIinst_lo, hw.1, hw.2.2.1]
    have hdet_pos : 0 < jacDet witnessClass3 (-38) :=
      (hdet_iff witnessClass3 hp3 (-38)).2.2.1.mpr hdIss_pos
    have hJ11_pos : 0 < jac11 witnessClass3 (-38) := by
      unfold jac11 wInf witnessClass3 mkPublished2D
      dsimp only
      change -(dI_inst witnessClass3 (-38) + 20 * sigGate (-38) (-21) 10) / 2 > 0
      linarith [hdIinst_hi, hw.2.1]
    have hdwV_pos : 0 < dwVNull witnessClass3 (I_ss witnessClass3 (-38)) (-38) := by
      have hslope := (hnull witnessClass3 hp3 (-38) (by unfold witnessClass3 mkPublished2D; norm_num)).2.2.1
      rw [hslope]
      have hcoeff : 0 < witnessClass3.C / (witnessClass3.g_slow * (-38 - witnessClass3.E_K)) := by
        unfold witnessClass3 mkPublished2D; norm_num
      exact mul_pos hcoeff hJ11_pos
    have h2x : 2 * (witnessClass3.phi_w / tauW witnessClass3 (-38)) <
        -dI_inst witnessClass3 (-38) / witnessClass3.C := by
      have hC2 : witnessClass3.C = 2 := rfl
      rw [hC2]
      linarith [hdIinst_hi, hrate_hi]
    have hproxy_pos : 0 < paperTraceProxy witnessClass3 (-38) := by
      unfold paperTraceProxy
      linarith [h2x, hrate_lo]
    exact ⟨hI_lo, hI_hi, htr_neg, hdet_pos, hdwV_pos, h2x, hproxy_pos⟩
  · -- Part 2: Verbatim Erratum 1b — neutral saddle on Class 1 (beta_w = 0 mV) in (-38, -37)
    have hp1 : witnessClass1.IsAdmissible := nonvacuous.1
    have hm38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg38.1 exp_m_neg38.2
    have hm37 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg37.1 exp_m_neg37.2
    have hw38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w0_neg38.1 exp_w0_neg38.2
    have hw37 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w0_neg37.1 exp_w0_neg37.2
    norm_num at hm38 hm37 hw38 hw37
    have htr38 : jacTrace witnessClass1 (-38) < 0 := by
      unfold jacTrace jac11 jac22 dI_inst mInf mInfDeriv wInf tauW witnessClass1 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hm38.1, hm38.2.2.2.1, hw38.1, hw38.2.2.2.2.1]
    have htr37 : 0 < jacTrace witnessClass1 (-37) := by
      unfold jacTrace jac11 jac22 dI_inst mInf mInfDeriv wInf tauW witnessClass1 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hm37.2.1, hm37.2.2.1, hw37.2.1, hw37.2.2.2.2.2]
    have hproxy37 : 0 < paperTraceProxy witnessClass1 (-37) := by
      have hg := (hdet_iff witnessClass1 hp1 (-37)).2.2.2
      linarith [htr37, hg.1, hg.2]
    have hdIss_ub : ∀ V ∈ Set.Icc (-38 : ℝ) (-37), dI_ss witnessClass1 V < 0 := by
      intro V hV
      have h1 := dI_ss_interval_ub hp1 (a := -38) (b := -37)
        (by unfold witnessClass1 mkPublished2D; norm_num)
        (by unfold witnessClass1 mkPublished2D; norm_num)
        (by unfold witnessClass1 mkPublished2D; norm_num)
        (by unfold witnessClass1 mkPublished2D; norm_num) hV
      have h2 : witnessClass1.g_leak + witnessClass1.g_fast * mInf witnessClass1 (-37) +
          witnessClass1.g_fast * mInfDeriv witnessClass1 (-38) * (-37 - witnessClass1.E_Na) +
          witnessClass1.g_slow * wInf witnessClass1 (-37) +
          witnessClass1.g_slow * wInfDeriv witnessClass1 (-37) * (-37 - witnessClass1.E_K) < 0 := by
        unfold mInf mInfDeriv wInf wInfDeriv witnessClass1 mkPublished2D
        dsimp only
        linarith [hm37.2.1, hm38.2.2.1, hw37.2.1, hw37.2.2.2.1]
      linarith
    have hdet37_neg : jacDet witnessClass1 (-37) < 0 := by
      have h1 := (hdet_iff witnessClass1 hp1 (-37)).1
      have hpos : 0 < witnessClass1.phi_w / (witnessClass1.C * tauW witnessClass1 (-37)) :=
        div_pos hp1.2.1 (mul_pos hp1.1 (tauGate_bounds hp1.2.2.2.2.2.2.1).1)
      rw [h1]
      exact mul_neg_of_pos_of_neg hpos (hdIss_ub (-37) (by norm_num))
    rcases ivt_zero_of_lt_gt (by norm_num : (-38 : ℝ) < -37)
        (continuous_jacTrace witnessClass1 hp1).continuousOn htr38 htr37 with ⟨V_NS, hV_NS, htr0⟩
    have hdet_NS_neg : jacDet witnessClass1 V_NS < 0 := by
      have h1 := (hdet_iff witnessClass1 hp1 V_NS).1
      have hpos : 0 < witnessClass1.phi_w / (witnessClass1.C * tauW witnessClass1 V_NS) :=
        div_pos hp1.2.1 (mul_pos hp1.1 (tauGate_bounds hp1.2.2.2.2.2.2.1).1)
      rw [h1]
      exact mul_neg_of_pos_of_neg hpos (hdIss_ub V_NS ⟨le_of_lt hV_NS.1, le_of_lt hV_NS.2⟩)
    exact ⟨⟨V_NS, hV_NS, htr0, hdet_NS_neg⟩, htr37, hproxy37, hdet37_neg⟩
  · -- Part 3: Verbatim Erratum 3 — d/dt [I_ss(V(t))] = 0 at EVERY equilibrium
    intro p hp I_stim V w t hV
    have hIss_d := (solution_2d_jacobian_nullcline_geometry_and_tangency_impossibility).1 p hp I_stim (V t)
    have hcomp : HasDerivAt (fun s => I_ss p (V s)) (dI_ss p (V t) * dVdt p I_stim (V t) (w t)) t :=
      hIss_d.2.1.comp t hV
    refine ⟨hcomp, ?_⟩
    intro heq
    rw [heq.1, mul_zero] at hcomp
    exact hcomp

/-! ### Theorem 4: Published 2D Bifurcation Trichotomy & `beta_w = -10 mV` Boundary Audit (Erratum 4) -/

theorem solution_published_2d_bifurcation_trichotomy_and_boundary_audit :
    TargetPublished2DBifurcationTrichotomyAndBoundaryAudit := by
  have hdet_iff := (solution_2d_jacobian_nullcline_geometry_and_tangency_impossibility).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Class 1 (beta_w = 0 mV): SNIC fold in (-45, -40) with tr < 0, plus upper fold in (-30, -10)
    have hp1 : witnessClass1.IsAdmissible := nonvacuous.1
    have hm45 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg45.1 exp_m_neg45.2
    have hm40 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg40.1 exp_m_neg40.2
    have hm30 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg30.1 exp_m_neg30.2
    have hm10 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg10.1 exp_m_neg10.2
    have hw45 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w0_neg45.1 exp_w0_neg45.2
    have hw40 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w0_neg40.1 exp_w0_neg40.2
    have hw30 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w0_neg30.1 exp_w0_neg30.2
    have hw10 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w0_neg10.1 exp_w0_neg10.2
    norm_num at hm45 hm40 hm30 hm10 hw45 hw40 hw30 hw10
    have hd45 : 0 < dI_ss witnessClass1 (-45) := by
      unfold dI_ss dI_inst mInf mInfDeriv wInf wInfDeriv witnessClass1 mkPublished2D
      dsimp only
      linarith [hm45.1, hm45.2.2.2.1, hw45.1, hw45.2.2.1]
    have hd40 : dI_ss witnessClass1 (-40) < 0 := by
      unfold dI_ss dI_inst mInf mInfDeriv wInf wInfDeriv witnessClass1 mkPublished2D
      dsimp only
      linarith [hm40.2.1, hm40.2.2.1, hw40.2.1, hw40.2.2.2.1]
    have hd30 : dI_ss witnessClass1 (-30) < 0 := by
      unfold dI_ss dI_inst mInf mInfDeriv wInf wInfDeriv witnessClass1 mkPublished2D
      dsimp only
      linarith [hm30.2.1, hm30.2.2.1, hw30.2.1, hw30.2.2.2.1]
    have hd10 : 0 < dI_ss witnessClass1 (-10) := by
      unfold dI_ss dI_inst mInf mInfDeriv wInf wInfDeriv witnessClass1 mkPublished2D
      dsimp only
      linarith [hm10.1, hm10.2.2.2.1, hw10.1, hw10.2.2.1]
    rcases ivt_zero_of_gt_lt (by norm_num : (-45 : ℝ) < -40)
        (continuous_dI_ss witnessClass1 hp1).continuousOn hd45 hd40 with ⟨V1, hV1, hd1⟩
    have hdet1 : jacDet witnessClass1 V1 = 0 := (hdet_iff witnessClass1 hp1 V1).2.1.mpr hd1
    have htr1 : jacTrace witnessClass1 V1 < 0 := by
      have hub := jacTrace_interval_ub hp1 (a := -45) (b := -40)
        (by unfold witnessClass1 mkPublished2D; norm_num)
        (by unfold witnessClass1 mkPublished2D; norm_num)
        (by unfold witnessClass1 mkPublished2D; norm_num)
        ⟨le_of_lt hV1.1, le_of_lt hV1.2⟩
      have hneg : -(witnessClass1.g_leak + witnessClass1.g_fast * mInf witnessClass1 (-45) +
          witnessClass1.g_fast * mInfDeriv witnessClass1 (-40) * (-45 - witnessClass1.E_Na) +
          witnessClass1.g_slow * wInf witnessClass1 (-45)) / witnessClass1.C -
          witnessClass1.phi_w / tauW witnessClass1 (-40) < 0 := by
        unfold mInf mInfDeriv wInf tauW witnessClass1 mkPublished2D
        dsimp only
        rw [div_eq_mul_inv (3 / 20)]
        linarith [hm45.1, hm40.2.2.2.1, hw45.1, hw40.2.2.2.2.1]
      linarith
    rcases ivt_zero_of_lt_gt (by norm_num : (-30 : ℝ) < -10)
        (continuous_dI_ss witnessClass1 hp1).continuousOn hd30 hd10 with ⟨V2, hV2, hd2⟩
    have hdet2 : jacDet witnessClass1 V2 = 0 := (hdet_iff witnessClass1 hp1 V2).2.1.mpr hd2
    exact ⟨hd45, hd40, hd10, ⟨V1, hV1, hdet1, htr1⟩, ⟨V2, hV2, hdet2⟩⟩
  · -- Class 2 (beta_w = -13 mV): Hopf bifurcation in (-40, -38) with det J > 0
    have hp2 : witnessClass2.IsAdmissible := nonvacuous.2.1
    have hm40 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg40.1 exp_m_neg40.2
    have hm38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg38.1 exp_m_neg38.2
    have hw40 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w13_neg40.1 exp_w13_neg40.2
    have hw38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w13_neg38.1 exp_w13_neg38.2
    norm_num at hm40 hm38 hw40 hw38
    have htr40 : jacTrace witnessClass2 (-40) < 0 := by
      unfold jacTrace jac11 jac22 dI_inst mInf mInfDeriv wInf tauW witnessClass2 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hm40.1, hm40.2.2.2.1, hw40.1, hw40.2.2.2.2.1]
    have htr38 : 0 < jacTrace witnessClass2 (-38) := by
      unfold jacTrace jac11 jac22 dI_inst mInf mInfDeriv wInf tauW witnessClass2 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hm38.2.1, hm38.2.2.1, hw38.2.1, hw38.2.2.2.2.2]
    rcases ivt_zero_of_lt_gt (by norm_num : (-40 : ℝ) < -38)
        (continuous_jacTrace witnessClass2 hp2).continuousOn htr40 htr38 with ⟨VH, hVH, htr0⟩
    have hdIss_pos : 0 < dI_ss witnessClass2 VH := by
      have hlb := dI_ss_interval_lb hp2 (a := -40) (b := -38)
        (by unfold witnessClass2 mkPublished2D; norm_num)
        (by unfold witnessClass2 mkPublished2D; norm_num)
        (by unfold witnessClass2 mkPublished2D; norm_num)
        (by unfold witnessClass2 mkPublished2D; norm_num)
        ⟨le_of_lt hVH.1, le_of_lt hVH.2⟩
      have hpos : 0 < witnessClass2.g_leak + witnessClass2.g_fast * mInf witnessClass2 (-40) +
          witnessClass2.g_fast * mInfDeriv witnessClass2 (-38) * (-40 - witnessClass2.E_Na) +
          witnessClass2.g_slow * wInf witnessClass2 (-40) +
          witnessClass2.g_slow * wInfDeriv witnessClass2 (-40) * (-40 - witnessClass2.E_K) := by
        unfold mInf mInfDeriv wInf wInfDeriv witnessClass2 mkPublished2D
        dsimp only
        linarith [hm40.1, hm38.2.2.2.1, hw40.1, hw40.2.2.1]
      linarith
    exact ⟨VH, hVH, htr0, (hdet_iff witnessClass2 hp2 VH).2.2.1.mpr hdIss_pos⟩
  · -- Class 3 (beta_w = -21 mV): stable at V = -37 (I_ss > 80) and Hopf in (-37, -35) with I_ss > 80
    have hp3 : witnessClass3.IsAdmissible := nonvacuous.2.2.1
    have hm37 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg37.1 exp_m_neg37.2
    have hm35 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg35.1 exp_m_neg35.2
    have hw37 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w21_neg37.1 exp_w21_neg37.2
    have hw35 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w21_neg35.1 exp_w21_neg35.2
    norm_num at hm37 hm35 hw37 hw35
    have hI37 : (80 : ℝ) < I_ss witnessClass3 (-37) := by
      unfold I_ss I_ion I_inst I_leak I_fast I_slow mInf wInf witnessClass3 mkPublished2D
      dsimp only
      linarith [hm37.2.1, hw37.1]
    have htr37 : jacTrace witnessClass3 (-37) < 0 := by
      unfold jacTrace jac11 jac22 dI_inst mInf mInfDeriv wInf tauW witnessClass3 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hm37.1, hm37.2.2.2.1, hw37.1, hw37.2.2.2.2.1]
    have htr35 : 0 < jacTrace witnessClass3 (-35) := by
      unfold jacTrace jac11 jac22 dI_inst mInf mInfDeriv wInf tauW witnessClass3 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hm35.2.1, hm35.2.2.1, hw35.2.1, hw35.2.2.2.2.2]
    have hdIss_on : ∀ V ∈ Set.Icc (-37 : ℝ) (-35), 0 < dI_ss witnessClass3 V := by
      intro V hV
      have hlb := dI_ss_interval_lb hp3 (a := -37) (b := -35)
        (by unfold witnessClass3 mkPublished2D; norm_num)
        (by unfold witnessClass3 mkPublished2D; norm_num)
        (by unfold witnessClass3 mkPublished2D; norm_num)
        (by unfold witnessClass3 mkPublished2D; norm_num) hV
      have hpos : 0 < witnessClass3.g_leak + witnessClass3.g_fast * mInf witnessClass3 (-37) +
          witnessClass3.g_fast * mInfDeriv witnessClass3 (-35) * (-37 - witnessClass3.E_Na) +
          witnessClass3.g_slow * wInf witnessClass3 (-37) +
          witnessClass3.g_slow * wInfDeriv witnessClass3 (-37) * (-37 - witnessClass3.E_K) := by
        unfold mInf mInfDeriv wInf wInfDeriv witnessClass3 mkPublished2D
        dsimp only
        linarith [hm37.1, hm35.2.2.2.1, hw37.1, hw37.2.2.1]
      linarith
    have hdet37 : 0 < jacDet witnessClass3 (-37) :=
      (hdet_iff witnessClass3 hp3 (-37)).2.2.1.mpr (hdIss_on (-37) (by norm_num))
    rcases ivt_zero_of_lt_gt (by norm_num : (-37 : ℝ) < -35)
        (continuous_jacTrace witnessClass3 hp3).continuousOn htr37 htr35 with ⟨VH, hVH, htr0⟩
    have hdetH : 0 < jacDet witnessClass3 VH :=
      (hdet_iff witnessClass3 hp3 VH).2.2.1.mpr (hdIss_on VH ⟨le_of_lt hVH.1, le_of_lt hVH.2⟩)
    have hIH : (80 : ℝ) < I_ss witnessClass3 VH := by
      have hmono : MonotoneOn (I_ss witnessClass3) (Set.Icc (-37 : ℝ) (-35)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        · exact (continuous_iff_continuousAt.mpr fun V =>
            ((solution_2d_jacobian_nullcline_geometry_and_tangency_impossibility).1
              witnessClass3 hp3 0 V).2.1.continuousAt).continuousOn
        · intro V _
          exact ((solution_2d_jacobian_nullcline_geometry_and_tangency_impossibility).1
            witnessClass3 hp3 0 V).2.1.differentiableAt.differentiableWithinAt
        · intro V hV
          rw [((solution_2d_jacobian_nullcline_geometry_and_tangency_impossibility).1
            witnessClass3 hp3 0 V).2.1.deriv]
          exact le_of_lt (hdIss_on V (interior_subset hV))
      have hle := hmono (by norm_num : (-37 : ℝ) ∈ Set.Icc (-37) (-35))
        ⟨le_of_lt hVH.1, le_of_lt hVH.2⟩ (le_of_lt hVH.1)
      linarith
    exact ⟨hI37, htr37, hdet37, VH, hVH, htr0, hdetH, hIH⟩
  · -- Verbatim Erratum 4: boundary beta_w = -10 mV still undergoes Hopf in (-38.5, -38) with det J > 0
    have hp10 : witnessBoundaryBwNeg10.IsAdmissible := nonvacuous.2.2.2.1
    have hm385 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg385.1 exp_m_neg385.2
    have hm38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg38.1 exp_m_neg38.2
    have hw385 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg385.1 exp_w10_neg385.2
    have hw38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg38.1 exp_w10_neg38.2
    norm_num at hm385 hm38 hw385 hw38
    have htr385 : jacTrace witnessBoundaryBwNeg10 (-77 / 2) < 0 := by
      unfold jacTrace jac11 jac22 dI_inst mInf mInfDeriv wInf tauW witnessBoundaryBwNeg10 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hm385.1, hm385.2.2.2.1, hw385.1, hw385.2.2.2.2.1]
    have htr38 : 0 < jacTrace witnessBoundaryBwNeg10 (-38) := by
      unfold jacTrace jac11 jac22 dI_inst mInf mInfDeriv wInf tauW witnessBoundaryBwNeg10 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hm38.2.1, hm38.2.2.1, hw38.2.1, hw38.2.2.2.2.2]
    rcases ivt_zero_of_lt_gt (by norm_num : (-77 / 2 : ℝ) < -38)
        (continuous_jacTrace witnessBoundaryBwNeg10 hp10).continuousOn htr385 htr38 with ⟨VH, hVH, htr0⟩
    have hdIss_pos : 0 < dI_ss witnessBoundaryBwNeg10 VH := by
      have hlb := dI_ss_interval_lb hp10 (a := -77 / 2) (b := -38)
        (by unfold witnessBoundaryBwNeg10 mkPublished2D; norm_num)
        (by unfold witnessBoundaryBwNeg10 mkPublished2D; norm_num)
        (by unfold witnessBoundaryBwNeg10 mkPublished2D; norm_num)
        (by unfold witnessBoundaryBwNeg10 mkPublished2D; norm_num)
        ⟨le_of_lt hVH.1, le_of_lt hVH.2⟩
      have hpos : 0 < witnessBoundaryBwNeg10.g_leak +
          witnessBoundaryBwNeg10.g_fast * mInf witnessBoundaryBwNeg10 (-77 / 2) +
          witnessBoundaryBwNeg10.g_fast * mInfDeriv witnessBoundaryBwNeg10 (-38) *
            (-77 / 2 - witnessBoundaryBwNeg10.E_Na) +
          witnessBoundaryBwNeg10.g_slow * wInf witnessBoundaryBwNeg10 (-77 / 2) +
          witnessBoundaryBwNeg10.g_slow * wInfDeriv witnessBoundaryBwNeg10 (-77 / 2) *
            (-77 / 2 - witnessBoundaryBwNeg10.E_K) := by
        unfold mInf mInfDeriv wInf wInfDeriv witnessBoundaryBwNeg10 mkPublished2D
        dsimp only
        linarith [hm385.1, hm38.2.2.2.1, hw385.1, hw385.2.2.1]
      linarith
    exact ⟨VH, hVH, htr0, (hdet_iff witnessBoundaryBwNeg10 hp10 VH).2.2.1.mpr hdIss_pos⟩

/-! ### Theorem 5: Parameter-Equivalence Monotonicity & Fig. 8D Pre-Fold Hopf Audit (Erratum 5) -/

private lemma sigGate_strictMono_arg {x1 x2 : ℝ} (h : x1 < x2) :
    (1 + Real.tanh x1) / 2 < (1 + Real.tanh x2) / 2 := by
  have hd : StrictMono (fun x => (1 + Real.tanh x) / 2) := by
    apply strictMono_of_deriv_pos
    intro x
    have h1 : HasDerivAt (fun t => (1 + Real.tanh t) / 2) ((1 / (Real.cosh x) ^ 2) / 2) x :=
      ((hasDerivAt_tanh_real x).const_add 1).div_const 2
    rw [h1.deriv]
    have hc := cosh_pos x
    positivity
  exact hd h

theorem solution_parameter_equivalence_monotonicity_and_fig8d_audit :
    TargetParameterEquivalenceMonotonicityAndFig8DAudit := by
  have hdet_iff := (solution_2d_jacobian_nullcline_geometry_and_tangency_impossibility).2.1
  refine ⟨?_, ?_⟩
  · intro p hp V hVK hVNa
    have hgf := hp.2.2.1
    have hgs := hp.2.2.2.1
    have hgm := hp.2.2.2.2.2.1
    have hgw := hp.2.2.2.2.2.2.1
    have hVK_pos : 0 < V - p.E_K := by linarith
    have hVNa_neg : V - p.E_Na < 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b1 b2 hlt
      unfold I_ss I_ion I_inst I_leak I_fast I_slow mInf wInf sigGate
      dsimp only
      have harg : (V - b2) / p.gamma_w < (V - b1) / p.gamma_w :=
        div_lt_div_of_pos_right (by linarith) hgw
      have hsig := sigGate_strictMono_arg harg
      nlinarith [mul_pos hgs hVK_pos]
    · intro bm1 bm2 hlt
      unfold I_ss I_ion I_inst I_leak I_fast I_slow mInf wInf sigGate
      dsimp only
      have harg : (V - bm2) / p.gamma_m < (V - bm1) / p.gamma_m :=
        div_lt_div_of_pos_right (by linarith) hgm
      have hsig := sigGate_strictMono_arg harg
      nlinarith [mul_neg_of_pos_of_neg hgf hVNa_neg]
    · intro gf1 gf2 _ hlt
      unfold I_ss I_ion I_inst I_leak I_fast I_slow mInf wInf
      dsimp only
      have hm_pos : 0 < sigGate V p.beta_m p.gamma_m := (sigGate_core V p.beta_m p.gamma_m hgm).1
      nlinarith [mul_neg_of_pos_of_neg hm_pos hVNa_neg]
    · intro gs1 gs2 _ hlt
      have hw_pos : 0 < sigGate V p.beta_w p.gamma_w := (sigGate_core V p.beta_w p.gamma_w hgw).1
      have hdw_pos : 0 < sigGateDeriv V p.beta_w p.gamma_w :=
        (sigGate_core V p.beta_w p.gamma_w hgw).2.2.2.2.2
      constructor
      · unfold I_ss I_ion I_inst I_leak I_fast I_slow mInf wInf
        dsimp only
        nlinarith [mul_pos hw_pos hVK_pos]
      · unfold dI_ss dI_inst mInf mInfDeriv wInf wInfDeriv
        dsimp only
        have hpos : 0 < sigGateDeriv V p.beta_w p.gamma_w * (V - p.E_K) +
            sigGate V p.beta_w p.gamma_w := by nlinarith
        nlinarith
    · intro hVbw gw1 gw2 hgw1 hlt
      unfold I_ss I_ion I_inst I_leak I_fast I_slow mInf wInf sigGate
      dsimp only
      have hgw2 : 0 < gw2 := lt_trans hgw1 hlt
      have harg : (V - p.beta_w) / gw1 < (V - p.beta_w) / gw2 := by
        rw [div_lt_div_iff₀ hgw1 hgw2]
        nlinarith
      have hsig := sigGate_strictMono_arg harg
      nlinarith [mul_pos hgs hVK_pos]
  · -- Verbatim Erratum 5: Fig. 8D (g_slow = 7, beta_w = -10, gamma_w = 13) has Hopf BEFORE fold
    have hp8d : witnessFig8D_gslow7.IsAdmissible := nonvacuous.2.2.2.2.1
    have hm3925 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg3925.1 exp_m_neg3925.2
    have hm3875 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg3875.1 exp_m_neg3875.2
    have hm38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg38.1 exp_m_neg38.2
    have hm36 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg36.1 exp_m_neg36.2
    have hw3925 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w8d_neg3925.1 exp_w8d_neg3925.2
    have hw3875 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w8d_neg3875.1 exp_w8d_neg3875.2
    have hw38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w8d_neg38.1 exp_w8d_neg38.2
    have hw36 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w8d_neg36.1 exp_w8d_neg36.2
    norm_num at hm3925 hm3875 hm38 hm36 hw3925 hw3875 hw38 hw36
    -- 1. Hopf in (-39.25, -38.75)
    have htr_a : jacTrace witnessFig8D_gslow7 (-157 / 4) < 0 := by
      unfold jacTrace jac11 jac22 dI_inst mInf mInfDeriv wInf tauW witnessFig8D_gslow7 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hm3925.1, hm3925.2.2.2.1, hw3925.1, hw3925.2.2.2.2.1]
    have htr_b : 0 < jacTrace witnessFig8D_gslow7 (-155 / 4) := by
      unfold jacTrace jac11 jac22 dI_inst mInf mInfDeriv wInf tauW witnessFig8D_gslow7 mkPublished2D
      dsimp only
      rw [div_eq_mul_inv (3 / 20)]
      linarith [hm3875.2.1, hm3875.2.2.1, hw3875.2.1, hw3875.2.2.2.2.2]
    rcases ivt_zero_of_lt_gt (by norm_num : (-157 / 4 : ℝ) < -155 / 4)
        (continuous_jacTrace witnessFig8D_gslow7 hp8d).continuousOn htr_a htr_b with ⟨VH, hVH, htr0⟩
    have hdIss_H : 0 < dI_ss witnessFig8D_gslow7 VH := by
      have hlb := dI_ss_interval_lb hp8d (a := -157 / 4) (b := -155 / 4)
        (by unfold witnessFig8D_gslow7 mkPublished2D; norm_num)
        (by unfold witnessFig8D_gslow7 mkPublished2D; norm_num)
        (by unfold witnessFig8D_gslow7 mkPublished2D; norm_num)
        (by unfold witnessFig8D_gslow7 mkPublished2D; norm_num)
        ⟨le_of_lt hVH.1, le_of_lt hVH.2⟩
      have hpos : 0 < witnessFig8D_gslow7.g_leak +
          witnessFig8D_gslow7.g_fast * mInf witnessFig8D_gslow7 (-157 / 4) +
          witnessFig8D_gslow7.g_fast * mInfDeriv witnessFig8D_gslow7 (-155 / 4) *
            (-157 / 4 - witnessFig8D_gslow7.E_Na) +
          witnessFig8D_gslow7.g_slow * wInf witnessFig8D_gslow7 (-157 / 4) +
          witnessFig8D_gslow7.g_slow * wInfDeriv witnessFig8D_gslow7 (-157 / 4) *
            (-157 / 4 - witnessFig8D_gslow7.E_K) := by
        unfold mInf mInfDeriv wInf wInfDeriv witnessFig8D_gslow7 mkPublished2D
        dsimp only
        linarith [hm3925.1, hm3875.2.2.2.1, hw3925.1, hw3925.2.2.1]
      linarith
    -- 2. Saddle-node fold in (-38, -36) with strictly positive trace (unstable-branch fold!)
    have hd38 : 0 < dI_ss witnessFig8D_gslow7 (-38) := by
      unfold dI_ss dI_inst mInf mInfDeriv wInf wInfDeriv witnessFig8D_gslow7 mkPublished2D
      dsimp only
      linarith [hm38.1, hm38.2.2.2.1, hw38.1, hw38.2.2.1]
    have hd36 : dI_ss witnessFig8D_gslow7 (-36) < 0 := by
      unfold dI_ss dI_inst mInf mInfDeriv wInf wInfDeriv witnessFig8D_gslow7 mkPublished2D
      dsimp only
      linarith [hm36.2.1, hm36.2.2.1, hw36.2.1, hw36.2.2.2.1]
    rcases ivt_zero_of_gt_lt (by norm_num : (-38 : ℝ) < -36)
        (continuous_dI_ss witnessFig8D_gslow7 hp8d).continuousOn hd38 hd36 with ⟨VSN, hVSN, hd0⟩
    have htr_SN : 0 < jacTrace witnessFig8D_gslow7 VSN := by
      have hlb := jacTrace_interval_lb hp8d (a := -38) (b := -36)
        (by unfold witnessFig8D_gslow7 mkPublished2D; norm_num)
        (by unfold witnessFig8D_gslow7 mkPublished2D; norm_num)
        (by unfold witnessFig8D_gslow7 mkPublished2D; norm_num)
        ⟨le_of_lt hVSN.1, le_of_lt hVSN.2⟩
      have hpos : 0 < -(witnessFig8D_gslow7.g_leak +
          witnessFig8D_gslow7.g_fast * mInf witnessFig8D_gslow7 (-36) +
          witnessFig8D_gslow7.g_fast * mInfDeriv witnessFig8D_gslow7 (-38) *
            (-36 - witnessFig8D_gslow7.E_Na) +
          witnessFig8D_gslow7.g_slow * wInf witnessFig8D_gslow7 (-36)) / witnessFig8D_gslow7.C -
          witnessFig8D_gslow7.phi_w / tauW witnessFig8D_gslow7 (-38) := by
        unfold mInf mInfDeriv wInf tauW witnessFig8D_gslow7 mkPublished2D
        dsimp only
        rw [div_eq_mul_inv (3 / 20)]
        linarith [hm36.2.1, hm38.2.2.1, hw36.2.1, hw38.2.2.2.2.2]
      linarith
    exact ⟨⟨VH, hVH, htr0, (hdet_iff witnessFig8D_gslow7 hp8d VH).2.2.1.mpr hdIss_H⟩,
      ⟨VSN, hVSN, (hdet_iff witnessFig8D_gslow7 hp8d VSN).2.1.mpr hd0, htr_SN⟩⟩

/-! ### Theorem 6: 3D Subthreshold-Current Model, Routh-Hurwitz Stability & Fig. 1C Adaptation -/

private lemma continuous_dI_ss3D (p : MorrisLecar3DParams) (hp : p.IsAdmissible) :
    Continuous (dI_ss3D p) := by
  unfold dI_ss3D yInfDeriv3D yInf3D zInfDeriv3D zInf3D
  have h1 : Continuous (fun V => p.g_leak + p.g_fast *
      (sigGateDeriv V p.beta_m p.gamma_m * (V - p.E_Na) + sigGate V p.beta_m p.gamma_m)) :=
    continuous_const.add
      (continuous_const.mul
        (((continuous_sigGateDeriv p.beta_m p.gamma_m hp.2.2.2.2.2.1).mul
          (continuous_id.sub continuous_const)).add (continuous_sigGate p.beta_m p.gamma_m)))
  have h2 : Continuous (fun V => p.g_Kdr *
      (sigGateDeriv V p.beta_y p.gamma_y * (V - p.E_K) + sigGate V p.beta_y p.gamma_y)) :=
    continuous_const.mul
      (((continuous_sigGateDeriv p.beta_y p.gamma_y hp.2.2.2.2.2.2.2.1).mul
        (continuous_id.sub continuous_const)).add (continuous_sigGate p.beta_y p.gamma_y))
  have h3 : Continuous (fun V => p.g_sub *
      (sigGateDeriv V p.beta_z p.gamma_z * (V - p.E_sub) + sigGate V p.beta_z p.gamma_z)) :=
    continuous_const.mul
      (((continuous_sigGateDeriv p.beta_z p.gamma_z hp.2.2.2.2.2.2.2.2.2.1).mul
        (continuous_id.sub continuous_const)).add (continuous_sigGate p.beta_z p.gamma_z))
  exact (h1.add h2).add h3

private lemma continuous_rh_H2 (p : MorrisLecar3DParams) (hp : p.IsAdmissible) :
    Continuous (rh_H2 p) := by
  have hgy := hp.2.2.2.2.2.2.2.1
  have hgz := hp.2.2.2.2.2.2.2.2.2.1
  have hty_ne : ∀ V, tauY3D p V ≠ 0 := fun V => ne_of_gt (tauGate_bounds hgy).1
  have htz_ne : ∀ V, tauZ3D p V ≠ 0 := fun V => ne_of_gt (tauGate_bounds hgz).1
  have hry : Continuous (rateY3D p) :=
    continuous_const.div (continuous_tauGate p.beta_y p.gamma_y) hty_ne
  have hrz : Continuous (rateZ3D p) :=
    continuous_const.div (continuous_tauGate p.beta_z p.gamma_z) htz_ne
  have hJ11 : Continuous (jac3D_11 p) := by
    unfold jac3D_11 yInf3D zInf3D
    have hdm : Continuous (fun V => sigGateDeriv V p.beta_m p.gamma_m * (V - p.E_Na)) :=
      (continuous_sigGateDeriv p.beta_m p.gamma_m hp.2.2.2.2.2.1).mul
        (continuous_id.sub continuous_const)
    have hfast : Continuous (fun V => p.g_fast *
        (sigGateDeriv V p.beta_m p.gamma_m * (V - p.E_Na) + sigGate V p.beta_m p.gamma_m)) :=
      continuous_const.mul (hdm.add (continuous_sigGate p.beta_m p.gamma_m))
    have hy : Continuous (fun V => p.g_Kdr * sigGate V p.beta_y p.gamma_y) :=
      continuous_const.mul (continuous_sigGate p.beta_y p.gamma_y)
    have hz : Continuous (fun V => p.g_sub * sigGate V p.beta_z p.gamma_z) :=
      continuous_const.mul (continuous_sigGate p.beta_z p.gamma_z)
    exact ((((continuous_const.add hfast).add hy).add hz).neg).div_const p.C
  have hJ12 : Continuous (jac3D_12 p) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).div_const p.C
  have hJ13 : Continuous (jac3D_13 p) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).div_const p.C
  have hJ21 : Continuous (jac3D_21 p) :=
    hry.mul (continuous_sigGateDeriv p.beta_y p.gamma_y hgy)
  have hJ31 : Continuous (jac3D_31 p) :=
    hrz.mul (continuous_sigGateDeriv p.beta_z p.gamma_z hgz)
  have ha1 : Continuous (rh_a1 p) := (hJ11.neg.add hry).add hrz
  have ha2 : Continuous (rh_a2 p) :=
    (((hJ11.neg.mul (hry.add hrz)).add (hry.mul hrz)).sub (hJ12.mul hJ21)).sub (hJ13.mul hJ31)
  have ha3 : Continuous (rh_a3 p) :=
    ((((hJ11.mul hry).mul hrz).add ((hJ12.mul hJ21).mul hrz)).add ((hJ13.mul hJ31).mul hry)).neg
  exact (ha1.mul ha2).sub ha3

private lemma jacDet3D_eq_formula (p : MorrisLecar3DParams) (hp : p.IsAdmissible) (V : ℝ) :
    jacDet3D p V = -(p.phi_y * p.phi_z / (p.C * tauY3D p V * tauZ3D p V)) * dI_ss3D p V := by
  have hC := hp.1
  have hty := (tauGate_bounds (V := V) (beta := p.beta_y) hp.2.2.2.2.2.2.2.1).1
  have htz := (tauGate_bounds (V := V) (beta := p.beta_z) hp.2.2.2.2.2.2.2.2.2.1).1
  unfold jacDet3D jac3D_11 jac3D_12 jac3D_13 jac3D_21 jac3D_31 rateY3D rateZ3D dI_ss3D
  field_simp [ne_of_gt hC, ne_of_gt hty, ne_of_gt htz]
  ring

private lemma hasDerivAt_I_ss3D (p : MorrisLecar3DParams) (hp : p.IsAdmissible) (V : ℝ) :
    HasDerivAt (I_ss3D p) (dI_ss3D p V) V := by
  have hgm := hp.2.2.2.2.2.1
  have hgy := hp.2.2.2.2.2.2.2.1
  have hgz := hp.2.2.2.2.2.2.2.2.2.1
  have hm_d := (sigGate_core V p.beta_m p.gamma_m hgm).2.2.2.1
  have hy_d := (sigGate_core V p.beta_y p.gamma_y hgy).2.2.2.1
  have hz_d := (sigGate_core V p.beta_z p.gamma_z hgz).2.2.2.1
  have hL : HasDerivAt (fun v => p.g_leak * (v - p.E_leak)) p.g_leak V := by
    simpa using ((hasDerivAt_id V).sub_const p.E_leak).const_mul p.g_leak
  have hF : HasDerivAt (fun v => p.g_fast * sigGate v p.beta_m p.gamma_m * (v - p.E_Na))
      (p.g_fast * (sigGateDeriv V p.beta_m p.gamma_m * (V - p.E_Na) + sigGate V p.beta_m p.gamma_m)) V := by
    have h0 : HasDerivAt (fun v => sigGate v p.beta_m p.gamma_m * (v - p.E_Na))
        (sigGateDeriv V p.beta_m p.gamma_m * (V - p.E_Na) + sigGate V p.beta_m p.gamma_m * 1) V :=
      hm_d.mul ((hasDerivAt_id V).sub_const p.E_Na)
    have h1 := h0.const_mul p.g_fast
    have hfun : (fun v => p.g_fast * (sigGate v p.beta_m p.gamma_m * (v - p.E_Na))) =
        (fun v => p.g_fast * sigGate v p.beta_m p.gamma_m * (v - p.E_Na)) := by funext v; ring
    rw [hfun, mul_one] at h1; exact h1
  have hY : HasDerivAt (fun v => p.g_Kdr * yInf3D p v * (v - p.E_K))
      (p.g_Kdr * (yInfDeriv3D p V * (V - p.E_K) + yInf3D p V)) V := by
    have h0 : HasDerivAt (fun v => sigGate v p.beta_y p.gamma_y * (v - p.E_K))
        (sigGateDeriv V p.beta_y p.gamma_y * (V - p.E_K) + sigGate V p.beta_y p.gamma_y * 1) V :=
      hy_d.mul ((hasDerivAt_id V).sub_const p.E_K)
    have h1 := h0.const_mul p.g_Kdr
    have hfun : (fun v => p.g_Kdr * (sigGate v p.beta_y p.gamma_y * (v - p.E_K))) =
        (fun v => p.g_Kdr * yInf3D p v * (v - p.E_K)) := by funext v; unfold yInf3D; ring
    rw [hfun, mul_one] at h1; exact h1
  have hZ : HasDerivAt (fun v => p.g_sub * zInf3D p v * (v - p.E_sub))
      (p.g_sub * (zInfDeriv3D p V * (V - p.E_sub) + zInf3D p V)) V := by
    have h0 : HasDerivAt (fun v => sigGate v p.beta_z p.gamma_z * (v - p.E_sub))
        (sigGateDeriv V p.beta_z p.gamma_z * (V - p.E_sub) + sigGate V p.beta_z p.gamma_z * 1) V :=
      hz_d.mul ((hasDerivAt_id V).sub_const p.E_sub)
    have h1 := h0.const_mul p.g_sub
    have hfun : (fun v => p.g_sub * (sigGate v p.beta_z p.gamma_z * (v - p.E_sub))) =
        (fun v => p.g_sub * zInf3D p v * (v - p.E_sub)) := by funext v; unfold zInf3D; ring
    rw [hfun, mul_one] at h1; exact h1
  unfold I_ss3D I_ion3D dI_ss3D
  exact ((hL.add hF).add hY).add hZ

private lemma witness3D_class1_snic :
    ∃ V_SN ∈ Set.Ioo (-49 : ℝ) (-46),
      jacDet3D witness3DClass1 V_SN = 0 ∧ 0 < rh_a1 witness3DClass1 V_SN ∧ 0 < rh_a2 witness3DClass1 V_SN := by
  have hp1 : witness3DClass1.IsAdmissible := nonvacuous.2.2.2.2.2.2.1
  have hm49 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg49.1 exp_m_neg49.2
  have hm46 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg46.1 exp_m_neg46.2
  have hy49 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg49.1 exp_w10_neg49.2
  have hy46 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg46.1 exp_w10_neg46.2
  have hz49 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_z_neg49.1 exp_z_neg49.2
  have hz46 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_z_neg46.1 exp_z_neg46.2
  norm_num at hm49 hm46 hy49 hy46 hz49 hz46
  have hd49 : 0 < dI_ss3D witness3DClass1 (-49) := by
    unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D witness3DClass1 mkPublished3D
    dsimp only
    linarith [hm49.1, hm49.2.2.2.1, hy49.1, hy49.2.2.1, hz49.1, hz49.2.2.2.1]
  have hd46 : dI_ss3D witness3DClass1 (-46) < 0 := by
    unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D witness3DClass1 mkPublished3D
    dsimp only
    linarith [hm46.2.1, hm46.2.2.1, hy46.2.1, hy46.2.2.2.1, hz46.2.1, hz46.2.2.1]
  rcases ivt_zero_of_gt_lt (by norm_num : (-49 : ℝ) < -46)
      (continuous_dI_ss3D witness3DClass1 hp1).continuousOn hd49 hd46 with ⟨VSN, hVSN, hd0⟩
  have hdet0 : jacDet3D witness3DClass1 VSN = 0 := by
    rw [jacDet3D_eq_formula witness3DClass1 hp1 VSN, hd0, mul_zero]
  have hV_Icc : VSN ∈ Set.Icc (-49 : ℝ) (-46) := ⟨le_of_lt hVSN.1, le_of_lt hVSN.2⟩
  have hm_ge : sigGate (-49) (-6 / 5) 18 ≤ sigGate VSN (-6 / 5) 18 :=
    sigGate_mono_V (by norm_num) hV_Icc.1
  have hy_ge : sigGate (-49) (-10) 10 ≤ sigGate VSN (-10) 10 :=
    sigGate_mono_V (by norm_num) hV_Icc.1
  have hz_ge : sigGate (-49) (-21) 15 ≤ sigGate VSN (-21) 15 :=
    sigGate_mono_V (by norm_num) hV_Icc.1
  have hdz_le : sigGateDeriv VSN (-21) 15 ≤ sigGateDeriv (-46) (-21) 15 :=
    sigGateDeriv_mono_le_beta (by norm_num) hV_Icc.2 (by norm_num)
  have hdy_pos : 0 < sigGateDeriv VSN (-10) 10 :=
    (sigGate_core VSN (-10) 10 (by norm_num)).2.2.2.2.2
  have hry_ge : (3 : ℝ) / 20 * (tauGate (-46) (-10) 10)⁻¹ ≤ rateY3D witness3DClass1 VSN := by
    unfold rateY3D tauY3D witness3DClass1 mkPublished3D; dsimp only
    rw [div_eq_mul_inv (3 / 20)]
    exact mul_le_mul_of_nonneg_left (inv_tauGate_anti_le_beta (by norm_num) hV_Icc.2 (by norm_num)) (by norm_num)
  have hrz_ge : (1 : ℝ) / 2 * (tauGate (-46) (-21) 15)⁻¹ ≤ rateZ3D witness3DClass1 VSN := by
    unfold rateZ3D tauZ3D witness3DClass1 mkPublished3D; dsimp only
    rw [div_eq_mul_inv (1 / 2)]
    exact mul_le_mul_of_nonneg_left (inv_tauGate_anti_le_beta (by norm_num) hV_Icc.2 (by norm_num)) (by norm_num)
  have hrz_le : rateZ3D witness3DClass1 VSN ≤ (1 : ℝ) / 2 * (tauGate (-49) (-21) 15)⁻¹ := by
    unfold rateZ3D tauZ3D witness3DClass1 mkPublished3D; dsimp only
    rw [div_eq_mul_inv (1 / 2)]
    exact mul_le_mul_of_nonneg_left (inv_tauGate_anti_le_beta (by norm_num) hV_Icc.1 (by linarith [hV_Icc.2])) (by norm_num)
  have hJ11_ub : -jac3D_11 witness3DClass1 VSN > 3 / 10 := by
    unfold jac3D_11 yInf3D zInf3D witness3DClass1 mkPublished3D; dsimp only
    have hfast := fast_deriv_term_lb (beta := -6 / 5) (gamma := 18) (E_Na := 50)
      (by norm_num) hV_Icc (by norm_num) (by norm_num)
    linarith [hm49.1, hm46.2.2.2.1, hy49.1, hz49.1, hm_ge, hy_ge, hz_ge]
  have hry_lb : (45 : ℝ) / 100 < rateY3D witness3DClass1 VSN := by linarith [hry_ge, hy46.2.2.2.2.1]
  have hrz_lb : (68 : ℝ) / 100 < rateZ3D witness3DClass1 VSN := by linarith [hrz_ge, hz46.2.2.2.2.1]
  have hrz_ub : rateZ3D witness3DClass1 VSN < 74 / 100 := by linarith [hrz_le, hz49.2.2.2.2.2]
  have ha1_pos : 0 < rh_a1 witness3DClass1 VSN := by unfold rh_a1; linarith
  have ha2_pos : 0 < rh_a2 witness3DClass1 VSN := by
    unfold rh_a2
    have hJ12J21_neg : jac3D_12 witness3DClass1 VSN * jac3D_21 witness3DClass1 VSN ≤ 0 := by
      unfold jac3D_12 jac3D_21 yInfDeriv3D witness3DClass1 mkPublished3D; dsimp only
      have h12 : -20 * (VSN - -100) / 2 ≤ 0 := by linarith [hV_Icc.1]
      have h21 : 0 ≤ rateY3D witness3DClass1 VSN * sigGateDeriv VSN (-10) 10 :=
        mul_nonneg (by linarith) (le_of_lt hdy_pos)
      exact mul_nonpos_of_nonpos_of_nonneg h12 h21
    have hJ13J31_ub : jac3D_13 witness3DClass1 VSN * jac3D_31 witness3DClass1 VSN < 50 / 100 := by
      have heq : jac3D_13 witness3DClass1 VSN * jac3D_31 witness3DClass1 VSN =
          (-3 * (VSN - 50) / 2) * (rateZ3D witness3DClass1 VSN * sigGateDeriv VSN (-21) 15) := by
        unfold jac3D_13 jac3D_31 zInfDeriv3D; rfl
      rw [heq]
      have h13 : -3 * (VSN - 50) / 2 ≤ 3 * 99 / 2 := by linarith [hV_Icc.1]
      have hdz_ub : sigGateDeriv VSN (-21) 15 < 45 / 10000 := by linarith [hdz_le, hz46.2.2.2.1]
      have hdz_nn : 0 ≤ sigGateDeriv VSN (-21) 15 :=
        le_of_lt (sigGate_core VSN (-21) 15 (by norm_num)).2.2.2.2.2
      have h31 : rateZ3D witness3DClass1 VSN * sigGateDeriv VSN (-21) 15 ≤ (74 / 100) * (45 / 10000) := by
        exact mul_le_mul (le_of_lt hrz_ub) (le_of_lt hdz_ub) hdz_nn (by norm_num)
      have hprod : (-3 * (VSN - 50) / 2) * (rateZ3D witness3DClass1 VSN * sigGateDeriv VSN (-21) 15) ≤
          (3 * 99 / 2) * ((74 / 100) * (45 / 10000)) :=
        mul_le_mul h13 h31 (mul_nonneg (by linarith) hdz_nn) (by norm_num)
      linarith
    have hp1 : (3 / 10 : ℝ) * (45 / 100 + 68 / 100) ≤
        (-jac3D_11 witness3DClass1 VSN) * (rateY3D witness3DClass1 VSN + rateZ3D witness3DClass1 VSN) :=
      mul_le_mul (le_of_lt hJ11_ub) (by linarith) (by norm_num) (by linarith)
    have hp2 : (45 / 100 : ℝ) * (68 / 100) ≤
        rateY3D witness3DClass1 VSN * rateZ3D witness3DClass1 VSN :=
      mul_le_mul (le_of_lt hry_lb) (le_of_lt hrz_lb) (by norm_num) (by linarith)
    linarith
  exact ⟨VSN, hVSN, hdet0, ha1_pos, ha2_pos⟩

private lemma witness3D_class2_H2_neg39 : 0 < rh_H2 witness3DClass2 (-39) := by
  have hp2 : witness3DClass2.IsAdmissible := nonvacuous.2.2.2.2.2.2.2.1
  have hm39 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg39.1 exp_m_neg39.2
  have hy39 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg39.1 exp_w10_neg39.2
  have hz39 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_z_neg39.1 exp_z_neg39.2
  norm_num at hm39 hy39 hz39
  unfold rh_H2 rh_a1 rh_a2 rh_a3
  rw [jacDet3D_eq_formula witness3DClass2 hp2 (-39)]
  have hJ11_hi : jac3D_11 witness3DClass2 (-39) < 185 / 1000 := by
    unfold jac3D_11 yInf3D zInf3D witness3DClass2 mkPublished3D; dsimp only
    linarith [hm39.1, hm39.2.2.2.1, hy39.1, hz39.1]
  have hry_lo : (336 : ℝ) / 1000 < rateY3D witness3DClass2 (-39) := by
    unfold rateY3D tauY3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hy39.2.2.2.2.1]
  have hry_hi : rateY3D witness3DClass2 (-39) < 338 / 1000 := by
    unfold rateY3D tauY3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hy39.2.2.2.2.2]
  have hrz_lo : (177 : ℝ) / 1000 < rateZ3D witness3DClass2 (-39) := by
    unfold rateZ3D tauZ3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hz39.2.2.2.2.1]
  have hrz_hi : rateZ3D witness3DClass2 (-39) < 1785 / 10000 := by
    unfold rateZ3D tauZ3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hz39.2.2.2.2.2]
  have hJ12J21_hi : -jac3D_12 witness3DClass2 (-39) * jac3D_21 witness3DClass2 (-39) > 122 / 1000 := by
    have heq : -jac3D_12 witness3DClass2 (-39) * jac3D_21 witness3DClass2 (-39) =
        610 * (rateY3D witness3DClass2 (-39) * sigGateDeriv (-39) (-10) 10) := by
      have h12 : jac3D_12 witness3DClass2 (-39) = -610 := by
        unfold jac3D_12 witness3DClass2 mkPublished3D; norm_num
      have h21 : jac3D_21 witness3DClass2 (-39) = rateY3D witness3DClass2 (-39) * sigGateDeriv (-39) (-10) 10 := rfl
      rw [h12, h21]; ring
    rw [heq]
    have hdy : (60 : ℝ) / 100000 < sigGateDeriv (-39) (-10) 10 := by linarith [hy39.2.2.1]
    have hp : (336 / 1000 : ℝ) * (60 / 100000) ≤ rateY3D witness3DClass2 (-39) * sigGateDeriv (-39) (-10) 10 :=
      mul_le_mul (le_of_lt hry_lo) (le_of_lt hdy) (by norm_num) (by linarith)
    linarith
  have hJ13J31_hi : -jac3D_13 witness3DClass2 (-39) * jac3D_31 witness3DClass2 (-39) > 108 / 1000 := by
    have heq : -jac3D_13 witness3DClass2 (-39) * jac3D_31 witness3DClass2 (-39) =
        61 * (rateZ3D witness3DClass2 (-39) * sigGateDeriv (-39) (-21) 15) := by
      have h13 : jac3D_13 witness3DClass2 (-39) = -61 := by
        unfold jac3D_13 witness3DClass2 mkPublished3D; norm_num
      have h31 : jac3D_31 witness3DClass2 (-39) = rateZ3D witness3DClass2 (-39) * sigGateDeriv (-39) (-21) 15 := rfl
      rw [h13, h31]; ring
    rw [heq]
    have hdz : (101 : ℝ) / 10000 < sigGateDeriv (-39) (-21) 15 := by linarith [hz39.2.2.1]
    have hp : (177 / 1000 : ℝ) * (101 / 10000) ≤ rateZ3D witness3DClass2 (-39) * sigGateDeriv (-39) (-21) 15 :=
      mul_le_mul (le_of_lt hrz_lo) (le_of_lt hdz) (by norm_num) (by linarith)
    linarith
  have ha1_lo : (325 : ℝ) / 1000 < -jac3D_11 witness3DClass2 (-39) +
      rateY3D witness3DClass2 (-39) + rateZ3D witness3DClass2 (-39) := by linarith
  have hp_ryz : (336 / 1000 : ℝ) * (177 / 1000) ≤ rateY3D witness3DClass2 (-39) * rateZ3D witness3DClass2 (-39) :=
    mul_le_mul (le_of_lt hry_lo) (le_of_lt hrz_lo) (by norm_num) (by linarith)
  have hp_j11 : (-185 / 1000 : ℝ) * (338 / 1000 + 1785 / 10000) ≤
      (-jac3D_11 witness3DClass2 (-39)) * (rateY3D witness3DClass2 (-39) + rateZ3D witness3DClass2 (-39)) := by
    by_cases hj : jac3D_11 witness3DClass2 (-39) ≤ 0
    · exact le_trans (by norm_num) (mul_nonneg (by linarith) (by linarith))
    · have h1 := mul_le_mul (le_of_lt hJ11_hi) (by linarith : rateY3D witness3DClass2 (-39) + rateZ3D witness3DClass2 (-39) ≤ 338 / 1000 + 1785 / 10000) (by linarith) (by norm_num)
      linarith
  have ha2_lo : (19 : ℝ) / 100 < (-jac3D_11 witness3DClass2 (-39)) *
      (rateY3D witness3DClass2 (-39) + rateZ3D witness3DClass2 (-39)) +
      rateY3D witness3DClass2 (-39) * rateZ3D witness3DClass2 (-39) -
      jac3D_12 witness3DClass2 (-39) * jac3D_21 witness3DClass2 (-39) -
      jac3D_13 witness3DClass2 (-39) * jac3D_31 witness3DClass2 (-39) := by linarith
  have hdIss_hi : dI_ss3D witness3DClass2 (-39) < 165 / 100 := by
    unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D witness3DClass2 mkPublished3D; dsimp only
    linarith [hm39.2.1, hm39.2.2.1, hy39.2.1, hy39.2.2.2.1, hz39.2.1, hz39.2.2.2.1]
  have hdIss_nn : 0 < dI_ss3D witness3DClass2 (-39) := by
    unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D witness3DClass2 mkPublished3D; dsimp only
    linarith [hm39.1, hm39.2.2.2.1, hy39.1, hy39.2.2.1, hz39.1, hz39.2.2.1]
  have ha3_hi : -(-(witness3DClass2.phi_y * witness3DClass2.phi_z /
      (witness3DClass2.C * tauY3D witness3DClass2 (-39) * tauZ3D witness3DClass2 (-39))) *
      dI_ss3D witness3DClass2 (-39)) < 51 / 1000 := by
    have hrew : witness3DClass2.phi_y * witness3DClass2.phi_z /
        (witness3DClass2.C * tauY3D witness3DClass2 (-39) * tauZ3D witness3DClass2 (-39)) =
        rateY3D witness3DClass2 (-39) * rateZ3D witness3DClass2 (-39) / 2 := by
      unfold rateY3D rateZ3D witness3DClass2 mkPublished3D; dsimp only; ring
    rw [neg_mul, neg_neg, hrew]
    have hprod1 : rateY3D witness3DClass2 (-39) * rateZ3D witness3DClass2 (-39) ≤ (338 / 1000) * (1785 / 10000) :=
      mul_le_mul (le_of_lt hry_hi) (le_of_lt hrz_hi) (by linarith) (by norm_num)
    have hprod2 : (rateY3D witness3DClass2 (-39) * rateZ3D witness3DClass2 (-39) / 2) * dI_ss3D witness3DClass2 (-39) ≤
        ((338 / 1000) * (1785 / 10000) / 2) * (165 / 100) :=
      mul_le_mul (by linarith) (le_of_lt hdIss_hi) (le_of_lt hdIss_nn) (by norm_num)
    linarith
  have ha1a2 : (325 / 1000 : ℝ) * (19 / 100) ≤
      (-jac3D_11 witness3DClass2 (-39) + rateY3D witness3DClass2 (-39) + rateZ3D witness3DClass2 (-39)) *
      ((-jac3D_11 witness3DClass2 (-39)) * (rateY3D witness3DClass2 (-39) + rateZ3D witness3DClass2 (-39)) +
        rateY3D witness3DClass2 (-39) * rateZ3D witness3DClass2 (-39) -
        jac3D_12 witness3DClass2 (-39) * jac3D_21 witness3DClass2 (-39) -
        jac3D_13 witness3DClass2 (-39) * jac3D_31 witness3DClass2 (-39)) :=
    mul_le_mul (le_of_lt ha1_lo) (le_of_lt ha2_lo) (by norm_num) (by linarith)
  linarith

private lemma witness3D_class2_H2_neg38 : rh_H2 witness3DClass2 (-38) < 0 := by
  have hp2 : witness3DClass2.IsAdmissible := nonvacuous.2.2.2.2.2.2.2.1
  have hm38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg38.1 exp_m_neg38.2
  have hy38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg38.1 exp_w10_neg38.2
  have hz38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_z_neg38.1 exp_z_neg38.2
  norm_num at hm38 hy38 hz38
  unfold rh_H2 rh_a1 rh_a2 rh_a3
  rw [jacDet3D_eq_formula witness3DClass2 hp2 (-38)]
  have hJ11_lo : (285 : ℝ) / 1000 < jac3D_11 witness3DClass2 (-38) := by
    unfold jac3D_11 yInf3D zInf3D witness3DClass2 mkPublished3D; dsimp only
    linarith [hm38.2.1, hm38.2.2.1, hy38.2.1, hz38.2.1]
  have hry_lo : (321 : ℝ) / 1000 < rateY3D witness3DClass2 (-38) := by
    unfold rateY3D tauY3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hy38.2.2.2.2.1]
  have hry_hi : rateY3D witness3DClass2 (-38) < 323 / 1000 := by
    unfold rateY3D tauY3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hy38.2.2.2.2.2]
  have hrz_lo : (174 : ℝ) / 1000 < rateZ3D witness3DClass2 (-38) := by
    unfold rateZ3D tauZ3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hz38.2.2.2.2.1]
  have hrz_hi : rateZ3D witness3DClass2 (-38) < 176 / 1000 := by
    unfold rateZ3D tauZ3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hz38.2.2.2.2.2]
  have hJ12J21_lo : -jac3D_12 witness3DClass2 (-38) * jac3D_21 witness3DClass2 (-38) < 15 / 100 := by
    have heq : -jac3D_12 witness3DClass2 (-38) * jac3D_21 witness3DClass2 (-38) =
        620 * (rateY3D witness3DClass2 (-38) * sigGateDeriv (-38) (-10) 10) := by
      have h12 : jac3D_12 witness3DClass2 (-38) = -620 := by
        unfold jac3D_12 witness3DClass2 mkPublished3D; norm_num
      have h21 : jac3D_21 witness3DClass2 (-38) = rateY3D witness3DClass2 (-38) * sigGateDeriv (-38) (-10) 10 := rfl
      rw [h12, h21]; ring
    rw [heq]
    have hdy : sigGateDeriv (-38) (-10) 10 < 74 / 100000 := by linarith [hy38.2.2.2.1]
    have hdy_nn : 0 ≤ sigGateDeriv (-38) (-10) 10 := le_of_lt (sigGate_core (-38) (-10) 10 (by norm_num)).2.2.2.2.2
    have hp : rateY3D witness3DClass2 (-38) * sigGateDeriv (-38) (-10) 10 ≤ (323 / 1000) * (74 / 100000) :=
      mul_le_mul (le_of_lt hry_hi) (le_of_lt hdy) hdy_nn (by norm_num)
    linarith
  have hJ13J31_lo : -jac3D_13 witness3DClass2 (-38) * jac3D_31 witness3DClass2 (-38) < 126 / 1000 := by
    have heq : -jac3D_13 witness3DClass2 (-38) * jac3D_31 witness3DClass2 (-38) =
        62 * (rateZ3D witness3DClass2 (-38) * sigGateDeriv (-38) (-21) 15) := by
      have h13 : jac3D_13 witness3DClass2 (-38) = -62 := by
        unfold jac3D_13 witness3DClass2 mkPublished3D; norm_num
      have h31 : jac3D_31 witness3DClass2 (-38) = rateZ3D witness3DClass2 (-38) * sigGateDeriv (-38) (-21) 15 := rfl
      rw [h13, h31]; ring
    rw [heq]
    have hdz : sigGateDeriv (-38) (-21) 15 < 115 / 10000 := by linarith [hz38.2.2.2.1]
    have hdz_nn : 0 ≤ sigGateDeriv (-38) (-21) 15 := le_of_lt (sigGate_core (-38) (-21) 15 (by norm_num)).2.2.2.2.2
    have hp : rateZ3D witness3DClass2 (-38) * sigGateDeriv (-38) (-21) 15 ≤ (176 / 1000) * (115 / 10000) :=
      mul_le_mul (le_of_lt hrz_hi) (le_of_lt hdz) hdz_nn (by norm_num)
    linarith
  have ha1_hi : -jac3D_11 witness3DClass2 (-38) +
      rateY3D witness3DClass2 (-38) + rateZ3D witness3DClass2 (-38) < 215 / 1000 := by linarith
  have ha1_nn : 0 ≤ -jac3D_11 witness3DClass2 (-38) +
      rateY3D witness3DClass2 (-38) + rateZ3D witness3DClass2 (-38) := by
    have hJ11_hi : jac3D_11 witness3DClass2 (-38) < 305 / 1000 := by
      unfold jac3D_11 yInf3D zInf3D witness3DClass2 mkPublished3D; dsimp only
      linarith [hm38.1, hm38.2.2.2.1, hy38.1, hz38.1]
    linarith
  have hp_j11 : (285 / 1000 : ℝ) * (321 / 1000 + 174 / 1000) ≤
      jac3D_11 witness3DClass2 (-38) * (rateY3D witness3DClass2 (-38) + rateZ3D witness3DClass2 (-38)) :=
    mul_le_mul (le_of_lt hJ11_lo) (by linarith) (by norm_num) (by linarith)
  have hp_ryz : rateY3D witness3DClass2 (-38) * rateZ3D witness3DClass2 (-38) ≤ (323 / 1000) * (176 / 1000) :=
    mul_le_mul (le_of_lt hry_hi) (le_of_lt hrz_hi) (by linarith) (by norm_num)
  have ha2_hi : (-jac3D_11 witness3DClass2 (-38)) *
      (rateY3D witness3DClass2 (-38) + rateZ3D witness3DClass2 (-38)) +
      rateY3D witness3DClass2 (-38) * rateZ3D witness3DClass2 (-38) -
      jac3D_12 witness3DClass2 (-38) * jac3D_21 witness3DClass2 (-38) -
      jac3D_13 witness3DClass2 (-38) * jac3D_31 witness3DClass2 (-38) < 195 / 1000 := by linarith
  have hdIss_lo : (17 : ℝ) / 10 < dI_ss3D witness3DClass2 (-38) := by
    unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D witness3DClass2 mkPublished3D; dsimp only
    linarith [hm38.1, hm38.2.2.2.1, hy38.1, hy38.2.2.1, hz38.1, hz38.2.2.1]
  have ha3_lo : (47 : ℝ) / 1000 < -(-(witness3DClass2.phi_y * witness3DClass2.phi_z /
      (witness3DClass2.C * tauY3D witness3DClass2 (-38) * tauZ3D witness3DClass2 (-38))) *
      dI_ss3D witness3DClass2 (-38)) := by
    have hrew : witness3DClass2.phi_y * witness3DClass2.phi_z /
        (witness3DClass2.C * tauY3D witness3DClass2 (-38) * tauZ3D witness3DClass2 (-38)) =
        rateY3D witness3DClass2 (-38) * rateZ3D witness3DClass2 (-38) / 2 := by
      unfold rateY3D rateZ3D witness3DClass2 mkPublished3D; dsimp only; ring
    rw [neg_mul, neg_neg, hrew]
    have hprod1 : (321 / 1000 : ℝ) * (174 / 1000) ≤ rateY3D witness3DClass2 (-38) * rateZ3D witness3DClass2 (-38) :=
      mul_le_mul (le_of_lt hry_lo) (le_of_lt hrz_lo) (by norm_num) (by linarith)
    have hprod2 : ((321 / 1000 : ℝ) * (174 / 1000) / 2) * (17 / 10) ≤
        (rateY3D witness3DClass2 (-38) * rateZ3D witness3DClass2 (-38) / 2) * dI_ss3D witness3DClass2 (-38) :=
      mul_le_mul (by linarith) (le_of_lt hdIss_lo) (by norm_num) (by linarith)
    linarith
  have ha1a2 : (-jac3D_11 witness3DClass2 (-38) + rateY3D witness3DClass2 (-38) + rateZ3D witness3DClass2 (-38)) *
      ((-jac3D_11 witness3DClass2 (-38)) * (rateY3D witness3DClass2 (-38) + rateZ3D witness3DClass2 (-38)) +
        rateY3D witness3DClass2 (-38) * rateZ3D witness3DClass2 (-38) -
        jac3D_12 witness3DClass2 (-38) * jac3D_21 witness3DClass2 (-38) -
        jac3D_13 witness3DClass2 (-38) * jac3D_31 witness3DClass2 (-38)) ≤ (215 / 1000) * (195 / 1000) := by
    by_cases hneg : (-jac3D_11 witness3DClass2 (-38)) * (rateY3D witness3DClass2 (-38) + rateZ3D witness3DClass2 (-38)) +
        rateY3D witness3DClass2 (-38) * rateZ3D witness3DClass2 (-38) -
        jac3D_12 witness3DClass2 (-38) * jac3D_21 witness3DClass2 (-38) -
        jac3D_13 witness3DClass2 (-38) * jac3D_31 witness3DClass2 (-38) ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha1_nn hneg) (by norm_num)
    · exact mul_le_mul (le_of_lt ha1_hi) (le_of_lt ha2_hi) (le_of_not_ge hneg) (by norm_num)
  linarith

private lemma witness3D_class2_hopf :
    ∃ V_H ∈ Set.Ioo (-39 : ℝ) (-38),
      rh_H2 witness3DClass2 V_H = 0 ∧ 0 < rh_a1 witness3DClass2 V_H ∧
      0 < rh_a2 witness3DClass2 V_H ∧ 0 < rh_a3 witness3DClass2 V_H := by
  have hp2 : witness3DClass2.IsAdmissible := nonvacuous.2.2.2.2.2.2.2.1
  have hm39 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg39.1 exp_m_neg39.2
  have hm38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg38.1 exp_m_neg38.2
  have hy39 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg39.1 exp_w10_neg39.2
  have hy38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg38.1 exp_w10_neg38.2
  have hz39 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_z_neg39.1 exp_z_neg39.2
  have hz38 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_z_neg38.1 exp_z_neg38.2
  norm_num at hm39 hm38 hy39 hy38 hz39 hz38
  rcases ivt_zero_of_gt_lt (by norm_num : (-39 : ℝ) < -38)
      (continuous_rh_H2 witness3DClass2 hp2).continuousOn
      witness3D_class2_H2_neg39 witness3D_class2_H2_neg38 with ⟨VH, hVH, hH20⟩
  have hV_Icc : VH ∈ Set.Icc (-39 : ℝ) (-38) := ⟨le_of_lt hVH.1, le_of_lt hVH.2⟩
  have hm_ge := sigGate_mono_V (beta := -6 / 5) (gamma := 18) (by norm_num) hV_Icc.1
  have hy_ge := sigGate_mono_V (beta := -10) (gamma := 10) (by norm_num) hV_Icc.1
  have hdy_ge := sigGateDeriv_mono_le_beta (beta := -10) (gamma := 10) (by norm_num) hV_Icc.1 (by linarith [hV_Icc.2])
  have hdy_pos := (sigGate_core (-39) (-10) 10 (by norm_num)).2.2.2.2.2
  have hz_ge := sigGate_mono_V (beta := -21) (gamma := 15) (by norm_num) hV_Icc.1
  have hdz_ge := sigGateDeriv_mono_le_beta (beta := -21) (gamma := 15) (by norm_num) hV_Icc.1 (by linarith [hV_Icc.2])
  have hdz_pos := (sigGate_core (-39) (-21) 15 (by norm_num)).2.2.2.2.2
  have hfast_lb := fast_deriv_term_lb (beta := -6 / 5) (gamma := 18) (E_Na := 50)
    (by norm_num) hV_Icc (by norm_num) (by norm_num)
  have hJ11_ub : jac3D_11 witness3DClass2 VH < 35 / 100 := by
    unfold jac3D_11 yInf3D zInf3D witness3DClass2 mkPublished3D; dsimp only
    linarith [hm39.1, hm38.2.2.2.1, hy39.1, hz39.1, hm_ge, hy_ge, hz_ge]
  have hry_lo : (32 : ℝ) / 100 < rateY3D witness3DClass2 VH := by
    unfold rateY3D tauY3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    have h1 := inv_tauGate_anti_le_beta (beta := -10) (gamma := 10) (by norm_num) hV_Icc.2 (by norm_num)
    linarith [hy38.2.2.2.2.1]
  have hry_hi : rateY3D witness3DClass2 VH < 34 / 100 := by
    unfold rateY3D tauY3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    have h1 := inv_tauGate_anti_le_beta (beta := -10) (gamma := 10) (by norm_num) hV_Icc.1 (by linarith [hV_Icc.2])
    linarith [hy39.2.2.2.2.2]
  have hrz_lo : (17 : ℝ) / 100 < rateZ3D witness3DClass2 VH := by
    unfold rateZ3D tauZ3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    have h1 := inv_tauGate_anti_le_beta (beta := -21) (gamma := 15) (by norm_num) hV_Icc.2 (by norm_num)
    linarith [hz38.2.2.2.2.1]
  have hrz_hi : rateZ3D witness3DClass2 VH < 18 / 100 := by
    unfold rateZ3D tauZ3D witness3DClass2 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    have h1 := inv_tauGate_anti_le_beta (beta := -21) (gamma := 15) (by norm_num) hV_Icc.1 (by linarith [hV_Icc.2])
    linarith [hz39.2.2.2.2.2]
  have ha1_pos : 0 < rh_a1 witness3DClass2 VH := by unfold rh_a1; linarith
  have ha2_pos : 0 < rh_a2 witness3DClass2 VH := by
    unfold rh_a2
    have h12 : -jac3D_12 witness3DClass2 VH * jac3D_21 witness3DClass2 VH > 11 / 100 := by
      have heq : -jac3D_12 witness3DClass2 VH * jac3D_21 witness3DClass2 VH =
          (10 * (VH + 100)) * (rateY3D witness3DClass2 VH * sigGateDeriv VH (-10) 10) := by
        have h12' : jac3D_12 witness3DClass2 VH = -20 * (VH - -100) / 2 := rfl
        have h21' : jac3D_21 witness3DClass2 VH = rateY3D witness3DClass2 VH * sigGateDeriv VH (-10) 10 := rfl
        rw [h12', h21']; ring
      rw [heq]
      have hdy : (58 : ℝ) / 100000 < sigGateDeriv VH (-10) 10 := by linarith [hdy_ge, hy39.2.2.1]
      have h21 : (32 / 100 : ℝ) * (58 / 100000) ≤ rateY3D witness3DClass2 VH * sigGateDeriv VH (-10) 10 :=
        mul_le_mul (le_of_lt hry_lo) (le_of_lt hdy) (by norm_num) (by linarith)
      have hmul : (610 : ℝ) * ((32 / 100) * (58 / 100000)) ≤
          (10 * (VH + 100)) * (rateY3D witness3DClass2 VH * sigGateDeriv VH (-10) 10) :=
        mul_le_mul (by linarith [hV_Icc.1]) h21 (by norm_num) (by linarith [hV_Icc.1])
      linarith
    have h13 : -jac3D_13 witness3DClass2 VH * jac3D_31 witness3DClass2 VH > 10 / 100 := by
      have heq : -jac3D_13 witness3DClass2 VH * jac3D_31 witness3DClass2 VH =
          (VH + 100) * (rateZ3D witness3DClass2 VH * sigGateDeriv VH (-21) 15) := by
        have h13' : jac3D_13 witness3DClass2 VH = -2 * (VH - -100) / 2 := rfl
        have h31' : jac3D_31 witness3DClass2 VH = rateZ3D witness3DClass2 VH * sigGateDeriv VH (-21) 15 := rfl
        rw [h13', h31']; ring
      rw [heq]
      have hdz : (98 : ℝ) / 10000 < sigGateDeriv VH (-21) 15 := by linarith [hdz_ge, hz39.2.2.1]
      have h31 : (17 / 100 : ℝ) * (98 / 10000) ≤ rateZ3D witness3DClass2 VH * sigGateDeriv VH (-21) 15 :=
        mul_le_mul (le_of_lt hrz_lo) (le_of_lt hdz) (by norm_num) (by linarith)
      have hmul : (61 : ℝ) * ((17 / 100) * (98 / 10000)) ≤
          (VH + 100) * (rateZ3D witness3DClass2 VH * sigGateDeriv VH (-21) 15) :=
        mul_le_mul (by linarith [hV_Icc.1]) h31 (by norm_num) (by linarith [hV_Icc.1])
      linarith
    have hp_ryz : (32 / 100 : ℝ) * (17 / 100) ≤ rateY3D witness3DClass2 VH * rateZ3D witness3DClass2 VH :=
      mul_le_mul (le_of_lt hry_lo) (le_of_lt hrz_lo) (by norm_num) (by linarith)
    have hp_j11 : (-35 / 100 : ℝ) * (34 / 100 + 18 / 100) ≤
        (-jac3D_11 witness3DClass2 VH) * (rateY3D witness3DClass2 VH + rateZ3D witness3DClass2 VH) := by
      by_cases hj : jac3D_11 witness3DClass2 VH ≤ 0
      · exact le_trans (by norm_num) (mul_nonneg (by linarith) (by linarith))
      · have h1 := mul_le_mul (le_of_lt hJ11_ub) (by linarith : rateY3D witness3DClass2 VH + rateZ3D witness3DClass2 VH ≤ 34 / 100 + 18 / 100) (by linarith) (by norm_num)
        linarith
    linarith
  have ha3_pos : 0 < rh_a3 witness3DClass2 VH := by
    unfold rh_a3
    rw [jacDet3D_eq_formula witness3DClass2 hp2 VH, neg_mul, neg_neg]
    have hdIss_pos : 0 < dI_ss3D witness3DClass2 VH := by
      unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D witness3DClass2 mkPublished3D; dsimp only
      have hyt : sigGateDeriv (-39) (-10) 10 * (-39 - -100) ≤ sigGateDeriv VH (-10) 10 * (VH - -100) :=
        mul_le_mul hdy_ge (by linarith [hV_Icc.1]) (by norm_num) (le_of_lt (lt_of_lt_of_le hdy_pos hdy_ge))
      have hzt : sigGateDeriv (-39) (-21) 15 * (-39 - -100) ≤ sigGateDeriv VH (-21) 15 * (VH - -100) :=
        mul_le_mul hdz_ge (by linarith [hV_Icc.1]) (by norm_num) (le_of_lt (lt_of_lt_of_le hdz_pos hdz_ge))
      linarith [hm39.1, hm38.2.2.2.1, hy39.1, hy39.2.2.1, hz39.1, hz39.2.2.1, hm_ge, hy_ge, hz_ge]
    have hfac : 0 < witness3DClass2.phi_y * witness3DClass2.phi_z /
        (witness3DClass2.C * tauY3D witness3DClass2 VH * tauZ3D witness3DClass2 VH) := by
      rcases hp2 with ⟨hC, _, _, _, _, _, hpy, hgy, hpz, hgz, _, _⟩
      exact div_pos (mul_pos hpy hpz)
        (mul_pos (mul_pos hC (tauGate_bounds hgy).1) (tauGate_bounds hgz).1)
    exact mul_pos hfac hdIss_pos
  exact ⟨VH, hVH, hH20, ha1_pos, ha2_pos, ha3_pos⟩

private lemma witness3D_class3_H2_neg37 : 0 < rh_H2 witness3DClass3 (-37) := by
  have hp3 : witness3DClass3.IsAdmissible := nonvacuous.2.2.2.2.2.2.2.2.1
  have hm37 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg37.1 exp_m_neg37.2
  have hy37 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg37.1 exp_w10_neg37.2
  have hz37 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_z_neg37.1 exp_z_neg37.2
  norm_num at hm37 hy37 hz37
  unfold rh_H2 rh_a1 rh_a2 rh_a3
  rw [jacDet3D_eq_formula witness3DClass3 hp3 (-37)]
  have hJ11_hi : jac3D_11 witness3DClass3 (-37) < 15 / 100 := by
    unfold jac3D_11 yInf3D zInf3D witness3DClass3 mkPublished3D; dsimp only
    linarith [hm37.1, hm37.2.2.2.1, hy37.1, hz37.1]
  have hry_lo : (307 : ℝ) / 1000 < rateY3D witness3DClass3 (-37) := by
    unfold rateY3D tauY3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hy37.2.2.2.2.1]
  have hry_hi : rateY3D witness3DClass3 (-37) < 31 / 100 := by
    unfold rateY3D tauY3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hy37.2.2.2.2.2]
  have hrz_lo : (171 : ℝ) / 1000 < rateZ3D witness3DClass3 (-37) := by
    unfold rateZ3D tauZ3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hz37.2.2.2.2.1]
  have hrz_hi : rateZ3D witness3DClass3 (-37) < 173 / 1000 := by
    unfold rateZ3D tauZ3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hz37.2.2.2.2.2]
  have hJ12J21 : -jac3D_12 witness3DClass3 (-37) * jac3D_21 witness3DClass3 (-37) > 17 / 100 := by
    have heq : -jac3D_12 witness3DClass3 (-37) * jac3D_21 witness3DClass3 (-37) =
        630 * (rateY3D witness3DClass3 (-37) * sigGateDeriv (-37) (-10) 10) := by
      have h12 : jac3D_12 witness3DClass3 (-37) = -630 := by
        unfold jac3D_12 witness3DClass3 mkPublished3D; norm_num
      have h21 : jac3D_21 witness3DClass3 (-37) = rateY3D witness3DClass3 (-37) * sigGateDeriv (-37) (-10) 10 := rfl
      rw [h12, h21]; ring
    rw [heq]
    have hdy : (89 : ℝ) / 100000 < sigGateDeriv (-37) (-10) 10 := by linarith [hy37.2.2.1]
    have hp : (307 / 1000 : ℝ) * (89 / 100000) ≤ rateY3D witness3DClass3 (-37) * sigGateDeriv (-37) (-10) 10 :=
      mul_le_mul (le_of_lt hry_lo) (le_of_lt hdy) (by norm_num) (by linarith)
    linarith
  have hJ13J31 : -jac3D_13 witness3DClass3 (-37) * jac3D_31 witness3DClass3 (-37) > 47 / 100 := by
    have heq : -jac3D_13 witness3DClass3 (-37) * jac3D_31 witness3DClass3 (-37) =
        (441 / 2) * (rateZ3D witness3DClass3 (-37) * sigGateDeriv (-37) (-21) 15) := by
      have h13 : jac3D_13 witness3DClass3 (-37) = -441 / 2 := by
        unfold jac3D_13 witness3DClass3 mkPublished3D; norm_num
      have h31 : jac3D_31 witness3DClass3 (-37) = rateZ3D witness3DClass3 (-37) * sigGateDeriv (-37) (-21) 15 := rfl
      rw [h13, h31]; ring
    rw [heq]
    have hdz : (126 : ℝ) / 10000 < sigGateDeriv (-37) (-21) 15 := by linarith [hz37.2.2.1]
    have hp : (171 / 1000 : ℝ) * (126 / 10000) ≤ rateZ3D witness3DClass3 (-37) * sigGateDeriv (-37) (-21) 15 :=
      mul_le_mul (le_of_lt hrz_lo) (le_of_lt hdz) (by norm_num) (by linarith)
    linarith
  have ha1_lo : (325 : ℝ) / 1000 < -jac3D_11 witness3DClass3 (-37) +
      rateY3D witness3DClass3 (-37) + rateZ3D witness3DClass3 (-37) := by linarith
  have hp_ryz : (307 / 1000 : ℝ) * (171 / 1000) ≤ rateY3D witness3DClass3 (-37) * rateZ3D witness3DClass3 (-37) :=
    mul_le_mul (le_of_lt hry_lo) (le_of_lt hrz_lo) (by norm_num) (by linarith)
  have hp_j11 : (-15 / 100 : ℝ) * (31 / 100 + 173 / 1000) ≤
      (-jac3D_11 witness3DClass3 (-37)) * (rateY3D witness3DClass3 (-37) + rateZ3D witness3DClass3 (-37)) := by
    by_cases hj : jac3D_11 witness3DClass3 (-37) ≤ 0
    · exact le_trans (by norm_num) (mul_nonneg (by linarith) (by linarith))
    · have h1 := mul_le_mul (le_of_lt hJ11_hi) (by linarith : rateY3D witness3DClass3 (-37) + rateZ3D witness3DClass3 (-37) ≤ 31 / 100 + 173 / 1000) (by linarith) (by norm_num)
      linarith
  have ha2_lo : (60 : ℝ) / 100 < (-jac3D_11 witness3DClass3 (-37)) *
      (rateY3D witness3DClass3 (-37) + rateZ3D witness3DClass3 (-37)) +
      rateY3D witness3DClass3 (-37) * rateZ3D witness3DClass3 (-37) -
      jac3D_12 witness3DClass3 (-37) * jac3D_21 witness3DClass3 (-37) -
      jac3D_13 witness3DClass3 (-37) * jac3D_31 witness3DClass3 (-37) := by linarith
  have hdIss_hi : dI_ss3D witness3DClass3 (-37) < 65 / 10 := by
    unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D witness3DClass3 mkPublished3D; dsimp only
    linarith [hm37.2.1, hm37.2.2.1, hy37.2.1, hy37.2.2.2.1, hz37.2.1, hz37.2.2.2.1]
  have hdIss_nn : 0 < dI_ss3D witness3DClass3 (-37) := by
    unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D witness3DClass3 mkPublished3D; dsimp only
    linarith [hm37.1, hm37.2.2.2.1, hy37.1, hy37.2.2.1, hz37.1, hz37.2.2.1]
  have ha3_hi : -(-(witness3DClass3.phi_y * witness3DClass3.phi_z /
      (witness3DClass3.C * tauY3D witness3DClass3 (-37) * tauZ3D witness3DClass3 (-37))) *
      dI_ss3D witness3DClass3 (-37)) < 175 / 1000 := by
    have hrew : witness3DClass3.phi_y * witness3DClass3.phi_z /
        (witness3DClass3.C * tauY3D witness3DClass3 (-37) * tauZ3D witness3DClass3 (-37)) =
        rateY3D witness3DClass3 (-37) * rateZ3D witness3DClass3 (-37) / 2 := by
      unfold rateY3D rateZ3D witness3DClass3 mkPublished3D; dsimp only; ring
    rw [neg_mul, neg_neg, hrew]
    have hprod1 : rateY3D witness3DClass3 (-37) * rateZ3D witness3DClass3 (-37) ≤ (31 / 100) * (173 / 1000) :=
      mul_le_mul (le_of_lt hry_hi) (le_of_lt hrz_hi) (by linarith) (by norm_num)
    have hprod2 : (rateY3D witness3DClass3 (-37) * rateZ3D witness3DClass3 (-37) / 2) * dI_ss3D witness3DClass3 (-37) ≤
        ((31 / 100) * (173 / 1000) / 2) * (65 / 10) :=
      mul_le_mul (by linarith) (le_of_lt hdIss_hi) (le_of_lt hdIss_nn) (by norm_num)
    linarith
  have ha1a2 : (325 / 1000 : ℝ) * (60 / 100) ≤
      (-jac3D_11 witness3DClass3 (-37) + rateY3D witness3DClass3 (-37) + rateZ3D witness3DClass3 (-37)) *
      ((-jac3D_11 witness3DClass3 (-37)) * (rateY3D witness3DClass3 (-37) + rateZ3D witness3DClass3 (-37)) +
        rateY3D witness3DClass3 (-37) * rateZ3D witness3DClass3 (-37) -
        jac3D_12 witness3DClass3 (-37) * jac3D_21 witness3DClass3 (-37) -
        jac3D_13 witness3DClass3 (-37) * jac3D_31 witness3DClass3 (-37)) :=
    mul_le_mul (le_of_lt ha1_lo) (le_of_lt ha2_lo) (by norm_num) (by linarith)
  linarith

private lemma witness3D_class3_H2_neg36 : rh_H2 witness3DClass3 (-36) < 0 := by
  have hp3 : witness3DClass3.IsAdmissible := nonvacuous.2.2.2.2.2.2.2.2.1
  have hm36 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg36.1 exp_m_neg36.2
  have hy36 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg36.1 exp_w10_neg36.2
  have hz36 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_z_neg36.1 exp_z_neg36.2
  norm_num at hm36 hy36 hz36
  unfold rh_H2 rh_a1 rh_a2 rh_a3
  rw [jacDet3D_eq_formula witness3DClass3 hp3 (-36)]
  have hJ11_lo : (235 : ℝ) / 1000 < jac3D_11 witness3DClass3 (-36) := by
    unfold jac3D_11 yInf3D zInf3D witness3DClass3 mkPublished3D; dsimp only
    linarith [hm36.2.1, hm36.2.2.1, hy36.2.1, hz36.2.1]
  have hJ11_hi : jac3D_11 witness3DClass3 (-36) < 25 / 100 := by
    unfold jac3D_11 yInf3D zInf3D witness3DClass3 mkPublished3D; dsimp only
    linarith [hm36.1, hm36.2.2.2.1, hy36.1, hz36.1]
  have hry_lo : (295 : ℝ) / 1000 < rateY3D witness3DClass3 (-36) := by
    unfold rateY3D tauY3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hy36.2.2.2.2.1]
  have hry_hi : rateY3D witness3DClass3 (-36) < 297 / 1000 := by
    unfold rateY3D tauY3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hy36.2.2.2.2.2]
  have hrz_lo : (168 : ℝ) / 1000 < rateZ3D witness3DClass3 (-36) := by
    unfold rateZ3D tauZ3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hz36.2.2.2.2.1]
  have hrz_hi : rateZ3D witness3DClass3 (-36) < 171 / 1000 := by
    unfold rateZ3D tauZ3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    linarith [hz36.2.2.2.2.2]
  have hJ12J21_hi : -jac3D_12 witness3DClass3 (-36) * jac3D_21 witness3DClass3 (-36) < 215 / 1000 := by
    have heq : -jac3D_12 witness3DClass3 (-36) * jac3D_21 witness3DClass3 (-36) =
        640 * (rateY3D witness3DClass3 (-36) * sigGateDeriv (-36) (-10) 10) := by
      have h12 : jac3D_12 witness3DClass3 (-36) = -640 := by
        unfold jac3D_12 witness3DClass3 mkPublished3D; norm_num
      have h21 : jac3D_21 witness3DClass3 (-36) = rateY3D witness3DClass3 (-36) * sigGateDeriv (-36) (-10) 10 := rfl
      rw [h12, h21]; ring
    rw [heq]
    have hdy : sigGateDeriv (-36) (-10) 10 < 112 / 100000 := by linarith [hy36.2.2.2.1]
    have hdy_nn : 0 ≤ sigGateDeriv (-36) (-10) 10 := le_of_lt (sigGate_core (-36) (-10) 10 (by norm_num)).2.2.2.2.2
    have hp : rateY3D witness3DClass3 (-36) * sigGateDeriv (-36) (-10) 10 ≤ (297 / 1000) * (112 / 100000) :=
      mul_le_mul (le_of_lt hry_hi) (le_of_lt hdy) hdy_nn (by norm_num)
    linarith
  have hJ13J31_hi : -jac3D_13 witness3DClass3 (-36) * jac3D_31 witness3DClass3 (-36) < 545 / 1000 := by
    have heq : -jac3D_13 witness3DClass3 (-36) * jac3D_31 witness3DClass3 (-36) =
        224 * (rateZ3D witness3DClass3 (-36) * sigGateDeriv (-36) (-21) 15) := by
      have h13 : jac3D_13 witness3DClass3 (-36) = -224 := by
        unfold jac3D_13 witness3DClass3 mkPublished3D; norm_num
      have h31 : jac3D_31 witness3DClass3 (-36) = rateZ3D witness3DClass3 (-36) * sigGateDeriv (-36) (-21) 15 := rfl
      rw [h13, h31]; ring
    rw [heq]
    have hdz : sigGateDeriv (-36) (-21) 15 < 142 / 10000 := by linarith [hz36.2.2.2.1]
    have hdz_nn : 0 ≤ sigGateDeriv (-36) (-21) 15 := le_of_lt (sigGate_core (-36) (-21) 15 (by norm_num)).2.2.2.2.2
    have hp : rateZ3D witness3DClass3 (-36) * sigGateDeriv (-36) (-21) 15 ≤ (171 / 1000) * (142 / 10000) :=
      mul_le_mul (le_of_lt hrz_hi) (le_of_lt hdz) hdz_nn (by norm_num)
    linarith
  have ha1_hi : -jac3D_11 witness3DClass3 (-36) +
      rateY3D witness3DClass3 (-36) + rateZ3D witness3DClass3 (-36) < 235 / 1000 := by linarith
  have ha1_nn : 0 ≤ -jac3D_11 witness3DClass3 (-36) +
      rateY3D witness3DClass3 (-36) + rateZ3D witness3DClass3 (-36) := by linarith
  have hp_j11 : (235 / 1000 : ℝ) * (295 / 1000 + 168 / 1000) ≤
      jac3D_11 witness3DClass3 (-36) * (rateY3D witness3DClass3 (-36) + rateZ3D witness3DClass3 (-36)) :=
    mul_le_mul (le_of_lt hJ11_lo) (by linarith) (by norm_num) (by linarith)
  have hp_ryz : rateY3D witness3DClass3 (-36) * rateZ3D witness3DClass3 (-36) ≤ (297 / 1000) * (171 / 1000) :=
    mul_le_mul (le_of_lt hry_hi) (le_of_lt hrz_hi) (by linarith) (by norm_num)
  have ha2_hi : (-jac3D_11 witness3DClass3 (-36)) *
      (rateY3D witness3DClass3 (-36) + rateZ3D witness3DClass3 (-36)) +
      rateY3D witness3DClass3 (-36) * rateZ3D witness3DClass3 (-36) -
      jac3D_12 witness3DClass3 (-36) * jac3D_21 witness3DClass3 (-36) -
      jac3D_13 witness3DClass3 (-36) * jac3D_31 witness3DClass3 (-36) < 71 / 100 := by linarith
  have hdIss_lo : (71 : ℝ) / 10 < dI_ss3D witness3DClass3 (-36) := by
    unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D witness3DClass3 mkPublished3D; dsimp only
    linarith [hm36.1, hm36.2.2.2.1, hy36.1, hy36.2.2.1, hz36.1, hz36.2.2.1]
  have ha3_lo : (175 : ℝ) / 1000 < -(-(witness3DClass3.phi_y * witness3DClass3.phi_z /
      (witness3DClass3.C * tauY3D witness3DClass3 (-36) * tauZ3D witness3DClass3 (-36))) *
      dI_ss3D witness3DClass3 (-36)) := by
    have hrew : witness3DClass3.phi_y * witness3DClass3.phi_z /
        (witness3DClass3.C * tauY3D witness3DClass3 (-36) * tauZ3D witness3DClass3 (-36)) =
        rateY3D witness3DClass3 (-36) * rateZ3D witness3DClass3 (-36) / 2 := by
      unfold rateY3D rateZ3D witness3DClass3 mkPublished3D; dsimp only; ring
    rw [neg_mul, neg_neg, hrew]
    have hprod1 : (295 / 1000 : ℝ) * (168 / 1000) ≤ rateY3D witness3DClass3 (-36) * rateZ3D witness3DClass3 (-36) :=
      mul_le_mul (le_of_lt hry_lo) (le_of_lt hrz_lo) (by norm_num) (by linarith)
    have hprod2 : ((295 / 1000 : ℝ) * (168 / 1000) / 2) * (71 / 10) ≤
        (rateY3D witness3DClass3 (-36) * rateZ3D witness3DClass3 (-36) / 2) * dI_ss3D witness3DClass3 (-36) :=
      mul_le_mul (by linarith) (le_of_lt hdIss_lo) (by norm_num) (by linarith)
    linarith
  have ha1a2 : (-jac3D_11 witness3DClass3 (-36) + rateY3D witness3DClass3 (-36) + rateZ3D witness3DClass3 (-36)) *
      ((-jac3D_11 witness3DClass3 (-36)) * (rateY3D witness3DClass3 (-36) + rateZ3D witness3DClass3 (-36)) +
        rateY3D witness3DClass3 (-36) * rateZ3D witness3DClass3 (-36) -
        jac3D_12 witness3DClass3 (-36) * jac3D_21 witness3DClass3 (-36) -
        jac3D_13 witness3DClass3 (-36) * jac3D_31 witness3DClass3 (-36)) ≤ (235 / 1000) * (71 / 100) := by
    by_cases hneg : (-jac3D_11 witness3DClass3 (-36)) * (rateY3D witness3DClass3 (-36) + rateZ3D witness3DClass3 (-36)) +
        rateY3D witness3DClass3 (-36) * rateZ3D witness3DClass3 (-36) -
        jac3D_12 witness3DClass3 (-36) * jac3D_21 witness3DClass3 (-36) -
        jac3D_13 witness3DClass3 (-36) * jac3D_31 witness3DClass3 (-36) ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos ha1_nn hneg) (by norm_num)
    · exact mul_le_mul (le_of_lt ha1_hi) (le_of_lt ha2_hi) (le_of_not_ge hneg) (by norm_num)
  linarith

private lemma witness3D_class3_hopf :
    80 < I_ss3D witness3DClass3 (-37) ∧
    ∃ V_H ∈ Set.Ioo (-37 : ℝ) (-36),
      rh_H2 witness3DClass3 V_H = 0 ∧ 0 < rh_a1 witness3DClass3 V_H ∧
      0 < rh_a2 witness3DClass3 V_H ∧ 0 < rh_a3 witness3DClass3 V_H ∧
      80 < I_ss3D witness3DClass3 V_H := by
  have hp3 : witness3DClass3.IsAdmissible := nonvacuous.2.2.2.2.2.2.2.2.1
  have hm37 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg37.1 exp_m_neg37.2
  have hm36 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg36.1 exp_m_neg36.2
  have hy37 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg37.1 exp_w10_neg37.2
  have hy36 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg36.1 exp_w10_neg36.2
  have hz37 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_z_neg37.1 exp_z_neg37.2
  have hz36 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_z_neg36.1 exp_z_neg36.2
  norm_num at hm37 hm36 hy37 hy36 hz37 hz36
  have hI37 : (80 : ℝ) < I_ss3D witness3DClass3 (-37) := by
    unfold I_ss3D I_ion3D yInf3D zInf3D witness3DClass3 mkPublished3D; dsimp only
    linarith [hm37.2.1, hy37.1, hz37.1]
  rcases ivt_zero_of_gt_lt (by norm_num : (-37 : ℝ) < -36)
      (continuous_rh_H2 witness3DClass3 hp3).continuousOn
      witness3D_class3_H2_neg37 witness3D_class3_H2_neg36 with ⟨VH, hVH, hH20⟩
  have hdIss_on : ∀ V ∈ Set.Icc (-37 : ℝ) (-36), 0 < dI_ss3D witness3DClass3 V := by
    intro V hV
    have hm_ge := sigGate_mono_V (beta := -6 / 5) (gamma := 18) (by norm_num) hV.1
    have hy_ge := sigGate_mono_V (beta := -10) (gamma := 10) (by norm_num) hV.1
    have hdy_ge := sigGateDeriv_mono_le_beta (beta := -10) (gamma := 10) (by norm_num) hV.1 (by linarith [hV.2])
    have hdy_pos := (sigGate_core (-37) (-10) 10 (by norm_num)).2.2.2.2.2
    have hz_ge := sigGate_mono_V (beta := -21) (gamma := 15) (by norm_num) hV.1
    have hdz_ge := sigGateDeriv_mono_le_beta (beta := -21) (gamma := 15) (by norm_num) hV.1 (by linarith [hV.2])
    have hdz_pos := (sigGate_core (-37) (-21) 15 (by norm_num)).2.2.2.2.2
    have hfast_lb := fast_deriv_term_lb (beta := -6 / 5) (gamma := 18) (E_Na := 50)
      (by norm_num) hV (by norm_num) (by norm_num)
    have hyt : sigGateDeriv (-37) (-10) 10 * (-37 - -100) ≤ sigGateDeriv V (-10) 10 * (V - -100) :=
      mul_le_mul hdy_ge (by linarith [hV.1]) (by norm_num) (le_of_lt (lt_of_lt_of_le hdy_pos hdy_ge))
    have hzt : sigGateDeriv (-37) (-21) 15 * (-37 - -100) ≤ sigGateDeriv V (-21) 15 * (V - -100) :=
      mul_le_mul hdz_ge (by linarith [hV.1]) (by norm_num) (le_of_lt (lt_of_lt_of_le hdz_pos hdz_ge))
    unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D witness3DClass3 mkPublished3D; dsimp only
    linarith [hm37.1, hm36.2.2.2.1, hy37.1, hy37.2.2.1, hz37.1, hz37.2.2.1, hm_ge, hy_ge, hz_ge]
  have hV_Icc : VH ∈ Set.Icc (-37 : ℝ) (-36) := ⟨le_of_lt hVH.1, le_of_lt hVH.2⟩
  have hm_ge := sigGate_mono_V (beta := -6 / 5) (gamma := 18) (by norm_num) hV_Icc.1
  have hy_ge := sigGate_mono_V (beta := -10) (gamma := 10) (by norm_num) hV_Icc.1
  have hdy_ge := sigGateDeriv_mono_le_beta (beta := -10) (gamma := 10) (by norm_num) hV_Icc.1 (by linarith [hV_Icc.2])
  have hz_ge := sigGate_mono_V (beta := -21) (gamma := 15) (by norm_num) hV_Icc.1
  have hdz_ge := sigGateDeriv_mono_le_beta (beta := -21) (gamma := 15) (by norm_num) hV_Icc.1 (by linarith [hV_Icc.2])
  have hfast_lb := fast_deriv_term_lb (beta := -6 / 5) (gamma := 18) (E_Na := 50)
    (by norm_num) hV_Icc (by norm_num) (by norm_num)
  have hJ11_ub : jac3D_11 witness3DClass3 VH < 35 / 100 := by
    unfold jac3D_11 yInf3D zInf3D witness3DClass3 mkPublished3D; dsimp only
    linarith [hm37.1, hm36.2.2.2.1, hy37.1, hz37.1, hm_ge, hy_ge, hz_ge]
  have hry_lo : (29 : ℝ) / 100 < rateY3D witness3DClass3 VH := by
    unfold rateY3D tauY3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    have h1 := inv_tauGate_anti_le_beta (beta := -10) (gamma := 10) (by norm_num) hV_Icc.2 (by norm_num)
    linarith [hy36.2.2.2.2.1]
  have hry_hi : rateY3D witness3DClass3 VH < 32 / 100 := by
    unfold rateY3D tauY3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    have h1 := inv_tauGate_anti_le_beta (beta := -10) (gamma := 10) (by norm_num) hV_Icc.1 (by linarith [hV_Icc.2])
    linarith [hy37.2.2.2.2.2]
  have hrz_lo : (16 : ℝ) / 100 < rateZ3D witness3DClass3 VH := by
    unfold rateZ3D tauZ3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    have h1 := inv_tauGate_anti_le_beta (beta := -21) (gamma := 15) (by norm_num) hV_Icc.2 (by norm_num)
    linarith [hz36.2.2.2.2.1]
  have hrz_hi : rateZ3D witness3DClass3 VH < 18 / 100 := by
    unfold rateZ3D tauZ3D witness3DClass3 mkPublished3D; dsimp only; rw [div_eq_mul_inv (3 / 20)]
    have h1 := inv_tauGate_anti_le_beta (beta := -21) (gamma := 15) (by norm_num) hV_Icc.1 (by linarith [hV_Icc.2])
    linarith [hz37.2.2.2.2.2]
  have ha1_pos : 0 < rh_a1 witness3DClass3 VH := by unfold rh_a1; linarith
  have ha2_pos : 0 < rh_a2 witness3DClass3 VH := by
    unfold rh_a2
    have h12 : -jac3D_12 witness3DClass3 VH * jac3D_21 witness3DClass3 VH > 16 / 100 := by
      have heq : -jac3D_12 witness3DClass3 VH * jac3D_21 witness3DClass3 VH =
          (10 * (VH + 100)) * (rateY3D witness3DClass3 VH * sigGateDeriv VH (-10) 10) := by
        have h12' : jac3D_12 witness3DClass3 VH = -20 * (VH - -100) / 2 := rfl
        have h21' : jac3D_21 witness3DClass3 VH = rateY3D witness3DClass3 VH * sigGateDeriv VH (-10) 10 := rfl
        rw [h12', h21']; ring
      rw [heq]
      have hdy : (89 : ℝ) / 100000 < sigGateDeriv VH (-10) 10 := by linarith [hdy_ge, hy37.2.2.1]
      have h21 : (29 / 100 : ℝ) * (89 / 100000) ≤ rateY3D witness3DClass3 VH * sigGateDeriv VH (-10) 10 :=
        mul_le_mul (le_of_lt hry_lo) (le_of_lt hdy) (by norm_num) (by linarith)
      have hmul : (630 : ℝ) * ((29 / 100) * (89 / 100000)) ≤
          (10 * (VH + 100)) * (rateY3D witness3DClass3 VH * sigGateDeriv VH (-10) 10) :=
        mul_le_mul (by linarith [hV_Icc.1]) h21 (by norm_num) (by linarith [hV_Icc.1])
      linarith
    have h13 : -jac3D_13 witness3DClass3 VH * jac3D_31 witness3DClass3 VH > 43 / 100 := by
      have heq : -jac3D_13 witness3DClass3 VH * jac3D_31 witness3DClass3 VH =
          (7 * (VH + 100) / 2) * (rateZ3D witness3DClass3 VH * sigGateDeriv VH (-21) 15) := by
        have h13' : jac3D_13 witness3DClass3 VH = -7 * (VH - -100) / 2 := rfl
        have h31' : jac3D_31 witness3DClass3 VH = rateZ3D witness3DClass3 VH * sigGateDeriv VH (-21) 15 := rfl
        rw [h13', h31']; ring
      rw [heq]
      have hdz : (123 : ℝ) / 10000 < sigGateDeriv VH (-21) 15 := by linarith [hdz_ge, hz37.2.2.1]
      have h31 : (16 / 100 : ℝ) * (123 / 10000) ≤ rateZ3D witness3DClass3 VH * sigGateDeriv VH (-21) 15 :=
        mul_le_mul (le_of_lt hrz_lo) (le_of_lt hdz) (by norm_num) (by linarith)
      have hmul : (441 / 2 : ℝ) * ((16 / 100) * (123 / 10000)) ≤
          (7 * (VH + 100) / 2) * (rateZ3D witness3DClass3 VH * sigGateDeriv VH (-21) 15) :=
        mul_le_mul (by linarith [hV_Icc.1]) h31 (by norm_num) (by linarith [hV_Icc.1])
      linarith
    have hp_ryz : (29 / 100 : ℝ) * (16 / 100) ≤ rateY3D witness3DClass3 VH * rateZ3D witness3DClass3 VH :=
      mul_le_mul (le_of_lt hry_lo) (le_of_lt hrz_lo) (by norm_num) (by linarith)
    have hp_j11 : (-35 / 100 : ℝ) * (32 / 100 + 18 / 100) ≤
        (-jac3D_11 witness3DClass3 VH) * (rateY3D witness3DClass3 VH + rateZ3D witness3DClass3 VH) := by
      by_cases hj : jac3D_11 witness3DClass3 VH ≤ 0
      · exact le_trans (by norm_num) (mul_nonneg (by linarith) (by linarith))
      · have h1 := mul_le_mul (le_of_lt hJ11_ub) (by linarith : rateY3D witness3DClass3 VH + rateZ3D witness3DClass3 VH ≤ 32 / 100 + 18 / 100) (by linarith) (by norm_num)
        linarith
    linarith
  have ha3_pos : 0 < rh_a3 witness3DClass3 VH := by
    unfold rh_a3
    rw [jacDet3D_eq_formula witness3DClass3 hp3 VH, neg_mul, neg_neg]
    have hfac : 0 < witness3DClass3.phi_y * witness3DClass3.phi_z /
        (witness3DClass3.C * tauY3D witness3DClass3 VH * tauZ3D witness3DClass3 VH) := by
      rcases hp3 with ⟨hC, _, _, _, _, _, hpy, hgy, hpz, hgz, _, _⟩
      exact div_pos (mul_pos hpy hpz)
        (mul_pos (mul_pos hC (tauGate_bounds hgy).1) (tauGate_bounds hgz).1)
    exact mul_pos hfac (hdIss_on VH hV_Icc)
  have hIH : (80 : ℝ) < I_ss3D witness3DClass3 VH := by
    have hmono : MonotoneOn (I_ss3D witness3DClass3) (Set.Icc (-37 : ℝ) (-36)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact (continuous_iff_continuousAt.mpr fun V =>
          (hasDerivAt_I_ss3D witness3DClass3 hp3 V).continuousAt).continuousOn
      · intro V _; exact (hasDerivAt_I_ss3D witness3DClass3 hp3 V).differentiableAt.differentiableWithinAt
      · intro V hV
        rw [(hasDerivAt_I_ss3D witness3DClass3 hp3 V).deriv]
        exact le_of_lt (hdIss_on V (interior_subset hV))
    have hle := hmono (by norm_num : (-37 : ℝ) ∈ Set.Icc (-37) (-36)) hV_Icc (le_of_lt hVH.1)
    linarith
  exact ⟨hI37, VH, hVH, hH20, ha1_pos, ha2_pos, ha3_pos, hIH⟩

theorem solution_3d_subthreshold_model_routh_hurwitz_and_adaptation :
    Target3DSubthresholdModelRouthHurwitzAndAdaptation := by
  refine ⟨?_, ?_, ?_, ?_, ?_, witness3D_class1_snic, witness3D_class2_hopf, witness3D_class3_hopf⟩
  · -- Part 1: Exact 3D equilibrium reduction
    intro p hp I_stim V y z
    have hC := hp.1
    have hpy := hp.2.2.2.2.2.2.1
    have hpz := hp.2.2.2.2.2.2.2.2.1
    have hty := (tauGate_bounds (V := V) (beta := p.beta_y) hp.2.2.2.2.2.2.2.1).1
    have htz := (tauGate_bounds (V := V) (beta := p.beta_z) hp.2.2.2.2.2.2.2.2.2.1).1
    unfold IsEquilibrium3D dVdt3D dydt3D dzdt3D I_ss3D
    constructor
    · rintro ⟨hV, hy, hz⟩
      have hy_eq : y = yInf3D p V := by
        have h1 := (mul_eq_zero.mp hy).resolve_left (ne_of_gt hpy)
        have h2 := (div_eq_zero_iff.mp h1).resolve_right (ne_of_gt hty)
        linarith
      have hz_eq : z = zInf3D p V := by
        have h1 := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hpz)
        have h2 := (div_eq_zero_iff.mp h1).resolve_right (ne_of_gt htz)
        linarith
      subst hy_eq; subst hz_eq
      have h3 := (div_eq_zero_iff.mp hV).resolve_right (ne_of_gt hC)
      exact ⟨rfl, rfl, by linarith⟩
    · rintro ⟨rfl, rfl, hI⟩
      exact ⟨by rw [hI, sub_self, zero_div], by simp, by simp⟩
  · -- Part 2: Exact 3x3 Jacobian determinant identity
    intro p hp V
    have hC := hp.1
    have hpy := hp.2.2.2.2.2.2.1
    have hpz := hp.2.2.2.2.2.2.2.2.1
    have hty := (tauGate_bounds (V := V) (beta := p.beta_y) hp.2.2.2.2.2.2.2.1).1
    have htz := (tauGate_bounds (V := V) (beta := p.beta_z) hp.2.2.2.2.2.2.2.2.2.1).1
    have hdet := jacDet3D_eq_formula p hp V
    have hfac_pos : 0 < p.phi_y * p.phi_z / (p.C * tauY3D p V * tauZ3D p V) :=
      div_pos (mul_pos hpy hpz) (mul_pos (mul_pos hC hty) htz)
    refine ⟨hasDerivAt_I_ss3D p hp V, hdet, ?_, ?_⟩
    · rw [hdet]
      have hneg_ne : -(p.phi_y * p.phi_z / (p.C * tauY3D p V * tauZ3D p V)) ≠ 0 :=
        neg_ne_zero.mpr (ne_of_gt hfac_pos)
      exact mul_eq_zero_iff_left hneg_ne
    · unfold rh_a3; rw [hdet, neg_mul, neg_neg]
      exact mul_pos_iff_of_pos_left hfac_pos
  · -- Part 3: Exact decoupling & Routh-Hurwitz factorization at g_sub = 0
    intro p hp hgsub0 V
    have hIss : I_ss3D p V = I_ss p.to2DCore V := by
      unfold I_ss3D I_ion3D I_ss I_ion I_inst I_leak I_fast I_slow mInf wInf yInf3D
        MorrisLecar3DParams.to2DCore
      rw [hgsub0]; ring
    have hdIss : dI_ss3D p V = dI_ss p.to2DCore V := by
      unfold dI_ss3D dI_ss dI_inst mInf mInfDeriv wInf wInfDeriv yInf3D yInfDeriv3D
        MorrisLecar3DParams.to2DCore
      rw [hgsub0]; ring
    have hJ11 : jac3D_11 p V = jac11 p.to2DCore V := by
      unfold jac3D_11 jac11 dI_inst mInf mInfDeriv wInf yInf3D MorrisLecar3DParams.to2DCore
      rw [hgsub0]; ring
    have hJ12 : jac3D_12 p V = jac12 p.to2DCore V := rfl
    have hJ13 : jac3D_13 p V = 0 := by unfold jac3D_13; rw [hgsub0]; ring
    have hJ21 : jac3D_21 p V = jac21 p.to2DCore V := rfl
    have hry : rateY3D p V = -jac22 p.to2DCore V := by
      unfold rateY3D jac22 tauY3D tauW MorrisLecar3DParams.to2DCore; ring
    have hdet : jacDet3D p V = -rateZ3D p V * jacDet p.to2DCore V := by
      unfold jacDet3D jacDet
      rw [hJ11, hJ12, hJ13, hJ21, hry]; ring
    have ha1 : rh_a1 p V = -jacTrace p.to2DCore V + rateZ3D p V := by
      unfold rh_a1 jacTrace
      rw [hJ11, hry]; ring
    have hH2 : rh_H2 p V = (-jacTrace p.to2DCore V) *
        (jacDet p.to2DCore V + (-jacTrace p.to2DCore V) * rateZ3D p V + (rateZ3D p V) ^ 2) := by
      unfold rh_H2 rh_a1 rh_a2 rh_a3 jacDet3D jacTrace jacDet
      rw [hJ11, hJ12, hJ13, hJ21, hry]; ring
    exact ⟨hIss, hdIss, hdet, ha1, hH2⟩
  · -- Part 4: Oppositely directed subthreshold current monotonicity
    intro p hp V hVK hVNa g1 g2 _ hlt
    have hgz := hp.2.2.2.2.2.2.2.2.2.1
    have hz_pos : 0 < sigGate V p.beta_z p.gamma_z := (sigGate_core V p.beta_z p.gamma_z hgz).1
    have hdz_pos : 0 < sigGateDeriv V p.beta_z p.gamma_z :=
      (sigGate_core V p.beta_z p.gamma_z hgz).2.2.2.2.2
    have hVK_pos : 0 < V - p.E_K := by linarith
    have hVNa_neg : V - p.E_Na < 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold I_ss3D I_ion3D yInf3D zInf3D; dsimp only; nlinarith [mul_pos hz_pos hVK_pos]
    · unfold dI_ss3D yInf3D yInfDeriv3D zInf3D zInfDeriv3D; dsimp only
      have hpos : 0 < sigGateDeriv V p.beta_z p.gamma_z * (V - p.E_K) +
          sigGate V p.beta_z p.gamma_z := by nlinarith
      nlinarith
    · unfold I_ss3D I_ion3D yInf3D zInf3D; dsimp only; nlinarith [mul_neg_of_pos_of_neg hz_pos hVNa_neg]
  · -- Part 5: Fig. 1C adaptation logistic-tanh equivalence
    intro V beta_a gamma_a hg
    have heq : adaptGateInf V beta_a gamma_a = sigGate V beta_a (2 * gamma_a) := by
      unfold adaptGateInf sigGate
      rw [half_one_add_tanh_eq_inv, one_div]
      congr 3
      have hg_ne : gamma_a ≠ 0 := ne_of_gt hg
      field_simp [hg_ne]; ring
    rw [heq]
    have hcore := sigGate_core V beta_a (2 * gamma_a) (by linarith)
    exact ⟨rfl, hcore.1, hcore.2.1⟩

/-! ### Theorem 7: Warped `w`-Nullcline / A-Type `K+` Inactivation SNIC (Fig. 10) -/

theorem solution_warped_nullcline_atype_inactivation_snic :
    TargetWarpedNullclineATypeInactivationSNIC := by
  refine ⟨?_, ?_⟩
  · intro q hq V
    have hp := hq.1
    have hC := hp.1
    have hgs := hp.2.2.2.1
    have hgw := hp.2.2.2.2.2.2.1
    have hgws := hq.2.1
    have hxi := hq.2.2
    have htau := (tauGate_bounds (V := V) (beta := q.base.beta_w) hgw).1
    have ht1 := tanh_bounds ((V - q.base.beta_w) / q.base.gamma_w)
    have ht2 := tanh_bounds ((V - q.beta_ws) / q.gamma_ws)
    have hw_pos : 0 < wInfWarp q V := by
      unfold wInfWarp
      have h1 : 0 < 1 + Real.tanh ((V - q.base.beta_w) / q.base.gamma_w) := by linarith
      have h2 : 0 < q.xi * (1 - Real.tanh ((V - q.beta_ws) / q.gamma_ws)) :=
        mul_pos hxi (by linarith)
      linarith
    have hw_lt : wInfWarp q V < 1 + q.xi := by
      unfold wInfWarp
      have h1 : 1 + Real.tanh ((V - q.base.beta_w) / q.base.gamma_w) < 2 := by linarith
      have h2 : q.xi * (1 - Real.tanh ((V - q.beta_ws) / q.gamma_ws)) < 2 * q.xi := by nlinarith
      linarith
    have hw_eq : wInfWarp q = fun v => sigGate v q.base.beta_w q.base.gamma_w +
        q.xi * (1 - sigGate v q.beta_ws q.gamma_ws) := by
      funext v; unfold wInfWarp sigGate; ring
    have hw_d : HasDerivAt (wInfWarp q) (wInfWarpDeriv q V) V := by
      rw [hw_eq]
      have hd1 := (sigGate_core V q.base.beta_w q.base.gamma_w hgw).2.2.2.1
      have hd2 := (sigGate_core V q.beta_ws q.gamma_ws hgws).2.2.2.1
      have h2 : HasDerivAt (fun v => q.xi * (1 - sigGate v q.beta_ws q.gamma_ws))
          (q.xi * (-sigGateDeriv V q.beta_ws q.gamma_ws)) V :=
        (hd2.const_sub 1).const_mul q.xi
      have hsum := hd1.add h2
      have hderiv_eq : sigGateDeriv V q.base.beta_w q.base.gamma_w +
          q.xi * -sigGateDeriv V q.beta_ws q.gamma_ws = wInfWarpDeriv q V := by
        unfold wInfWarpDeriv; ring
      rw [hderiv_eq] at hsum
      exact hsum
    have hIinst_d := ((solution_2d_jacobian_nullcline_geometry_and_tangency_impossibility).1
      q.base hp 0 V).1
    have hIss_d : HasDerivAt (I_ssWarp q) (dI_ssWarp q V) V := by
      unfold I_ssWarp dI_ssWarp
      have h0 : HasDerivAt (fun v => wInfWarp q v * (v - q.base.E_K))
          (wInfWarpDeriv q V * (V - q.base.E_K) + wInfWarp q V * 1) V :=
        hw_d.mul ((hasDerivAt_id V).sub_const q.base.E_K)
      have h1 := h0.const_mul q.base.g_slow
      have hfun : (fun v => q.base.g_slow * (wInfWarp q v * (v - q.base.E_K))) =
          (fun v => q.base.g_slow * wInfWarp q v * (v - q.base.E_K)) := by funext v; ring
      rw [hfun, mul_one] at h1
      exact hIinst_d.add h1
    have hdet : jacDetWarp q V = (q.base.phi_w / (q.base.C * tauW q.base V)) * dI_ssWarp q V := by
      unfold jacDetWarp jac11Warp jac12 jac22 dI_ssWarp
      field_simp [ne_of_gt hC, ne_of_gt htau]; ring
    refine ⟨hw_pos, hw_lt, hw_d, hIss_d, hdet, ?_⟩
    intro hVK
    have hVK_pos : 0 < V - q.base.E_K := by linarith
    constructor
    · unfold dwVNull I_ssWarp jac11Warp
      field_simp [ne_of_gt hC, ne_of_gt hgs, ne_of_gt hVK_pos]; ring
    · unfold dwVNull I_ssWarp dI_ssWarp
      field_simp [ne_of_gt hgs, ne_of_gt hVK_pos]; ring
  · -- Published Fig. 10 witness: negative subthreshold w_inf' & left-arm SNIC in (-60, -50)
    have hq : witnessFig10.IsAdmissible := nonvacuous.2.2.2.2.2.2.2.2.2
    have hp := hq.1
    have hm60 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg60.1 exp_m_neg60.2
    have hm50 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg50.1 exp_m_neg50.2
    have hm30 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_m_neg30.1 exp_m_neg30.2
    have hw60 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg60.1 exp_w10_neg60.2
    have hw50 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg50.1 exp_w10_neg50.2
    have hw30 := gate_bounds_le1 (by norm_num) (by norm_num) (by norm_num) exp_w10_neg30.1 exp_w10_neg30.2
    have hws50 := gate_bounds_ge1 (by norm_num) (by norm_num) exp_ws_neg50.1 exp_ws_neg50.2
    have hws30 := gate_bounds_ge1 (by norm_num) (by norm_num) exp_ws_neg30.1 exp_ws_neg30.2
    norm_num at hm60 hm50 hm30 hw60 hw50 hw30 hws50 hws30
    have hws60_s : sigGate (-60) (-60) 20 = 1 / 2 := by unfold sigGate; simp
    have hws60_d : sigGateDeriv (-60) (-60) 20 = 1 / 40 := by unfold sigGateDeriv; norm_num
    have hdw60 : wInfWarpDeriv witnessFig10 (-60) < 0 := by
      unfold wInfWarpDeriv witnessFig10 witnessBoundaryBwNeg10 mkPublished2D; dsimp only
      rw [hws60_d]
      linarith [hw60.2.2.2.1]
    have hdw50 : wInfWarpDeriv witnessFig10 (-50) < 0 := by
      unfold wInfWarpDeriv witnessFig10 witnessBoundaryBwNeg10 mkPublished2D; dsimp only
      linarith [hw50.2.2.2.1, hws50.2.2.1]
    have hw_eq_sig : ∀ V, wInfWarp witnessFig10 V =
        sigGate V (-10) 10 + (1 / 10) * (1 - sigGate V (-60) 20) := by
      intro V; unfold wInfWarp sigGate witnessFig10 witnessBoundaryBwNeg10 mkPublished2D; dsimp only; ring
    have hd60 : 0 < dI_ssWarp witnessFig10 (-60) := by
      unfold dI_ssWarp dI_inst mInf mInfDeriv wInfWarpDeriv
      rw [hw_eq_sig (-60)]
      unfold witnessFig10 witnessBoundaryBwNeg10 mkPublished2D; dsimp only
      rw [hws60_s, hws60_d]
      linarith [hm60.1, hm60.2.2.2.1, hw60.1, hw60.2.2.1]
    have hd50 : dI_ssWarp witnessFig10 (-50) < 0 := by
      unfold dI_ssWarp dI_inst mInf mInfDeriv wInfWarpDeriv
      rw [hw_eq_sig (-50)]
      unfold witnessFig10 witnessBoundaryBwNeg10 mkPublished2D; dsimp only
      linarith [hm50.2.1, hm50.2.2.1, hw50.2.1, hw50.2.2.2.1, hws50.1, hws50.2.2.1]
    have hd30 : 0 < dI_ssWarp witnessFig10 (-30) := by
      unfold dI_ssWarp dI_inst mInf mInfDeriv wInfWarpDeriv
      rw [hw_eq_sig (-30)]
      unfold witnessFig10 witnessBoundaryBwNeg10 mkPublished2D; dsimp only
      linarith [hm30.1, hm30.2.2.2.1, hw30.1, hw30.2.2.1, hws30.2.1, hws30.2.2.2]
    have hcont_warp : Continuous (dI_ssWarp witnessFig10) := by
      unfold dI_ssWarp wInfWarpDeriv
      have h1 : Continuous (wInfWarp witnessFig10) := by
        have hfun : wInfWarp witnessFig10 =
            fun V => sigGate V (-10) 10 + (1 / 10) * (1 - sigGate V (-60) 20) := funext hw_eq_sig
        rw [hfun]
        exact (continuous_sigGate (-10) 10).add
          (continuous_const.mul (continuous_const.sub (continuous_sigGate (-60) 20)))
      have h2 : Continuous (fun V => sigGateDeriv V witnessFig10.base.beta_w witnessFig10.base.gamma_w -
          witnessFig10.xi * sigGateDeriv V witnessFig10.beta_ws witnessFig10.gamma_ws) :=
        (continuous_sigGateDeriv _ _ hp.2.2.2.2.2.2.1).sub
          (continuous_const.mul (continuous_sigGateDeriv _ _ hq.2.1))
      exact (continuous_dI_inst witnessFig10.base hp).add
        (continuous_const.mul ((h2.mul (continuous_id.sub continuous_const)).add h1))
    rcases ivt_zero_of_gt_lt (by norm_num : (-60 : ℝ) < -50)
        hcont_warp.continuousOn hd60 hd50 with ⟨VSN, hVSN, hd0⟩
    have hdet0 : jacDetWarp witnessFig10 VSN = 0 := by
      have hC_ne : witnessFig10.base.C ≠ 0 := ne_of_gt hp.1
      have ht_ne : tauW witnessFig10.base VSN ≠ 0 :=
        ne_of_gt (tauGate_bounds hp.2.2.2.2.2.2.1).1
      have h1 : jacDetWarp witnessFig10 VSN =
          (witnessFig10.base.phi_w / (witnessFig10.base.C * tauW witnessFig10.base VSN)) *
            dI_ssWarp witnessFig10 VSN := by
        unfold jacDetWarp jac11Warp jac12 jac22 dI_ssWarp
        field_simp [hC_ne, ht_ne]; ring
      rw [h1, hd0, mul_zero]
    -- On [-60, -50], dI_inst > 0 and wInfWarp > 0 => jac11Warp < 0 => jacTraceWarp < 0 and dwVNull < 0!
    have hV_Icc : VSN ∈ Set.Icc (-60 : ℝ) (-50) := ⟨le_of_lt hVSN.1, le_of_lt hVSN.2⟩
    have hm_ge := sigGate_mono_V (beta := -6 / 5) (gamma := 18) (by norm_num) hV_Icc.1
    have hfast_lb : sigGateDeriv (-50) (-6 / 5) 18 * (-60 - 50) ≤
        sigGateDeriv VSN (-6 / 5) 18 * (VSN - 50) :=
      fast_deriv_term_lb (by norm_num) hV_Icc (by norm_num) (by norm_num)
    have hdIinst_pos : 0 < dI_inst witnessFig10.base VSN := by
      unfold dI_inst mInf mInfDeriv witnessFig10 witnessBoundaryBwNeg10 mkPublished2D; dsimp only
      linarith [hm60.1, hm50.2.2.2.1, hm_ge]
    have hw_pos : 0 < wInfWarp witnessFig10 VSN := by
      unfold wInfWarp
      have ht1 := tanh_bounds ((VSN - witnessFig10.base.beta_w) / witnessFig10.base.gamma_w)
      have ht2 := tanh_bounds ((VSN - witnessFig10.beta_ws) / witnessFig10.gamma_ws)
      have h1 : 0 < 1 + Real.tanh ((VSN - witnessFig10.base.beta_w) / witnessFig10.base.gamma_w) := by linarith
      have h2 : 0 < witnessFig10.xi * (1 - Real.tanh ((VSN - witnessFig10.beta_ws) / witnessFig10.gamma_ws)) :=
        mul_pos hq.2.2 (by linarith)
      linarith
    have hJ11_neg : jac11Warp witnessFig10 VSN < 0 := by
      unfold jac11Warp
      have hnum : 0 < dI_inst witnessFig10.base VSN + witnessFig10.base.g_slow * wInfWarp witnessFig10 VSN :=
        add_pos hdIinst_pos (mul_pos hp.2.2.2.1 hw_pos)
      exact div_neg_of_neg_of_pos (by linarith) hp.1
    have htr_neg : jacTraceWarp witnessFig10 VSN < 0 := by
      unfold jacTraceWarp jac22
      have hrate_pos : 0 < witnessFig10.base.phi_w / tauW witnessFig10.base VSN :=
        div_pos hp.2.1 (tauGate_bounds hp.2.2.2.2.2.2.1).1
      linarith
    have hdwV_neg : dwVNull witnessFig10.base (I_ssWarp witnessFig10 VSN) VSN < 0 := by
      have hVK : witnessFig10.base.E_K < VSN := by
        unfold witnessFig10 witnessBoundaryBwNeg10 mkPublished2D; dsimp only; linarith [hV_Icc.1]
      have hslope : dwVNull witnessFig10.base (I_ssWarp witnessFig10 VSN) VSN =
          (witnessFig10.base.C / (witnessFig10.base.g_slow * (VSN - witnessFig10.base.E_K))) *
            jac11Warp witnessFig10 VSN := by
        unfold dwVNull I_ssWarp jac11Warp
        field_simp [ne_of_gt hp.1, ne_of_gt hp.2.2.2.1, ne_of_gt (by linarith : 0 < VSN - witnessFig10.base.E_K)]
        ring
      rw [hslope]
      exact mul_neg_of_pos_of_neg
        (div_pos hp.1 (mul_pos hp.2.2.2.1 (by linarith))) hJ11_neg
    exact ⟨hdw60, hdw50, hd60, hd50, hd30, VSN, hVSN, hdet0, hJ11_neg, htr_neg, hdwV_neg⟩

end

end BioProblems.ActionPotentialInitiationClasses
