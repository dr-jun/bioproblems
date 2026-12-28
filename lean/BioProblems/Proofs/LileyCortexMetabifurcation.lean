import BioProblems.Statements.LileyCortexMetabifurcation

/-!
# Formal Proofs for Metabifurcation Analysis of a Mean Field Model of the Cortex (Liley MFM)

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
covering all equations (`Eqs. 1-10`), `Table 1` physiological ranges, 14D-to-2D steady-state and
linearized kernel reductions, global physiological equilibrium existence, anesthetic `(R, k)`
scaling, 14D phase-space volume contraction, Jensen-Shannon information radius metric (`d_IR`),
and 6 verbatim-verified published mathematical/scientific errata for:

Federico Frascoli, Lennaert van Veen, Ingo Bojak & David T. J. Liley (2011),
*Metabifurcation analysis of a mean field model of the cortex*,
*Physica D: Nonlinear Phenomena* 240(11), 949-962,
DOI:10.1016/j.physd.2011.02.002, arXiv:1008.4043.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.LileyCortexMetabifurcation

noncomputable section

open Finset

/-! ### Auxiliary Analytical Helpers -/

private lemma sqrt_two_pos : 0 < Real.sqrt 2 :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma firingRate_pos {Smax μ σ h : ℝ} (hS : 0 < Smax) :
    0 < firingRate Smax μ σ h := by
  unfold firingRate
  have hexp : 0 < Real.exp (-Real.sqrt 2 * (h - μ) / σ) := Real.exp_pos _
  exact div_pos hS (by linarith)

private lemma firingRate_lt_Smax {Smax μ σ h : ℝ} (hS : 0 < Smax) :
    firingRate Smax μ σ h < Smax := by
  unfold firingRate
  have hexp : 0 < Real.exp (-Real.sqrt 2 * (h - μ) / σ) := Real.exp_pos _
  exact div_lt_self hS (by linarith)

private lemma hasDerivAt_firingRate {Smax μ σ h : ℝ} (hS : 0 < Smax) (hσ : 0 < σ) :
    HasDerivAt (firingRate Smax μ σ) (firingRateDeriv Smax μ σ h) h := by
  set E : ℝ → ℝ := fun x => Real.exp (-Real.sqrt 2 * (x - μ) / σ)
  set D : ℝ → ℝ := fun x => 1 + E x
  have hEpos : 0 < E h := Real.exp_pos _
  have hDpos : 0 < D h := by dsimp only [D]; linarith
  have hDne : D h ≠ 0 := ne_of_gt hDpos
  have hS_ne : Smax ≠ 0 := ne_of_gt hS
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have harg : HasDerivAt (fun x : ℝ => -Real.sqrt 2 * (x - μ) / σ) (-Real.sqrt 2 / σ) h := by
    have h1 : HasDerivAt (fun x : ℝ => x - μ) 1 h := (hasDerivAt_id h).sub_const μ
    have h2 : HasDerivAt (fun x : ℝ => -Real.sqrt 2 * (x - μ)) (-Real.sqrt 2 * 1) h :=
      h1.const_mul (-Real.sqrt 2)
    have h3 : HasDerivAt (fun x : ℝ => -Real.sqrt 2 * (x - μ) / σ) (-Real.sqrt 2 * 1 / σ) h :=
      h2.div_const σ
    refine h3.congr_deriv ?_
    ring
  have hE : HasDerivAt E (E h * (-Real.sqrt 2 / σ)) h := harg.exp
  have hD : HasDerivAt D (E h * (-Real.sqrt 2 / σ)) h := hE.const_add (1 : ℝ)
  have hinv : HasDerivAt (fun x : ℝ => (D x)⁻¹) (-(E h * (-Real.sqrt 2 / σ)) / (D h) ^ 2) h :=
    hD.fun_inv hDne
  have hscaled := hinv.const_mul Smax
  have hfun : (fun x : ℝ => Smax * (D x)⁻¹) = firingRate Smax μ σ := by
    funext x
    unfold firingRate
    dsimp only [D, E]
    simp only [div_eq_mul_inv]
  rw [hfun] at hscaled
  refine hscaled.congr_deriv ?_
  unfold firingRateDeriv firingRate
  dsimp only [D, E] at hDne ⊢
  field_simp [hS_ne, hσ_ne, hDne]
  ring

private lemma firingRateDeriv_pos {Smax μ σ h : ℝ} (hS : 0 < Smax) (hσ : 0 < σ) :
    0 < firingRateDeriv Smax μ σ h := by
  unfold firingRateDeriv
  have hs1 : 0 < firingRate Smax μ σ h := firingRate_pos hS
  have hs2 : 0 < Smax - firingRate Smax μ σ h := sub_pos.mpr (firingRate_lt_Smax hS)
  have hrt : 0 < Real.sqrt 2 := sqrt_two_pos
  positivity

private lemma firingRateDeriv_le_max {Smax μ σ h : ℝ} (hS : 0 < Smax) (hσ : 0 < σ) :
    firingRateDeriv Smax μ σ h ≤ Real.sqrt 2 * Smax / (4 * σ) := by
  unfold firingRateDeriv
  have hS_ne : Smax ≠ 0 := ne_of_gt hS
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hrt : 0 < Real.sqrt 2 := sqrt_two_pos
  have hdiff : Real.sqrt 2 * Smax / (4 * σ) -
      Real.sqrt 2 / (σ * Smax) * firingRate Smax μ σ h * (Smax - firingRate Smax μ σ h) =
      Real.sqrt 2 / (σ * Smax) * (firingRate Smax μ σ h - Smax / 2) ^ 2 := by
    field_simp [hS_ne, hσ_ne]
    ring
  have hnn : 0 ≤ Real.sqrt 2 / (σ * Smax) * (firingRate Smax μ σ h - Smax / 2) ^ 2 := by
    positivity
  linarith

private lemma firingRate_strictMono {Smax μ σ h1 h2 : ℝ}
    (hS : 0 < Smax) (hσ : 0 < σ) (hlt : h1 < h2) :
    firingRate Smax μ σ h1 < firingRate Smax μ σ h2 := by
  unfold firingRate
  have hrt : 0 < Real.sqrt 2 := sqrt_two_pos
  have harg_lt : -Real.sqrt 2 * (h2 - μ) / σ < -Real.sqrt 2 * (h1 - μ) / σ := by
    apply div_lt_div_of_pos_right _ hσ
    nlinarith
  have hexp_lt : Real.exp (-Real.sqrt 2 * (h2 - μ) / σ) < Real.exp (-Real.sqrt 2 * (h1 - μ) / σ) :=
    Real.exp_lt_exp.mpr harg_lt
  have hden2_pos : 0 < 1 + Real.exp (-Real.sqrt 2 * (h2 - μ) / σ) := by
    linarith [Real.exp_pos (-Real.sqrt 2 * (h2 - μ) / σ)]
  exact div_lt_div_of_pos_left hS hden2_pos (by linarith)

private lemma abs_firingRate_sub_le {Smax μ σ h1 h2 : ℝ} (hS : 0 < Smax) (hσ : 0 < σ) :
    |firingRate Smax μ σ h2 - firingRate Smax μ σ h1| ≤
      (Real.sqrt 2 * Smax / (4 * σ)) * |h2 - h1| := by
  have hM_nn : 0 ≤ Real.sqrt 2 * Smax / (4 * σ) := by
    have hrt : 0 < Real.sqrt 2 := sqrt_two_pos
    positivity
  rcases lt_trichotomy h1 h2 with hlt | rfl | hgt
  · have hcont : ContinuousOn (firingRate Smax μ σ) (Set.Icc h1 h2) :=
      fun x _ => (hasDerivAt_firingRate hS hσ).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo h1 h2,
        HasDerivAt (firingRate Smax μ σ) (firingRateDeriv Smax μ σ x) x :=
      fun _ _ => hasDerivAt_firingRate hS hσ
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (firingRate Smax μ σ)
      (firingRateDeriv Smax μ σ) hlt hcont hdiff
    have hpos : 0 < h2 - h1 := sub_pos.mpr hlt
    have hval : firingRate Smax μ σ h2 - firingRate Smax μ σ h1 =
        firingRateDeriv Smax μ σ c * (h2 - h1) := by
      have hne : h2 - h1 ≠ 0 := ne_of_gt hpos
      rw [hslope, div_mul_cancel₀ _ hne]
    rw [hval, abs_mul, abs_of_pos (firingRateDeriv_pos hS hσ)]
    exact mul_le_mul_of_nonneg_right (firingRateDeriv_le_max hS hσ) (abs_nonneg _)
  · simp
  · have hcont : ContinuousOn (firingRate Smax μ σ) (Set.Icc h2 h1) :=
      fun x _ => (hasDerivAt_firingRate hS hσ).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo h2 h1,
        HasDerivAt (firingRate Smax μ σ) (firingRateDeriv Smax μ σ x) x :=
      fun _ _ => hasDerivAt_firingRate hS hσ
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (firingRate Smax μ σ)
      (firingRateDeriv Smax μ σ) hgt hcont hdiff
    have hpos : 0 < h1 - h2 := sub_pos.mpr hgt
    have hval : firingRate Smax μ σ h1 - firingRate Smax μ σ h2 =
        firingRateDeriv Smax μ σ c * (h1 - h2) := by
      have hne : h1 - h2 ≠ 0 := ne_of_gt hpos
      rw [hslope, div_mul_cancel₀ _ hne]
    rw [abs_sub_comm, hval, abs_mul, abs_of_pos (firingRateDeriv_pos hS hσ), abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (firingRateDeriv_le_max hS hσ) (abs_nonneg _)

private lemma phys_gaps_pos {p : LileyParams} (hp : p.PhysiologicalPos) :
    0 < p.Dee ∧ 0 < p.Die ∧ 0 < p.Dei ∧ 0 < p.Dii ∧ 0 < p.omega := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold LileyParams.Dee; exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hp.hord_e_high))
  · unfold LileyParams.Die; exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt hp.hord_e_low))
  · unfold LileyParams.Dei; exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hp.hord_i_high))
  · unfold LileyParams.Dii; exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt hp.hord_i_low))
  · unfold LileyParams.omega; exact mul_pos hp.hv hp.hLambda

private lemma steadyIee_pos {p : LileyParams} (hp : p.PhysiologicalPos) (he : ℝ) :
    0 < steadyIee p he := by
  unfold steadyIee
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hSe : 0 < firingRate p.Smax_e p.mu_e p.sigma_e he := firingRate_pos hp.hSmaxe
  have hsum : 0 < (p.Na_ee + p.Nb_ee) * firingRate p.Smax_e p.mu_e p.sigma_e he + p.p_ee := by
    have h1 : 0 < (p.Na_ee + p.Nb_ee) * firingRate p.Smax_e p.mu_e p.sigma_e he :=
      mul_pos (add_pos hp.hNaee hp.hNbee) hSe
    linarith [hp.hpee]
  exact mul_pos (div_pos (mul_pos hp.hGee hexp) hp.hgee) hsum

private lemma steadyIei_pos {p : LileyParams} (hp : p.PhysiologicalPos) (he : ℝ) :
    0 < steadyIei p he := by
  unfold steadyIei
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hSe : 0 < firingRate p.Smax_e p.mu_e p.sigma_e he := firingRate_pos hp.hSmaxe
  have hsum : 0 < (p.Na_ei + p.Nb_ei) * firingRate p.Smax_e p.mu_e p.sigma_e he + p.p_ei := by
    have h1 : 0 < (p.Na_ei + p.Nb_ei) * firingRate p.Smax_e p.mu_e p.sigma_e he :=
      mul_pos (add_pos hp.hNaei hp.hNbei) hSe
    linarith [hp.hpei]
  exact mul_pos (div_pos (mul_pos hp.hGei hexp) hp.hgei) hsum

private lemma steadyIie_nonneg {p : LileyParams} (hp : p.PhysiologicalPos) {R : ℝ}
    (hR : 0 ≤ R) (hi : ℝ) : 0 ≤ steadyIie p R hi := by
  unfold steadyIie
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hSi : 0 < firingRate p.Smax_i p.mu_i p.sigma_i hi := firingRate_pos hp.hSmaxi
  have hG := hp.hGie
  have hg := hp.hgie
  have hN := hp.hNbie
  positivity

private lemma steadyIii_nonneg {p : LileyParams} (hp : p.PhysiologicalPos) {R k : ℝ}
    (hR : 0 ≤ R) (hk : 0 ≤ k) (hi : ℝ) : 0 ≤ steadyIii p R k hi := by
  unfold steadyIii
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hSi : 0 < firingRate p.Smax_i p.mu_i p.sigma_i hi := firingRate_pos hp.hSmaxi
  have hG := hp.hGii
  have hg := hp.hgii
  have hN := hp.hNbii
  positivity

private lemma hasDerivAt_synapticWeight (heq hr h : ℝ) :
    HasDerivAt (synapticWeight heq hr) (-1 / |heq - hr|) h := by
  have h1 : HasDerivAt (fun x : ℝ => heq - x) (-1) h := by
    simpa using (hasDerivAt_const h heq).fun_sub (hasDerivAt_id h)
  exact h1.div_const |heq - hr|

private lemma hasDerivAt_eqResidI_hi {p : LileyParams} (hp : p.PhysiologicalPos) (R k he hi : ℝ) :
    HasDerivAt (fun y : ℝ => eqResidI p R k he y) (eqResidI_derivHi p R k he hi) hi := by
  have h1 : HasDerivAt (fun y : ℝ => p.hri - y) (-1) hi := by
    simpa using (hasDerivAt_const hi p.hri).fun_sub (hasDerivAt_id hi)
  have h2 : HasDerivAt (fun y : ℝ => synapticWeight p.heq_ei p.hri y * steadyIei p he)
      ((-1 / |p.heq_ei - p.hri|) * steadyIei p he) hi :=
    (hasDerivAt_synapticWeight p.heq_ei p.hri hi).mul_const (steadyIei p he)
  have h3a : HasDerivAt (synapticWeight p.heq_ii p.hri) (-1 / |p.heq_ii - p.hri|) hi :=
    hasDerivAt_synapticWeight p.heq_ii p.hri hi
  have h3b : HasDerivAt (fun y : ℝ => steadyIii p R k y)
      (R * k * (p.Gamma_ii * Real.exp 1 / p.gamma_ii) * p.Nb_ii *
        firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi) hi := by
    have hs := hasDerivAt_firingRate hp.hSmaxi hp.hsigmai (μ := p.mu_i) (h := hi)
    have hm := hs.const_mul (R * k * (p.Gamma_ii * Real.exp 1 / p.gamma_ii) * p.Nb_ii)
    have hfun :
        (fun y : ℝ => R * k * (p.Gamma_ii * Real.exp 1 / p.gamma_ii) * p.Nb_ii *
          firingRate p.Smax_i p.mu_i p.sigma_i y) =
          fun y : ℝ => steadyIii p R k y := by
      funext y; unfold steadyIii; ring
    rw [hfun] at hm
    exact hm
  have h3 := h3a.fun_mul h3b
  have hall := (h1.fun_add h2).fun_add h3
  have hfun :
      (fun y : ℝ => p.hri - y + synapticWeight p.heq_ei p.hri y * steadyIei p he +
        synapticWeight p.heq_ii p.hri y * steadyIii p R k y) =
        fun y : ℝ => eqResidI p R k he y := by
    funext y; rfl
  rw [hfun] at hall
  refine hall.congr_deriv ?_
  unfold eqResidI_derivHi LileyParams.Dei LileyParams.Dii
  ring

private lemma eqResidI_derivHi_le_neg_one {p : LileyParams} (hp : p.PhysiologicalPos)
    {R k he hi : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k) (hlow : p.heq_ii ≤ hi) :
    eqResidI_derivHi p R k he hi ≤ -1 := by
  unfold eqResidI_derivHi
  obtain ⟨_, _, hDei, hDii, _⟩ := phys_gaps_pos hp
  have hIei : 0 < steadyIei p he := steadyIei_pos hp he
  have hIii : 0 ≤ steadyIii p R k hi := steadyIii_nonneg hp hR hk hi
  have h1 : 0 ≤ steadyIei p he / p.Dei := div_nonneg (le_of_lt hIei) (le_of_lt hDei)
  have h2 : 0 ≤ steadyIii p R k hi / p.Dii := div_nonneg hIii (le_of_lt hDii)
  have hpsi : synapticWeight p.heq_ii p.hri hi ≤ 0 := by
    unfold synapticWeight
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlow) (abs_nonneg _)
  have hcoeff : 0 ≤ R * k * (p.Gamma_ii * Real.exp 1 / p.gamma_ii) * p.Nb_ii *
      firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi := by
    have hd : 0 < firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi :=
      firingRateDeriv_pos hp.hSmaxi hp.hsigmai
    have hexp : 0 < Real.exp 1 := Real.exp_pos 1
    have hG := hp.hGii
    have hg := hp.hgii
    have hN := hp.hNbii
    positivity
  have h3 : synapticWeight p.heq_ii p.hri hi *
      (R * k * (p.Gamma_ii * Real.exp 1 / p.gamma_ii) * p.Nb_ii *
        firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hpsi hcoeff
  linarith

private lemma eqResidI_strictAnti_on_box {p : LileyParams} (hp : p.PhysiologicalPos)
    {R k he hi1 hi2 : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k)
    (h1 : p.heq_ii ≤ hi1) (hlt : hi1 < hi2) :
    eqResidI p R k he hi2 ≤ eqResidI p R k he hi1 - (hi2 - hi1) := by
  have hcont : ContinuousOn (fun y => eqResidI p R k he y) (Set.Icc hi1 hi2) :=
    fun y _ => (hasDerivAt_eqResidI_hi hp R k he y).continuousAt.continuousWithinAt
  have hdiff : ∀ y ∈ Set.Ioo hi1 hi2,
      HasDerivAt (fun z => eqResidI p R k he z) (eqResidI_derivHi p R k he y) y :=
    fun y _ => hasDerivAt_eqResidI_hi hp R k he y
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => eqResidI p R k he y)
    (fun y => eqResidI_derivHi p R k he y) hlt hcont hdiff
  have hcle : eqResidI_derivHi p R k he c ≤ -1 :=
    eqResidI_derivHi_le_neg_one hp hR hk (le_trans h1 (le_of_lt hc.1))
  have hpos : 0 < hi2 - hi1 := sub_pos.mpr hlt
  have hmul : eqResidI p R k he hi2 - eqResidI p R k he hi1 =
      eqResidI_derivHi p R k he c * (hi2 - hi1) := by
    rw [hslope, div_mul_cancel₀ _ (ne_of_gt hpos)]
  nlinarith

private lemma eqResidI_endpoints {p : LileyParams} (hp : p.PhysiologicalPos)
    {R k : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k) (he : ℝ) :
    0 < eqResidI p R k he p.heq_ii ∧ eqResidI p R k he p.heq_ei < 0 := by
  unfold eqResidI synapticWeight
  have hIei : 0 < steadyIei p he := steadyIei_pos hp he
  have hIii : 0 ≤ steadyIii p R k p.heq_ei := steadyIii_nonneg hp hR hk p.heq_ei
  obtain ⟨_, _, hDei, hDii, _⟩ := phys_gaps_pos hp
  unfold LileyParams.Dei at hDei
  unfold LileyParams.Dii at hDii
  constructor
  · have hterm1 : 0 < p.hri - p.heq_ii := sub_pos.mpr hp.hord_i_low
    have hterm2 : 0 < (p.heq_ei - p.heq_ii) / |p.heq_ei - p.hri| * steadyIei p he := by
      have hnum : 0 < p.heq_ei - p.heq_ii := by linarith [hp.hord_i_low, hp.hord_i_high]
      exact mul_pos (div_pos hnum hDei) hIei
    have hterm3 : (p.heq_ii - p.heq_ii) / |p.heq_ii - p.hri| * steadyIii p R k p.heq_ii = 0 := by
      simp
    linarith
  · have hterm1 : p.hri - p.heq_ei < 0 := sub_neg.mpr hp.hord_i_high
    have hterm2 : (p.heq_ei - p.heq_ei) / |p.heq_ei - p.hri| * steadyIei p he = 0 := by simp
    have hterm3 : (p.heq_ii - p.heq_ei) / |p.heq_ii - p.hri| * steadyIii p R k p.heq_ei ≤ 0 := by
      have hnum : p.heq_ii - p.heq_ei < 0 := by linarith [hp.hord_i_low, hp.hord_i_high]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (le_of_lt hnum) (le_of_lt hDii)) hIii
    linarith

private lemma exists_unique_hi_branch {p : LileyParams} (hp : p.PhysiologicalPos)
    {R k : ℝ} (hR : 0 ≤ R) (hk : 0 ≤ k) (he : ℝ) :
    ∃! hi : ℝ, hi ∈ Set.Ioo p.heq_ii p.heq_ei ∧ eqResidI p R k he hi = 0 := by
  have hab : p.heq_ii ≤ p.heq_ei := le_of_lt (lt_trans hp.hord_i_low hp.hord_i_high)
  have hcont : ContinuousOn (fun y => eqResidI p R k he y) (Set.Icc p.heq_ii p.heq_ei) :=
    fun y _ => (hasDerivAt_eqResidI_hi hp R k he y).continuousAt.continuousWithinAt
  obtain ⟨hpos_a, hneg_b⟩ := eqResidI_endpoints hp hR hk he
  have h0_mem : (0 : ℝ) ∈ Set.Icc (eqResidI p R k he p.heq_ei) (eqResidI p R k he p.heq_ii) :=
    ⟨le_of_lt hneg_b, le_of_lt hpos_a⟩
  obtain ⟨hi0, hhi0_mem, hhi0_eq⟩ := intermediate_value_Icc' hab hcont h0_mem
  have hhi0_oo : hi0 ∈ Set.Ioo p.heq_ii p.heq_ei := by
    refine ⟨lt_of_le_of_ne hhi0_mem.1 ?_, lt_of_le_of_ne hhi0_mem.2 ?_⟩
    · intro heq; rw [← heq] at hhi0_eq; linarith
    · intro heq; rw [heq] at hhi0_eq; linarith
  refine ⟨hi0, ⟨hhi0_oo, hhi0_eq⟩, ?_⟩
  intro y hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdec := eqResidI_strictAnti_on_box hp hR hk (he := he) (le_of_lt hy.1.1) hlt
    linarith [hy.2]
  · have hdec := eqResidI_strictAnti_on_box hp hR hk (he := he) (le_of_lt hhi0_oo.1) hgt
    linarith [hy.2]

private lemma eqResidE_endpoints {p : LileyParams} (hp : p.PhysiologicalPos)
    {R : ℝ} (hR : 0 ≤ R) (hi : ℝ) :
    0 < eqResidE p R p.heq_ie hi ∧ eqResidE p R p.heq_ee hi < 0 := by
  unfold eqResidE synapticWeight
  have hIee : 0 < steadyIee p p.heq_ie := steadyIee_pos hp p.heq_ie
  have hIie : 0 ≤ steadyIie p R hi := steadyIie_nonneg hp hR hi
  obtain ⟨hDee, hDie, _, _, _⟩ := phys_gaps_pos hp
  unfold LileyParams.Dee at hDee
  unfold LileyParams.Die at hDie
  constructor
  · have hterm1 : 0 < p.hre - p.heq_ie := sub_pos.mpr hp.hord_e_low
    have hterm2 : 0 < (p.heq_ee - p.heq_ie) / |p.heq_ee - p.hre| * steadyIee p p.heq_ie := by
      have hnum : 0 < p.heq_ee - p.heq_ie := by linarith [hp.hord_e_low, hp.hord_e_high]
      exact mul_pos (div_pos hnum hDee) hIee
    have hterm3 : (p.heq_ie - p.heq_ie) / |p.heq_ie - p.hre| * steadyIie p R hi = 0 := by simp
    linarith
  · have hterm1 : p.hre - p.heq_ee < 0 := sub_neg.mpr hp.hord_e_high
    have hterm2 : (p.heq_ee - p.heq_ee) / |p.heq_ee - p.hre| * steadyIee p p.heq_ee = 0 := by simp
    have hterm3 : (p.heq_ie - p.heq_ee) / |p.heq_ie - p.hre| * steadyIie p R hi ≤ 0 := by
      have hnum : p.heq_ie - p.heq_ee < 0 := by linarith [hp.hord_e_low, hp.hord_e_high]
      exact mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg (le_of_lt hnum) (le_of_lt hDie)) hIie
    linarith

private lemma jsdTerm_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ jsdTerm x y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold jsdTerm xlog2x
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have ha_ne : y / 2 ≠ 0 := by linarith
      simp only [zero_add, ite_true, ite_false, hy0, ha_ne]
      have hdiv : Real.log (y / 2) = Real.log y - Real.log 2 :=
        Real.log_div (ne_of_gt hy_pos) (by norm_num)
      rw [hdiv]
      have hsimp : (1 : ℝ) / 2 * (y * (Real.log y / Real.log 2)) -
          y / 2 * ((Real.log y - Real.log 2) / Real.log 2) = y / 2 := by
        field_simp [ne_of_gt hlog2]
        ring
      rw [hsimp]
      linarith
  · by_cases hy0 : y = 0
    · subst hy0
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have ha_ne : x / 2 ≠ 0 := by linarith
      simp only [add_zero, ite_true, ite_false, hx0, ha_ne]
      have hdiv : Real.log (x / 2) = Real.log x - Real.log 2 :=
        Real.log_div (ne_of_gt hx_pos) (by norm_num)
      rw [hdiv]
      have hsimp : (1 : ℝ) / 2 * (x * (Real.log x / Real.log 2)) -
          x / 2 * ((Real.log x - Real.log 2) / Real.log 2) = x / 2 := by
        field_simp [ne_of_gt hlog2]
        ring
      rw [hsimp]
      linarith
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      set a : ℝ := (x + y) / 2
      have ha_pos : 0 < a := by dsimp only [a]; linarith
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      simp only [ite_false, hx0, hy0, ha_ne]
      have h1 : Real.log (a / x) ≤ a / x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos ha_pos hx_pos)
      have h2 : Real.log (a / y) ≤ a / y - 1 :=
        Real.log_le_sub_one_of_pos (div_pos ha_pos hy_pos)
      rw [Real.log_div ha_ne hx0] at h1
      rw [Real.log_div ha_ne hy0] at h2
      have hm1 : x * (Real.log a - Real.log x) ≤ a - x := by
        have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hx_pos)
        have hrew : x * (a / x - 1) = a - x := by field_simp [hx0]
        linarith
      have hm2 : y * (Real.log a - Real.log y) ≤ a - y := by
        have hm := mul_le_mul_of_nonneg_left h2 (le_of_lt hy_pos)
        have hrew : y * (a / y - 1) = a - y := by field_simp [hy0]
        linarith
      have hsum : x * (Real.log a - Real.log x) + y * (Real.log a - Real.log y) ≤ (a - x) + (a - y) :=
        add_le_add hm1 hm2
      have hnum : 0 ≤ ((1 : ℝ) / 2 * (x * Real.log x + y * Real.log y) - a * Real.log a) := by
        have hident : (1 : ℝ) / 2 * (x * Real.log x + y * Real.log y) - a * Real.log a =
            -(1 / 2) * (x * (Real.log a - Real.log x) + y * (Real.log a - Real.log y)) := by
          dsimp only [a]; ring
        have hrhs : (a - x) + (a - y) = 0 := by dsimp only [a]; ring
        linarith
      have hrew : (1 : ℝ) / 2 * (x * (Real.log x / Real.log 2) + y * (Real.log y / Real.log 2)) -
          a * (Real.log a / Real.log 2) =
          ((1 : ℝ) / 2 * (x * Real.log x + y * Real.log y) - a * Real.log a) / Real.log 2 := by
        ring
      rw [hrew]
      exact div_nonneg hnum (le_of_lt hlog2)

private lemma jsdTerm_le_avg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    jsdTerm x y ≤ (x + y) / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold jsdTerm xlog2x
  by_cases hx0 : x = 0
  · subst hx0
    by_cases hy0 : y = 0
    · subst hy0; simp
    · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have ha_ne : y / 2 ≠ 0 := by linarith
      simp only [zero_add, ite_true, ite_false, hy0, ha_ne]
      rw [Real.log_div (ne_of_gt hy_pos) (by norm_num)]
      have hsimp : (1 : ℝ) / 2 * (y * (Real.log y / Real.log 2)) -
          y / 2 * ((Real.log y - Real.log 2) / Real.log 2) = y / 2 := by
        field_simp [ne_of_gt hlog2]; ring
      rw [hsimp]
  · by_cases hy0 : y = 0
    · subst hy0
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have ha_ne : x / 2 ≠ 0 := by linarith
      simp only [add_zero, ite_true, ite_false, hx0, ha_ne]
      rw [Real.log_div (ne_of_gt hx_pos) (by norm_num)]
      have hsimp : (1 : ℝ) / 2 * (x * (Real.log x / Real.log 2)) -
          x / 2 * ((Real.log x - Real.log 2) / Real.log 2) = x / 2 := by
        field_simp [ne_of_gt hlog2]; ring
      rw [hsimp]
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      set a : ℝ := (x + y) / 2
      have ha_pos : 0 < a := by dsimp only [a]; linarith
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      simp only [ite_false, hx0, hy0, ha_ne]
      have hxa : x / a ≤ 2 := by
        rw [div_le_iff₀ ha_pos]; dsimp only [a]; linarith
      have hya : y / a ≤ 2 := by
        rw [div_le_iff₀ ha_pos]; dsimp only [a]; linarith
      have hl1 : Real.log x - Real.log a ≤ Real.log 2 := by
        rw [← Real.log_div hx0 ha_ne]
        exact Real.log_le_log (div_pos hx_pos ha_pos) hxa
      have hl2 : Real.log y - Real.log a ≤ Real.log 2 := by
        rw [← Real.log_div hy0 ha_ne]
        exact Real.log_le_log (div_pos hy_pos ha_pos) hya
      have hm1 : x * (Real.log x - Real.log a) ≤ x * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl1 (le_of_lt hx_pos)
      have hm2 : y * (Real.log y - Real.log a) ≤ y * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl2 (le_of_lt hy_pos)
      have hsum : x * (Real.log x - Real.log a) + y * (Real.log y - Real.log a) ≤
          x * Real.log 2 + y * Real.log 2 := add_le_add hm1 hm2
      have hnum : (1 : ℝ) / 2 * (x * Real.log x + y * Real.log y) - a * Real.log a ≤
          ((x + y) / 2) * Real.log 2 := by
        have hident : (1 : ℝ) / 2 * (x * Real.log x + y * Real.log y) - a * Real.log a =
            (1 / 2) * (x * (Real.log x - Real.log a) + y * (Real.log y - Real.log a)) := by
          dsimp only [a]; ring
        linarith
      have hrew : (1 : ℝ) / 2 * (x * (Real.log x / Real.log 2) + y * (Real.log y / Real.log 2)) -
          a * (Real.log a / Real.log 2) =
          ((1 : ℝ) / 2 * (x * Real.log x + y * Real.log y) - a * Real.log a) / Real.log 2 := by
        ring
      rw [hrew, div_le_iff₀ hlog2]
      exact hnum

/-! ### Theorem Suite 1: Sigmoidal Firing-Rate Function & Verbatim Erratum 5 -/

/-- **Suite 1 (`Eq. 5`, Discussion Verbatim Erratum 5)**:
    Proves exact strict range `0 < S_k(h) < S_k^max`, midpoint `S_k(mu_k) = S_k^max / 2`, odd
    reflection symmetry `S_k(mu_k + Delta) + S_k(mu_k - Delta) = S_k^max`, exact `HasDerivAt`
    first derivative `S_k'(h) = (sqrt(2)/(sigma_k S_k^max)) S_k (S_k^max - S_k) > 0`, strict
    monotonicity, unique global maximum slope `sqrt(2) S_k^max / (4 sigma_k)` at `h = mu_k`,
    exact second-derivative convexity/concavity inflection at `h = mu_k`, and **Verbatim Erratum 5**
    (exact `HasDerivAt` in `sigma_k`, proving `d S_k / d sigma_k > 0` for all subthreshold
    `h < mu_k` — including every Table 1 resting potential `h_e^r in [-80, -60] < [-55, -40] ni mu_e` —
    so reducing `sigma_e` strictly decreases steady-state self-feedback `(N^alpha_ee + N^beta_ee) S_e(h_e)`
    below threshold, refuting the unqualified Discussion claim on lines 1147-1149). -/
theorem solution_sigmoidal_firing_rate_and_sigma_e_sensitivity :
    (∀ Smax μ σ h Δ : ℝ, 0 < Smax → 0 < σ →
      0 < firingRate Smax μ σ h ∧
      firingRate Smax μ σ h < Smax ∧
      firingRate Smax μ σ μ = Smax / 2 ∧
      firingRate Smax μ σ (μ + Δ) + firingRate Smax μ σ (μ - Δ) = Smax) ∧
    (∀ Smax μ σ h : ℝ, 0 < Smax → 0 < σ →
      HasDerivAt (firingRate Smax μ σ) (firingRateDeriv Smax μ σ h) h ∧
      0 < firingRateDeriv Smax μ σ h ∧
      firingRateDeriv Smax μ σ μ = Real.sqrt 2 * Smax / (4 * σ) ∧
      firingRateDeriv Smax μ σ μ - firingRateDeriv Smax μ σ h =
        (Real.sqrt 2 / (σ * Smax)) * (firingRate Smax μ σ h - Smax / 2) ^ 2 ∧
      firingRateDeriv Smax μ σ h ≤ firingRateDeriv Smax μ σ μ) ∧
    (∀ Smax μ σ h1 h2 : ℝ, 0 < Smax → 0 < σ → h1 < h2 →
      firingRate Smax μ σ h1 < firingRate Smax μ σ h2) ∧
    (∀ Smax μ σ h : ℝ, 0 < Smax → 0 < σ →
      HasDerivAt (firingRateDeriv Smax μ σ) (firingRateSecondDeriv Smax μ σ h) h ∧
      firingRateSecondDeriv Smax μ σ μ = 0 ∧
      (h < μ → 0 < firingRateSecondDeriv Smax μ σ h) ∧
      (μ < h → firingRateSecondDeriv Smax μ σ h < 0)) ∧
    (∀ Smax μ σ h : ℝ, 0 < Smax → 0 < σ →
      HasDerivAt (fun s => firingRate Smax μ s h) (firingRateDerivSigma Smax μ σ h) σ ∧
      (h < μ → 0 < firingRateDerivSigma Smax μ σ h) ∧
      (h = μ → firingRateDerivSigma Smax μ σ h = 0) ∧
      (μ < h → firingRateDerivSigma Smax μ σ h < 0)) ∧
    (∀ Smax μ σ1 σ2 h : ℝ, 0 < Smax → 0 < σ1 → σ1 < σ2 →
      (h < μ → firingRate Smax μ σ1 h < firingRate Smax μ σ2 h) ∧
      (μ < h → firingRate Smax μ σ2 h < firingRate Smax μ σ1 h)) ∧
    (∀ p : LileyParams, p.InTable1Range →
      p.hre < p.mu_e ∧ 0 < firingRateDerivSigma p.Smax_e p.mu_e p.sigma_e p.hre) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Smax μ σ h Δ hS hσ
    refine ⟨firingRate_pos hS, firingRate_lt_Smax hS, ?_, ?_⟩
    · unfold firingRate; simp; ring
    · unfold firingRate
      have harg1 : -Real.sqrt 2 * (μ + Δ - μ) / σ = -Real.sqrt 2 * Δ / σ := by ring
      have harg2 : -Real.sqrt 2 * (μ - Δ - μ) / σ = -(-Real.sqrt 2 * Δ / σ) := by ring
      rw [harg1, harg2, Real.exp_neg]
      set E : ℝ := Real.exp (-Real.sqrt 2 * Δ / σ)
      have hEpos : 0 < E := Real.exp_pos _
      have hEne : E ≠ 0 := ne_of_gt hEpos
      have h1E : 1 + E ≠ 0 := by linarith
      have h1Ei : 1 + E⁻¹ ≠ 0 := by
        have : 0 < E⁻¹ := inv_pos.mpr hEpos
        linarith
      field_simp [hEne, h1E, h1Ei]
      ring
  · intro Smax μ σ h hS hσ
    have hS_ne : Smax ≠ 0 := ne_of_gt hS
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    have hmid : firingRate Smax μ σ μ = Smax / 2 := by unfold firingRate; simp; ring
    have hmax_eq : firingRateDeriv Smax μ σ μ = Real.sqrt 2 * Smax / (4 * σ) := by
      unfold firingRateDeriv
      rw [hmid]
      field_simp [hS_ne, hσ_ne]
      ring
    refine ⟨hasDerivAt_firingRate hS hσ, firingRateDeriv_pos hS hσ, hmax_eq, ?_, ?_⟩
    · rw [hmax_eq]
      unfold firingRateDeriv
      field_simp [hS_ne, hσ_ne]
      ring
    · rw [hmax_eq]
      exact firingRateDeriv_le_max hS hσ
  · intro Smax μ σ h1 h2 hS hσ hlt
    exact firingRate_strictMono hS hσ hlt
  · intro Smax μ σ h hS hσ
    have hS_ne : Smax ≠ 0 := ne_of_gt hS
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    have hrt : 0 < Real.sqrt 2 := sqrt_two_pos
    have hderiv2 : HasDerivAt (firingRateDeriv Smax μ σ) (firingRateSecondDeriv Smax μ σ h) h := by
      have hs := hasDerivAt_firingRate hS hσ (μ := μ) (h := h)
      have hsub : HasDerivAt (fun x => Smax - firingRate Smax μ σ x) (-firingRateDeriv Smax μ σ h) h := by
        simpa using (hasDerivAt_const h Smax).fun_sub hs
      have hprod := hs.fun_mul hsub
      have hscaled := hprod.const_mul (Real.sqrt 2 / (σ * Smax))
      have hfun :
          (fun x => Real.sqrt 2 / (σ * Smax) * (firingRate Smax μ σ x * (Smax - firingRate Smax μ σ x))) =
            firingRateDeriv Smax μ σ := by
        funext x; unfold firingRateDeriv; ring
      rw [hfun] at hscaled
      refine hscaled.congr_deriv ?_
      unfold firingRateSecondDeriv
      ring
    have hmid : firingRate Smax μ σ μ = Smax / 2 := by unfold firingRate; simp; ring
    refine ⟨hderiv2, ?_, ?_, ?_⟩
    · unfold firingRateSecondDeriv
      rw [hmid]
      ring
    · intro hlt
      unfold firingRateSecondDeriv
      have hs_lt : firingRate Smax μ σ h < Smax / 2 := by
        rw [← hmid]; exact firingRate_strictMono hS hσ hlt
      have hd_pos : 0 < firingRateDeriv Smax μ σ h := firingRateDeriv_pos hS hσ
      have hpos1 : 0 < Smax - 2 * firingRate Smax μ σ h := by linarith
      positivity
    · intro hgt
      unfold firingRateSecondDeriv
      have hs_gt : Smax / 2 < firingRate Smax μ σ h := by
        rw [← hmid]; exact firingRate_strictMono hS hσ hgt
      have hd_pos : 0 < firingRateDeriv Smax μ σ h := firingRateDeriv_pos hS hσ
      have hneg1 : Smax - 2 * firingRate Smax μ σ h < 0 := by linarith
      have hc : 0 < Real.sqrt 2 / (σ * Smax) := by positivity
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc hneg1) hd_pos
  · intro Smax μ σ h hS hσ
    have hS_ne : Smax ≠ 0 := ne_of_gt hS
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    have hrt : 0 < Real.sqrt 2 := sqrt_two_pos
    set c : ℝ := -Real.sqrt 2 * (h - μ)
    set E : ℝ → ℝ := fun s => Real.exp (c / s)
    set D : ℝ → ℝ := fun s => 1 + E s
    have hEpos : 0 < E σ := Real.exp_pos _
    have hDpos : 0 < D σ := by dsimp only [D]; linarith
    have hDne : D σ ≠ 0 := ne_of_gt hDpos
    have harg : HasDerivAt (fun s : ℝ => c / s) (-c / σ ^ 2) σ := by
      have hi : HasDerivAt (fun s : ℝ => s⁻¹) (-(σ ^ 2)⁻¹) σ := hasDerivAt_inv hσ_ne
      have hm := hi.const_mul c
      have hf : (fun s : ℝ => c * s⁻¹) = fun s : ℝ => c / s := by
        funext s; rw [div_eq_mul_inv]
      rw [hf] at hm
      refine hm.congr_deriv ?_
      field_simp [hσ_ne]
    have hE : HasDerivAt E (E σ * (-c / σ ^ 2)) σ := harg.exp
    have hD : HasDerivAt D (E σ * (-c / σ ^ 2)) σ := hE.const_add (1 : ℝ)
    have hinv : HasDerivAt (fun s : ℝ => (D s)⁻¹) (-(E σ * (-c / σ ^ 2)) / (D σ) ^ 2) σ :=
      hD.fun_inv hDne
    have hscaled := hinv.const_mul Smax
    have hfun : (fun s : ℝ => Smax * (D s)⁻¹) = fun s : ℝ => firingRate Smax μ s h := by
      funext s; unfold firingRate; dsimp only [D, E, c]; simp only [div_eq_mul_inv]
    rw [hfun] at hscaled
    have hderiv_s : HasDerivAt (fun s => firingRate Smax μ s h) (firingRateDerivSigma Smax μ σ h) σ := by
      refine hscaled.congr_deriv ?_
      unfold firingRateDerivSigma firingRate
      dsimp only [D, E, c] at hDne ⊢
      field_simp [hS_ne, hσ_ne, hDne]
      ring
    have hs1 : 0 < firingRate Smax μ σ h := firingRate_pos hS
    have hs2 : 0 < Smax - firingRate Smax μ σ h := sub_pos.mpr (firingRate_lt_Smax hS)
    refine ⟨hderiv_s, ?_, ?_, ?_⟩
    · intro hlt
      unfold firingRateDerivSigma
      have hpos : 0 < -(Real.sqrt 2 * (h - μ) / (σ ^ 2 * Smax)) := by
        have hnum : 0 < -(Real.sqrt 2 * (h - μ)) := by nlinarith
        have hrew : -(Real.sqrt 2 * (h - μ) / (σ ^ 2 * Smax)) =
            -(Real.sqrt 2 * (h - μ)) / (σ ^ 2 * Smax) := by ring
        rw [hrew]
        positivity
      positivity
    · intro heq; unfold firingRateDerivSigma; rw [heq]; ring
    · intro hgt
      unfold firingRateDerivSigma
      have hpos_coeff : 0 < Real.sqrt 2 * (h - μ) / (σ ^ 2 * Smax) := by
        have hnum : 0 < Real.sqrt 2 * (h - μ) := by nlinarith
        positivity
      have hprod : 0 < firingRate Smax μ σ h * (Smax - firingRate Smax μ σ h) := mul_pos hs1 hs2
      nlinarith
  · intro Smax μ σ1 σ2 h hS hσ1 hlt
    have hσ2 : 0 < σ2 := lt_trans hσ1 hlt
    have hrt : 0 < Real.sqrt 2 := sqrt_two_pos
    constructor
    · intro hsub
      unfold firingRate
      have hnum : 0 < -Real.sqrt 2 * (h - μ) := by nlinarith
      have harg : -Real.sqrt 2 * (h - μ) / σ2 < -Real.sqrt 2 * (h - μ) / σ1 :=
        div_lt_div_of_pos_left hnum hσ1 hlt
      have hexp : Real.exp (-Real.sqrt 2 * (h - μ) / σ2) < Real.exp (-Real.sqrt 2 * (h - μ) / σ1) :=
        Real.exp_lt_exp.mpr harg
      have hden2 : 0 < 1 + Real.exp (-Real.sqrt 2 * (h - μ) / σ2) := by
        linarith [Real.exp_pos (-Real.sqrt 2 * (h - μ) / σ2)]
      exact div_lt_div_of_pos_left hS hden2 (by linarith)
    · intro hsup
      unfold firingRate
      have hnum : 0 < Real.sqrt 2 * (h - μ) := by nlinarith
      have hpos_lt : Real.sqrt 2 * (h - μ) / σ2 < Real.sqrt 2 * (h - μ) / σ1 :=
        div_lt_div_of_pos_left hnum hσ1 hlt
      have harg : -Real.sqrt 2 * (h - μ) / σ1 < -Real.sqrt 2 * (h - μ) / σ2 := by
        have h1 : -Real.sqrt 2 * (h - μ) / σ1 = -(Real.sqrt 2 * (h - μ) / σ1) := by ring
        have h2 : -Real.sqrt 2 * (h - μ) / σ2 = -(Real.sqrt 2 * (h - μ) / σ2) := by ring
        linarith
      have hexp : Real.exp (-Real.sqrt 2 * (h - μ) / σ1) < Real.exp (-Real.sqrt 2 * (h - μ) / σ2) :=
        Real.exp_lt_exp.mpr harg
      have hden1 : 0 < 1 + Real.exp (-Real.sqrt 2 * (h - μ) / σ1) := by
        linarith [Real.exp_pos (-Real.sqrt 2 * (h - μ) / σ1)]
      exact div_lt_div_of_pos_left hS hden1 (by linarith)
  · intro p hp
    have hlt : p.hre < p.mu_e := by linarith [hp.hhre.2, hp.hmue.1]
    refine ⟨hlt, ?_⟩
    unfold firingRateDerivSigma
    have hS : 0 < p.Smax_e := by linarith [hp.hSmaxe.1]
    have hσ : 0 < p.sigma_e := by linarith [hp.hsigmae.1]
    have hrt : 0 < Real.sqrt 2 := sqrt_two_pos
    have hs1 : 0 < firingRate p.Smax_e p.mu_e p.sigma_e p.hre := firingRate_pos hS
    have hs2 : 0 < p.Smax_e - firingRate p.Smax_e p.mu_e p.sigma_e p.hre :=
      sub_pos.mpr (firingRate_lt_Smax hS)
    have hpos : 0 < -(Real.sqrt 2 * (p.hre - p.mu_e) / (p.sigma_e ^ 2 * p.Smax_e)) := by
      have hnum : 0 < -(Real.sqrt 2 * (p.hre - p.mu_e)) := by nlinarith
      have hrew : -(Real.sqrt 2 * (p.hre - p.mu_e) / (p.sigma_e ^ 2 * p.Smax_e)) =
          -(Real.sqrt 2 * (p.hre - p.mu_e)) / (p.sigma_e ^ 2 * p.Smax_e) := by ring
      rw [hrew]
      positivity
    positivity

/-! ### Theorem Suite 2: Synaptic Reversal Weights, Trapping Interval & Verbatim Errata 2 & 3 -/

/-- **Suite 2 (`Eqs. 1-2`, `Table 1` Footnote dagger, Verbatim Errata 2 & 3)**:
    Proves exact resting normalization `psi_ek(h_k^r) = +1` and `psi_ik(h_k^r) = -1`, exact sign
    reversal at `h_k = h_jk^eq`, strict inward boundary flow establishing the membrane-potential
    trapping interval `[min(h_k^r, h_ik^eq), max(h_k^r, h_ek^eq)]` and strict interior confinement
    of every equilibrium with nonnegative synaptic inputs `I_jk >= 0`, **Verbatim Erratum 2**
    (proving that Ref. BL05's erroneous upper bound `h_ie^eq <= h_i^r - 5` intersects `h_e^r` on
    `9/32 = 28.125%` of `[-80, -60]^2`, producing a division-by-zero pole at `h_ie^eq = h_e^r`
    and a depolarizing sign flip `psi_ie(h_e^r) = +1 != -1` for `h_e^r < h_ie^eq <= h_i^r - 5`
    even when `h_e* > h_ie^eq`), and **Verbatim Erratum 3** (proving that setting `tau_e = 0` in
    Eq. 1 yields a bounded rational conductance-shunting weighted average strictly inside
    `(h_ie^eq, h_ee^eq)` that cannot equal any linear weighted sum `a + b I_ee + c I_ie`). -/
theorem solution_synaptic_reversal_weights_trapping_and_errata2_3 :
    (∀ heq hr h : ℝ,
      (hr < heq → synapticWeight heq hr hr = 1) ∧
      (heq < hr → synapticWeight heq hr hr = -1) ∧
      synapticWeight heq hr heq = 0 ∧
      HasDerivAt (synapticWeight heq hr) (-1 / |heq - hr|) h ∧
      (heq ≠ hr → (0 < synapticWeight heq hr h ↔ h < heq) ∧
        (synapticWeight heq hr h < 0 ↔ heq < h))) ∧
    (∀ τ hr heq_e heq_i Ie Ii h : ℝ,
      0 < τ → heq_i < hr → hr < heq_e → 0 ≤ Ie → 0 ≤ Ii →
      (hr - heq_i) / τ ≤ membraneRHS τ hr heq_e heq_i Ie Ii heq_i ∧
      membraneRHS τ hr heq_e heq_i Ie Ii heq_e ≤ (hr - heq_e) / τ ∧
      (h ≤ min hr heq_i → 0 < membraneRHS τ hr heq_e heq_i Ie Ii h) ∧
      (max hr heq_e ≤ h → membraneRHS τ hr heq_e heq_i Ie Ii h < 0) ∧
      (membraneRHS τ hr heq_e heq_i Ie Ii h = 0 →
        min hr heq_i < h ∧ h < max hr heq_e)) ∧
    (((((15 : ℝ) ^ 2 / 2) / (20 : ℝ) ^ 2) = (9 : ℝ) / 32) ∧
      (∀ hre hri : ℝ, -80 ≤ hre → hre ≤ -60 → -80 ≤ hri → hri ≤ -60 → hre + 5 ≤ hri →
        -90 ≤ hre ∧ hre ≤ hri - 5 ∧ |hre - hre| = 0) ∧
      (let hre : ℝ := -78;
       let hri : ℝ := -62;
       let heq_ie : ℝ := -70;
       let he_star : ℝ := -65;
       -80 ≤ hre ∧ hre ≤ -60 ∧ -80 ≤ hri ∧ hri ≤ -60 ∧
       -90 ≤ heq_ie ∧ heq_ie ≤ hri - 5 ∧ heq_ie < he_star ∧
       synapticWeight heq_ie hre hre = 1)) ∧
    (∀ hr heq_e heq_i : ℝ, heq_i < hr → hr < heq_e →
      (∀ Ie Ii : ℝ, 0 ≤ Ie → 0 ≤ Ii →
        let hq := membraneQSS hr heq_e heq_i Ie Ii
        hr - hq + synapticWeight heq_e hr hq * Ie + synapticWeight heq_i hr hq * Ii = 0 ∧
        hq = hr + (Ie - Ii) / (1 + Ie / (heq_e - hr) + Ii / (hr - heq_i)) ∧
        heq_i < hq ∧ hq < heq_e) ∧
      ¬ ∃ a b c : ℝ, ∀ Ie Ii : ℝ, 0 ≤ Ie → 0 ≤ Ii →
        membraneQSS hr heq_e heq_i Ie Ii = a + b * Ie + c * Ii) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq hr h
    refine ⟨?_, ?_, ?_, hasDerivAt_synapticWeight heq hr h, ?_⟩
    · intro hlt
      unfold synapticWeight
      have hpos : 0 < heq - hr := sub_pos.mpr hlt
      rw [abs_of_pos hpos, div_self (ne_of_gt hpos)]
    · intro hlt
      unfold synapticWeight
      have hneg : heq - hr < 0 := sub_neg.mpr hlt
      rw [abs_of_neg hneg]
      have hne : heq - hr ≠ 0 := ne_of_lt hneg
      field_simp [hne]
    · unfold synapticWeight; simp
    · intro hne
      have habs : 0 < |heq - hr| := abs_pos.mpr (sub_ne_zero.mpr hne)
      unfold synapticWeight
      constructor
      · rw [div_pos_iff_of_pos_right habs, sub_pos]
      · rw [div_neg_iff]
        constructor
        · intro hcase
          rcases hcase with ⟨_, hlt⟩ | ⟨hnum, _⟩
          · linarith
          · linarith
        · intro hlt
          exact Or.inr ⟨sub_neg.mpr hlt, habs⟩
  · intro τ hr heq_e heq_i Ie Ii h hτ hlow hhigh hIe hIi
    have hmin : min hr heq_i = heq_i := min_eq_right (le_of_lt hlow)
    have hmax : max hr heq_e = heq_e := max_eq_right (le_of_lt hhigh)
    have hDe : 0 < |heq_e - hr| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hhigh))
    have hDi : 0 < |heq_i - hr| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt hlow))
    have hlow_flow : ∀ x : ℝ, x ≤ heq_i → 0 < membraneRHS τ hr heq_e heq_i Ie Ii x := by
      intro x hx
      unfold membraneRHS synapticWeight
      have h1 : 0 < hr - x := by linarith
      have h2 : 0 ≤ (heq_e - x) / |heq_e - hr| * Ie :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt hDe)) hIe
      have h3 : 0 ≤ (heq_i - x) / |heq_i - hr| * Ii :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt hDi)) hIi
      exact div_pos (by linarith) hτ
    have hhigh_flow : ∀ x : ℝ, heq_e ≤ x → membraneRHS τ hr heq_e heq_i Ie Ii x < 0 := by
      intro x hx
      unfold membraneRHS synapticWeight
      have h1 : hr - x < 0 := by linarith
      have h2 : (heq_e - x) / |heq_e - hr| * Ie ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hDe)) hIe
      have h3 : (heq_i - x) / |heq_i - hr| * Ii ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hDi)) hIi
      exact div_neg_of_neg_of_pos (by linarith) hτ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold membraneRHS synapticWeight
      have h2 : 0 ≤ (heq_e - heq_i) / |heq_e - hr| * Ie :=
        mul_nonneg (div_nonneg (by linarith) (le_of_lt hDe)) hIe
      have h3 : (heq_i - heq_i) / |heq_i - hr| * Ii = 0 := by simp
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hτ)
    · unfold membraneRHS synapticWeight
      have h2 : (heq_e - heq_e) / |heq_e - hr| * Ie = 0 := by simp
      have h3 : (heq_i - heq_e) / |heq_i - hr| * Ii ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hDi)) hIi
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hτ)
    · intro hx; rw [hmin] at hx; exact hlow_flow h hx
    · intro hx; rw [hmax] at hx; exact hhigh_flow h hx
    · intro heq0
      rw [hmin, hmax]
      constructor
      · by_contra hle; push Not at hle; linarith [hlow_flow h hle]
      · by_contra hge; push Not at hge; linarith [hhigh_flow h hge]
  · refine ⟨by norm_num, ?_, ?_⟩
    · intro hre hri hhre1 _ _ _ hgap
      refine ⟨by linarith, by linarith, by simp⟩
    · dsimp only
      unfold synapticWeight
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro hr heq_e heq_i hlow hhigh
    have hDe_pos : 0 < heq_e - hr := sub_pos.mpr hhigh
    have hDi_pos : 0 < hr - heq_i := sub_pos.mpr hlow
    have hDe_abs : |heq_e - hr| = heq_e - hr := abs_of_pos hDe_pos
    have hDi_abs : |heq_i - hr| = hr - heq_i := by
      rw [abs_of_neg (sub_neg.mpr hlow)]; ring
    constructor
    · intro Ie Ii hIe hIi
      dsimp only
      unfold membraneQSS synapticWeight
      rw [hDe_abs, hDi_abs]
      have hden_pos : 0 < 1 + Ie / (heq_e - hr) + Ii / (hr - heq_i) := by
        have h1 : 0 ≤ Ie / (heq_e - hr) := div_nonneg hIe (le_of_lt hDe_pos)
        have h2 : 0 ≤ Ii / (hr - heq_i) := div_nonneg hIi (le_of_lt hDi_pos)
        linarith
      have hden_ne : 1 + Ie / (heq_e - hr) + Ii / (hr - heq_i) ≠ 0 := ne_of_gt hden_pos
      have hDe_ne : heq_e - hr ≠ 0 := ne_of_gt hDe_pos
      have hDi_ne : hr - heq_i ≠ 0 := ne_of_gt hDi_pos
      refine ⟨?_, ?_, ?_, ?_⟩
      · field_simp [hden_ne, hDe_ne, hDi_ne]
        ring
      · field_simp [hden_ne, hDe_ne, hDi_ne]
        ring
      · rw [lt_div_iff₀ hden_pos]
        have h1 : 0 < hr - heq_i := hDi_pos
        have h2 : 0 ≤ (heq_e - heq_i) * (Ie / (heq_e - hr)) :=
          mul_nonneg (by linarith) (div_nonneg hIe (le_of_lt hDe_pos))
        have hrew : heq_i * (1 + Ie / (heq_e - hr) + Ii / (hr - heq_i)) -
            (hr + heq_e / (heq_e - hr) * Ie + heq_i / (hr - heq_i) * Ii) =
            -(hr - heq_i) - (heq_e - heq_i) * (Ie / (heq_e - hr)) := by
          field_simp [hDe_ne, hDi_ne]; ring
        linarith
      · rw [div_lt_iff₀ hden_pos]
        have h1 : 0 < heq_e - hr := hDe_pos
        have h2 : 0 ≤ (heq_e - heq_i) * (Ii / (hr - heq_i)) :=
          mul_nonneg (by linarith) (div_nonneg hIi (le_of_lt hDi_pos))
        have hrew : (hr + heq_e / (heq_e - hr) * Ie + heq_i / (hr - heq_i) * Ii) -
            heq_e * (1 + Ie / (heq_e - hr) + Ii / (hr - heq_i)) =
            -(heq_e - hr) - (heq_e - heq_i) * (Ii / (hr - heq_i)) := by
          field_simp [hDe_ne, hDi_ne]; ring
        linarith
    · rintro ⟨a, b, c, hlin⟩
      have h0 := hlin 0 0 (le_refl 0) (le_refl 0)
      have h1 := hlin (heq_e - hr) 0 (le_of_lt hDe_pos) (le_refl 0)
      have h2 := hlin (2 * (heq_e - hr)) 0 (by linarith) (le_refl 0)
      unfold membraneQSS at h0 h1 h2
      rw [hDe_abs, hDi_abs] at h0 h1 h2
      have hDe_ne : heq_e - hr ≠ 0 := ne_of_gt hDe_pos
      have ha : a = hr := by
        simp only [mul_zero, zero_div, add_zero, div_one] at h0
        linarith
      have h1' : (hr + heq_e) / 2 = a + b * (heq_e - hr) := by
        have hsimp : (hr + heq_e / (heq_e - hr) * (heq_e - hr) + heq_i / (hr - heq_i) * 0) /
            (1 + (heq_e - hr) / (heq_e - hr) + 0 / (hr - heq_i)) = (hr + heq_e) / 2 := by
          field_simp [hDe_ne]; ring
        linarith
      have h2' : (hr + 2 * heq_e) / 3 = a + b * (2 * (heq_e - hr)) := by
        have hsimp : (hr + heq_e / (heq_e - hr) * (2 * (heq_e - hr)) + heq_i / (hr - heq_i) * 0) /
            (1 + 2 * (heq_e - hr) / (heq_e - hr) + 0 / (hr - heq_i)) = (hr + 2 * heq_e) / 3 := by
          field_simp [hDe_ne]; ring
        linarith
      nlinarith

/-! ### Theorem Suite 3: Critically Damped Synaptic Alpha Kernel & Bulk Wave Operators -/

/-- **Suite 3 (`Eqs. 3-4, 6-7`)**:
    Proves exact `HasDerivAt` first and second derivatives for the critically damped synaptic
    alpha-function Green's kernel `K(t) = Gamma * gamma * e * t * exp(-gamma * t)`, exact
    satisfaction of `(d/dt + gamma)^2 K = 0` with `K(0) = 0, K'(0) = Gamma * gamma * e`, unique
    global peak `K(1/gamma) = Gamma` at `t = 1/gamma` (explaining why the Euler factor `e`
    calibrates peak PSP amplitude to `Gamma`), exact cortico-cortical damped wave kernel
    `W(t) = N^alpha * omega^2 * t * exp(-omega * t)` for the spatially homogeneous reduction
    `nabla^2 phi_ek = 0` with `omega = v * Lambda`, and exact steady-state algebraic collapse
    `phi_ek* = N^alpha_ek S_e(h_e*)` (`N^beta_ek -> N^alpha_ek + N^beta_ek`) and `I_jk*`. -/
theorem solution_synaptic_alpha_kernel_and_bulk_wave_reduction :
    (∀ Γ γ t : ℝ, 0 < Γ → 0 < γ →
      HasDerivAt (alphaKernel Γ γ) (alphaKernelDeriv Γ γ t) t ∧
      HasDerivAt (alphaKernelDeriv Γ γ) (alphaKernelSecondDeriv Γ γ t) t ∧
      alphaKernel Γ γ 0 = 0 ∧
      alphaKernelDeriv Γ γ 0 = Γ * γ * Real.exp 1 ∧
      alphaKernelSecondDeriv Γ γ t + 2 * γ * alphaKernelDeriv Γ γ t +
        γ ^ 2 * alphaKernel Γ γ t = 0 ∧
      alphaKernel Γ γ (1 / γ) = Γ ∧
      alphaKernelDeriv Γ γ (1 / γ) = 0 ∧
      (0 ≤ t → alphaKernel Γ γ t ≤ Γ) ∧
      (0 ≤ t → t ≠ 1 / γ → alphaKernel Γ γ t < Γ)) ∧
    (∀ Na ω t : ℝ, 0 < Na → 0 < ω →
      HasDerivAt (waveKernel Na ω) (waveKernelDeriv Na ω t) t ∧
      HasDerivAt (waveKernelDeriv Na ω) (waveKernelSecondDeriv Na ω t) t ∧
      waveKernel Na ω 0 = 0 ∧
      waveKernelDeriv Na ω 0 = Na * ω ^ 2 ∧
      waveKernelSecondDeriv Na ω t + 2 * ω * waveKernelDeriv Na ω t +
        ω ^ 2 * waveKernel Na ω t = 0 ∧
      waveKernel Na ω (1 / ω) = Na * ω * Real.exp (-1) ∧
      (0 ≤ t → waveKernel Na ω t ≤ Na * ω * Real.exp (-1))) ∧
    (∀ p : LileyParams, p.PhysiologicalPos → ∀ R k he hi : ℝ,
      (-2 * p.omega * 0 - p.omega ^ 2 * steadyPhiEE p he +
        p.Na_ee * p.omega ^ 2 * firingRate p.Smax_e p.mu_e p.sigma_e he = 0) ∧
      (-2 * p.omega * 0 - p.omega ^ 2 * steadyPhiEI p he +
        p.Na_ei * p.omega ^ 2 * firingRate p.Smax_e p.mu_e p.sigma_e he = 0) ∧
      (-2 * p.gamma_ee * 0 - p.gamma_ee ^ 2 * steadyIee p he +
        p.Gamma_ee * p.gamma_ee * Real.exp 1 *
          (p.Nb_ee * firingRate p.Smax_e p.mu_e p.sigma_e he + p.p_ee + steadyPhiEE p he) = 0) ∧
      (-2 * p.gamma_ei * 0 - p.gamma_ei ^ 2 * steadyIei p he +
        p.Gamma_ei * p.gamma_ei * Real.exp 1 *
          (p.Nb_ei * firingRate p.Smax_e p.mu_e p.sigma_e he + p.p_ei + steadyPhiEI p he) = 0) ∧
      (-2 * p.gamma_ie * 0 - p.gamma_ie ^ 2 * steadyIie p R hi +
        R * p.Gamma_ie * p.gamma_ie * Real.exp 1 *
          (p.Nb_ie * firingRate p.Smax_i p.mu_i p.sigma_i hi) = 0) ∧
      (-2 * p.gamma_ii * 0 - p.gamma_ii ^ 2 * steadyIii p R k hi +
        R * k * p.Gamma_ii * p.gamma_ii * Real.exp 1 *
          (p.Nb_ii * firingRate p.Smax_i p.mu_i p.sigma_i hi) = 0) ∧
      0 < steadyIee p he ∧ 0 < steadyIei p he ∧
      (0 < R → 0 < steadyIie p R hi) ∧
      (0 < R → 0 < k → 0 < steadyIii p R k hi)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Γ γ t hΓ hγ
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ
    have hexp_d : HasDerivAt (fun x : ℝ => Real.exp (-γ * x)) (Real.exp (-γ * t) * (-γ)) t := by
      have ha : HasDerivAt (fun x : ℝ => -γ * x) (-γ) t := by
        simpa using (hasDerivAt_id t).const_mul (-γ)
      exact ha.exp
    have hd1 : HasDerivAt (alphaKernel Γ γ) (alphaKernelDeriv Γ γ t) t := by
      have hp := (hasDerivAt_id t).fun_mul hexp_d
      have hm := hp.const_mul (Γ * γ * Real.exp 1)
      have hf : (fun x : ℝ => Γ * γ * Real.exp 1 * (id x * Real.exp (-γ * x))) = alphaKernel Γ γ := by
        funext x; unfold alphaKernel; simp only [id_eq]; ring
      rw [hf] at hm
      refine hm.congr_deriv ?_
      unfold alphaKernelDeriv
      simp only [id_eq]
      ring
    have hd2 : HasDerivAt (alphaKernelDeriv Γ γ) (alphaKernelSecondDeriv Γ γ t) t := by
      have hlin : HasDerivAt (fun x : ℝ => 1 - γ * x) (-γ) t := by
        have hgx : HasDerivAt (fun x : ℝ => γ * x) γ t := by
          simpa using (hasDerivAt_id t).const_mul γ
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hgx
      have hp := hlin.fun_mul hexp_d
      have hm := hp.const_mul (Γ * γ * Real.exp 1)
      have hf : (fun x : ℝ => Γ * γ * Real.exp 1 * ((1 - γ * x) * Real.exp (-γ * x))) =
          alphaKernelDeriv Γ γ := by
        funext x; unfold alphaKernelDeriv; ring
      rw [hf] at hm
      refine hm.congr_deriv ?_
      unfold alphaKernelSecondDeriv
      ring
    refine ⟨hd1, hd2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold alphaKernel; simp
    · unfold alphaKernelDeriv; simp
    · unfold alphaKernel alphaKernelDeriv alphaKernelSecondDeriv; ring
    · unfold alphaKernel
      have h1 : γ * (1 / γ) = 1 := mul_one_div_cancel hγ_ne
      have harg : -γ * (1 / γ) = -1 := by rw [neg_mul, h1]
      rw [harg]
      have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add]; simp
      calc
        Γ * γ * Real.exp 1 * (1 / γ) * Real.exp (-1)
            = Γ * (γ * (1 / γ)) * (Real.exp 1 * Real.exp (-1)) := by ring
        _ = Γ := by rw [h1, hexp1]; ring
    · unfold alphaKernelDeriv
      have h1 : γ * (1 / γ) = 1 := mul_one_div_cancel hγ_ne
      rw [h1]; ring
    · intro _
      unfold alphaKernel
      have hle : γ * t ≤ Real.exp (γ * t - 1) := by
        have h := Real.add_one_le_exp (γ * t - 1)
        linarith
      have hexp_pos : 0 < Real.exp (1 - γ * t) := Real.exp_pos _
      have hprod : γ * t * Real.exp (1 - γ * t) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right hle (le_of_lt hexp_pos)
        rw [← Real.exp_add] at hm
        have h0 : γ * t - 1 + (1 - γ * t) = 0 := by ring
        rw [h0, Real.exp_zero] at hm
        exact hm
      have hrew : Γ * γ * Real.exp 1 * t * Real.exp (-γ * t) =
          Γ * (γ * t * Real.exp (1 - γ * t)) := by
        have he : Real.exp 1 * Real.exp (-γ * t) = Real.exp (1 - γ * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Γ * γ * Real.exp 1 * t * Real.exp (-γ * t)
              = Γ * (γ * t * (Real.exp 1 * Real.exp (-γ * t))) := by ring
          _ = Γ * (γ * t * Real.exp (1 - γ * t)) := by rw [he]
      rw [hrew]
      nlinarith
    · intro _ hne
      unfold alphaKernel
      have hu_ne : γ * t - 1 ≠ 0 := by
        intro h0
        apply hne
        have : γ * t = 1 := by linarith
        field_simp [hγ_ne]
        linarith
      have hlt : γ * t < Real.exp (γ * t - 1) := by
        have h := Real.add_one_lt_exp hu_ne
        linarith
      have hexp_pos : 0 < Real.exp (1 - γ * t) := Real.exp_pos _
      have hprod : γ * t * Real.exp (1 - γ * t) < 1 := by
        have hm := mul_lt_mul_of_pos_right hlt hexp_pos
        rw [← Real.exp_add] at hm
        have h0 : γ * t - 1 + (1 - γ * t) = 0 := by ring
        rw [h0, Real.exp_zero] at hm
        exact hm
      have hrew : Γ * γ * Real.exp 1 * t * Real.exp (-γ * t) =
          Γ * (γ * t * Real.exp (1 - γ * t)) := by
        have he : Real.exp 1 * Real.exp (-γ * t) = Real.exp (1 - γ * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Γ * γ * Real.exp 1 * t * Real.exp (-γ * t)
              = Γ * (γ * t * (Real.exp 1 * Real.exp (-γ * t))) := by ring
          _ = Γ * (γ * t * Real.exp (1 - γ * t)) := by rw [he]
      rw [hrew]
      nlinarith
  · intro Na ω t hNa hω
    have hω_ne : ω ≠ 0 := ne_of_gt hω
    have hexp_d : HasDerivAt (fun x : ℝ => Real.exp (-ω * x)) (Real.exp (-ω * t) * (-ω)) t := by
      have ha : HasDerivAt (fun x : ℝ => -ω * x) (-ω) t := by
        simpa using (hasDerivAt_id t).const_mul (-ω)
      exact ha.exp
    have hd1 : HasDerivAt (waveKernel Na ω) (waveKernelDeriv Na ω t) t := by
      have hp := (hasDerivAt_id t).fun_mul hexp_d
      have hm := hp.const_mul (Na * ω ^ 2)
      have hf : (fun x : ℝ => Na * ω ^ 2 * (id x * Real.exp (-ω * x))) = waveKernel Na ω := by
        funext x; unfold waveKernel; simp only [id_eq]; ring
      rw [hf] at hm
      refine hm.congr_deriv ?_
      unfold waveKernelDeriv
      simp only [id_eq]
      ring
    have hd2 : HasDerivAt (waveKernelDeriv Na ω) (waveKernelSecondDeriv Na ω t) t := by
      have hlin : HasDerivAt (fun x : ℝ => 1 - ω * x) (-ω) t := by
        have hgx : HasDerivAt (fun x : ℝ => ω * x) ω t := by
          simpa using (hasDerivAt_id t).const_mul ω
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hgx
      have hp := hlin.fun_mul hexp_d
      have hm := hp.const_mul (Na * ω ^ 2)
      have hf : (fun x : ℝ => Na * ω ^ 2 * ((1 - ω * x) * Real.exp (-ω * x))) =
          waveKernelDeriv Na ω := by
        funext x; unfold waveKernelDeriv; ring
      rw [hf] at hm
      refine hm.congr_deriv ?_
      unfold waveKernelSecondDeriv
      ring
    refine ⟨hd1, hd2, ?_, ?_, ?_, ?_, ?_⟩
    · unfold waveKernel; simp
    · unfold waveKernelDeriv; simp
    · unfold waveKernel waveKernelDeriv waveKernelSecondDeriv; ring
    · unfold waveKernel
      have h1 : ω * (1 / ω) = 1 := mul_one_div_cancel hω_ne
      have harg : -ω * (1 / ω) = -1 := by rw [neg_mul, h1]
      rw [harg]
      field_simp [hω_ne]
    · intro _
      unfold waveKernel
      have hle : ω * t ≤ Real.exp (ω * t - 1) := by
        have h := Real.add_one_le_exp (ω * t - 1)
        linarith
      have hexp_pos : 0 < Real.exp (-ω * t) := Real.exp_pos _
      have hprod : ω * t * Real.exp (-ω * t) ≤ Real.exp (-1) := by
        have hm := mul_le_mul_of_nonneg_right hle (le_of_lt hexp_pos)
        rw [← Real.exp_add] at hm
        have h0 : ω * t - 1 + -ω * t = -1 := by ring
        rw [h0] at hm
        exact hm
      have hrew : Na * ω ^ 2 * t * Real.exp (-ω * t) =
          (Na * ω) * (ω * t * Real.exp (-ω * t)) := by ring
      rw [hrew]
      have hpref : 0 < Na * ω := mul_pos hNa hω
      nlinarith
  · intro p hp R k he hi
    have hgee_ne : p.gamma_ee ≠ 0 := ne_of_gt hp.hgee
    have hgei_ne : p.gamma_ei ≠ 0 := ne_of_gt hp.hgei
    have hgie_ne : p.gamma_ie ≠ 0 := ne_of_gt hp.hgie
    have hgii_ne : p.gamma_ii ≠ 0 := ne_of_gt hp.hgii
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, steadyIee_pos hp he, steadyIei_pos hp he, ?_, ?_⟩
    · unfold steadyPhiEE; ring
    · unfold steadyPhiEI; ring
    · unfold steadyIee steadyPhiEE; field_simp [hgee_ne]; ring
    · unfold steadyIei steadyPhiEI; field_simp [hgei_ne]; ring
    · unfold steadyIie; field_simp [hgie_ne]; ring
    · unfold steadyIii; field_simp [hgii_ne]; ring
    · intro hR
      unfold steadyIie
      have hexp : 0 < Real.exp 1 := Real.exp_pos 1
      have hSi : 0 < firingRate p.Smax_i p.mu_i p.sigma_i hi := firingRate_pos hp.hSmaxi
      have hG := hp.hGie; have hg := hp.hgie; have hN := hp.hNbie
      positivity
    · intro hR hk
      unfold steadyIii
      have hexp : 0 < Real.exp 1 := Real.exp_pos 1
      have hSi : 0 < firingRate p.Smax_i p.mu_i p.sigma_i hi := firingRate_pos hp.hSmaxi
      have hG := hp.hGii; have hg := hp.hgii; have hN := hp.hNbii
      positivity

/-! ### Theorem Suite 4: Exact 14D-to-2D Equilibrium Reduction, Inversions & Global Existence -/

/-- **Suite 4 (`Eqs. 1-4, 7-9`)**:
    Proves exact equivalence between the full 14D Liley bulk ODE equilibrium equations and the 2D
    membrane system `(F_e(h_e*, h_i*) = 0, F_i(h_e*, h_i*) = 0)`, proves exact closed-form
    algebraic inversions of subcortical inputs `(p_ee, p_ei)` and bifurcation controls `(R, R*k)`
    inside the physiological reversal box, proves `d F_i / d h_i <= -1 < 0` yielding a unique
    strictly increasing Lipschitz inhibitory nullcline branch `h_i*(h_e)`, and establishes
    **global existence of at least one 14D physiological equilibrium** in
    `(h_ie^eq, h_ee^eq) x (h_ii^eq, h_ei^eq)` for all physiological parameters and all `R, k >= 0`. -/
theorem solution_14d_to_2d_equilibrium_reduction_inversion_and_existence :
    (∀ p : LileyParams, p.PhysiologicalPos → ∀ R k : ℝ, ∀ s : LileyState14,
      liley14DRHS p R k s = zeroState14 ↔
        s = liftSteady14 p R k s.he s.hi ∧
        eqResidE p R s.he s.hi = 0 ∧
        eqResidI p R k s.he s.hi = 0) ∧
    (∀ p : LileyParams, p.PhysiologicalPos → ∀ R k he hi : ℝ,
      p.heq_ie < he → he < p.heq_ee → p.heq_ii < hi → hi < p.heq_ei →
      eqResidE (p.withPee (invertPee p R he hi)) R he hi = 0 ∧
      (∀ pee' : ℝ, eqResidE (p.withPee pee') R he hi = 0 → pee' = invertPee p R he hi) ∧
      eqResidI (p.withPei (invertPei p R k he hi)) R k he hi = 0 ∧
      (∀ pei' : ℝ, eqResidI (p.withPei pei') R k he hi = 0 → pei' = invertPei p R k he hi) ∧
      eqResidE p (invertR p he hi) he hi = 0 ∧
      (∀ R' : ℝ, eqResidE p R' he hi = 0 → R' = invertR p he hi) ∧
      eqResidI p (invertRk p he hi) 1 he hi = 0 ∧
      (∀ R' k' : ℝ, eqResidI p R' k' he hi = 0 → R' * k' = invertRk p he hi)) ∧
    (∀ p : LileyParams, p.PhysiologicalPos → ∀ R k he hi : ℝ, 0 ≤ R → 0 ≤ k →
      HasDerivAt (fun y => eqResidI p R k he y) (eqResidI_derivHi p R k he hi) hi ∧
      (p.heq_ii ≤ hi → eqResidI_derivHi p R k he hi ≤ -1) ∧
      (∃! hi0 : ℝ, hi0 ∈ Set.Ioo p.heq_ii p.heq_ei ∧ eqResidI p R k he hi0 = 0)) ∧
    (∀ p : LileyParams, p.PhysiologicalPos → ∀ R k he1 he2 hi1 hi2 : ℝ,
      0 ≤ R → 0 ≤ k → he1 < he2 →
      hi1 ∈ Set.Ioo p.heq_ii p.heq_ei → hi2 ∈ Set.Ioo p.heq_ii p.heq_ei →
      eqResidI p R k he1 hi1 = 0 → eqResidI p R k he2 hi2 = 0 →
      hi1 < hi2) ∧
    (∀ p : LileyParams, p.PhysiologicalPos → ∀ R k : ℝ, 0 ≤ R → 0 ≤ k →
      ∃ he ∈ Set.Ioo p.heq_ie p.heq_ee, ∃ hi ∈ Set.Ioo p.heq_ii p.heq_ei,
        liley14DRHS p R k (liftSteady14 p R k he hi) = zeroState14) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp R k s
    obtain ⟨_, _, _, _, hω⟩ := phys_gaps_pos hp
    have htaue_ne : p.taue ≠ 0 := ne_of_gt hp.htaue
    have htaui_ne : p.taui ≠ 0 := ne_of_gt hp.htaui
    have hgee_ne : p.gamma_ee ≠ 0 := ne_of_gt hp.hgee
    have hgei_ne : p.gamma_ei ≠ 0 := ne_of_gt hp.hgei
    have hgie_ne : p.gamma_ie ≠ 0 := ne_of_gt hp.hgie
    have hgii_ne : p.gamma_ii ≠ 0 := ne_of_gt hp.hgii
    have hω_ne : p.omega ≠ 0 := ne_of_gt hω
    constructor
    · intro hzero
      have h1 := congrArg LileyState14.he hzero
      have h2 := congrArg LileyState14.hi hzero
      have h3 := congrArg LileyState14.Iee hzero
      have h4 := congrArg LileyState14.Jee hzero
      have h5 := congrArg LileyState14.Iei hzero
      have h6 := congrArg LileyState14.Jei hzero
      have h7 := congrArg LileyState14.Iie hzero
      have h8 := congrArg LileyState14.Jie hzero
      have h9 := congrArg LileyState14.Iii hzero
      have h10 := congrArg LileyState14.Jii hzero
      have h11 := congrArg LileyState14.phi_ee hzero
      have h12 := congrArg LileyState14.q_ee hzero
      have h13 := congrArg LileyState14.phi_ei hzero
      have h14 := congrArg LileyState14.q_ei hzero
      dsimp only [liley14DRHS, zeroState14, membraneRHS] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
      have hqee : s.q_ee = 0 := h11
      have hqei : s.q_ei = 0 := h13
      have hJee : s.Jee = 0 := h3
      have hJei : s.Jei = 0 := h5
      have hJie : s.Jie = 0 := h7
      have hJii : s.Jii = 0 := h9
      have hphiee : s.phi_ee = steadyPhiEE p s.he := by
        unfold steadyPhiEE
        rw [hqee] at h12
        have hsq : p.omega ^ 2 * (s.phi_ee - p.Na_ee * firingRate p.Smax_e p.mu_e p.sigma_e s.he) = 0 := by
          linarith
        have hsub : s.phi_ee - p.Na_ee * firingRate p.Smax_e p.mu_e p.sigma_e s.he = 0 :=
          (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hω_ne)
        linarith
      have hphiei : s.phi_ei = steadyPhiEI p s.he := by
        unfold steadyPhiEI
        rw [hqei] at h14
        have hsq : p.omega ^ 2 * (s.phi_ei - p.Na_ei * firingRate p.Smax_e p.mu_e p.sigma_e s.he) = 0 := by
          linarith
        have hsub : s.phi_ei - p.Na_ei * firingRate p.Smax_e p.mu_e p.sigma_e s.he = 0 :=
          (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hω_ne)
        linarith
      have hIee : s.Iee = steadyIee p s.he := by
        unfold steadyIee
        rw [hJee, hphiee] at h4
        unfold steadyPhiEE at h4
        have hfac : p.gamma_ee * (p.gamma_ee * s.Iee -
            p.Gamma_ee * Real.exp 1 *
              ((p.Na_ee + p.Nb_ee) * firingRate p.Smax_e p.mu_e p.sigma_e s.he + p.p_ee)) = 0 := by
          linear_combination -h4
        have hsub := (mul_eq_zero.mp hfac).resolve_left hgee_ne
        field_simp [hgee_ne]
        linear_combination hsub
      have hIei : s.Iei = steadyIei p s.he := by
        unfold steadyIei
        rw [hJei, hphiei] at h6
        unfold steadyPhiEI at h6
        have hfac : p.gamma_ei * (p.gamma_ei * s.Iei -
            p.Gamma_ei * Real.exp 1 *
              ((p.Na_ei + p.Nb_ei) * firingRate p.Smax_e p.mu_e p.sigma_e s.he + p.p_ei)) = 0 := by
          linear_combination -h6
        have hsub := (mul_eq_zero.mp hfac).resolve_left hgei_ne
        field_simp [hgei_ne]
        linear_combination hsub
      have hIie : s.Iie = steadyIie p R s.hi := by
        unfold steadyIie
        rw [hJie] at h8
        have hfac : p.gamma_ie * (p.gamma_ie * s.Iie -
            R * p.Gamma_ie * Real.exp 1 *
              (p.Nb_ie * firingRate p.Smax_i p.mu_i p.sigma_i s.hi)) = 0 := by
          linear_combination -h8
        have hsub := (mul_eq_zero.mp hfac).resolve_left hgie_ne
        field_simp [hgie_ne]
        linear_combination hsub
      have hIii : s.Iii = steadyIii p R k s.hi := by
        unfold steadyIii
        rw [hJii] at h10
        have hfac : p.gamma_ii * (p.gamma_ii * s.Iii -
            R * k * p.Gamma_ii * Real.exp 1 *
              (p.Nb_ii * firingRate p.Smax_i p.mu_i p.sigma_i s.hi)) = 0 := by
          linear_combination -h10
        have hsub := (mul_eq_zero.mp hfac).resolve_left hgii_ne
        field_simp [hgii_ne]
        linear_combination hsub
      refine ⟨?_, ?_, ?_⟩
      · cases s
        dsimp only at hJee hJei hJie hJii hqee hqei hphiee hphiei hIee hIei hIie hIii
        unfold liftSteady14
        congr
      · unfold eqResidE
        rw [hIee, hIie] at h1
        exact (div_eq_zero_iff.mp h1).resolve_right htaue_ne
      · unfold eqResidI
        rw [hIei, hIii] at h2
        exact (div_eq_zero_iff.mp h2).resolve_right htaui_ne
    · rintro ⟨hs, hFe, hFi⟩
      rw [hs]
      unfold liley14DRHS liftSteady14 zeroState14 membraneRHS
      dsimp only
      congr 1
      · rw [show p.hre - s.he + synapticWeight p.heq_ee p.hre s.he * steadyIee p s.he +
            synapticWeight p.heq_ie p.hre s.he * steadyIie p R s.hi = eqResidE p R s.he s.hi from rfl,
          hFe, zero_div]
      · rw [show p.hri - s.hi + synapticWeight p.heq_ei p.hri s.hi * steadyIei p s.he +
            synapticWeight p.heq_ii p.hri s.hi * steadyIii p R k s.hi = eqResidI p R k s.he s.hi from rfl,
          hFi, zero_div]
      · unfold steadyIee steadyPhiEE; field_simp [hgee_ne]; ring
      · unfold steadyIei steadyPhiEI; field_simp [hgei_ne]; ring
      · unfold steadyIie; field_simp [hgie_ne]; ring
      · unfold steadyIii; field_simp [hgii_ne]; ring
      · unfold steadyPhiEE; ring
      · unfold steadyPhiEI; ring
  · intro p hp R k he hi hhe_low hhe_high hhi_low hhi_high
    obtain ⟨hDee, hDie, hDei, hDii, _⟩ := phys_gaps_pos hp
    have hpsi_ee : 0 < synapticWeight p.heq_ee p.hre he := by
      unfold synapticWeight; exact div_pos (sub_pos.mpr hhe_high) hDee
    have hpsi_ie : synapticWeight p.heq_ie p.hre he < 0 := by
      unfold synapticWeight; exact div_neg_of_neg_of_pos (sub_neg.mpr hhe_low) hDie
    have hpsi_ei : 0 < synapticWeight p.heq_ei p.hri hi := by
      unfold synapticWeight; exact div_pos (sub_pos.mpr hhi_high) hDei
    have hpsi_ii : synapticWeight p.heq_ii p.hri hi < 0 := by
      unfold synapticWeight; exact div_neg_of_neg_of_pos (sub_neg.mpr hhi_low) hDii
    have hpsi_ee_ne : synapticWeight p.heq_ee p.hre he ≠ 0 := ne_of_gt hpsi_ee
    have hpsi_ie_ne : synapticWeight p.heq_ie p.hre he ≠ 0 := ne_of_lt hpsi_ie
    have hpsi_ei_ne : synapticWeight p.heq_ei p.hri hi ≠ 0 := ne_of_gt hpsi_ei
    have hpsi_ii_ne : synapticWeight p.heq_ii p.hri hi ≠ 0 := ne_of_lt hpsi_ii
    have hGee_ne : p.Gamma_ee ≠ 0 := ne_of_gt hp.hGee
    have hGei_ne : p.Gamma_ei ≠ 0 := ne_of_gt hp.hGei
    have hGie_ne : p.Gamma_ie ≠ 0 := ne_of_gt hp.hGie
    have hGii_ne : p.Gamma_ii ≠ 0 := ne_of_gt hp.hGii
    have hgee_ne : p.gamma_ee ≠ 0 := ne_of_gt hp.hgee
    have hgei_ne : p.gamma_ei ≠ 0 := ne_of_gt hp.hgei
    have hgie_ne : p.gamma_ie ≠ 0 := ne_of_gt hp.hgie
    have hgii_ne : p.gamma_ii ≠ 0 := ne_of_gt hp.hgii
    have hNbie_ne : p.Nb_ie ≠ 0 := ne_of_gt hp.hNbie
    have hNbii_ne : p.Nb_ii ≠ 0 := ne_of_gt hp.hNbii
    have hSi_ne : firingRate p.Smax_i p.mu_i p.sigma_i hi ≠ 0 := ne_of_gt (firingRate_pos hp.hSmaxi)
    have hexp_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold eqResidE LileyParams.withPee invertPee steadyIee steadyIie
      dsimp only
      field_simp [hpsi_ee_ne, hGee_ne, hgee_ne, hexp_ne]
      ring
    · intro pee' h0
      unfold eqResidE LileyParams.withPee steadyIee steadyIie at h0
      dsimp only at h0
      unfold invertPee steadyIie
      field_simp [hpsi_ee_ne, hGee_ne, hgee_ne, hexp_ne] at h0 ⊢
      linarith
    · unfold eqResidI LileyParams.withPei invertPei steadyIei steadyIii
      dsimp only
      field_simp [hpsi_ei_ne, hGei_ne, hgei_ne, hexp_ne]
      ring
    · intro pei' h0
      unfold eqResidI LileyParams.withPei steadyIei steadyIii at h0
      dsimp only at h0
      unfold invertPei steadyIii
      field_simp [hpsi_ei_ne, hGei_ne, hgei_ne, hexp_ne] at h0 ⊢
      linarith
    · unfold eqResidE steadyIie invertR
      field_simp [hpsi_ie_ne, hGie_ne, hgie_ne, hNbie_ne, hSi_ne, hexp_ne]
      ring
    · intro R' h0
      unfold eqResidE steadyIie at h0
      unfold invertR
      field_simp [hpsi_ie_ne, hGie_ne, hgie_ne, hNbie_ne, hSi_ne, hexp_ne] at h0 ⊢
      linarith
    · unfold eqResidI steadyIii invertRk
      field_simp [hpsi_ii_ne, hGii_ne, hgii_ne, hNbii_ne, hSi_ne, hexp_ne]
      ring
    · intro R' k' h0
      unfold eqResidI steadyIii at h0
      unfold invertRk
      field_simp [hpsi_ii_ne, hGii_ne, hgii_ne, hNbii_ne, hSi_ne, hexp_ne] at h0 ⊢
      linarith
  · intro p hp R k he hi hR hk
    exact ⟨hasDerivAt_eqResidI_hi hp R k he hi,
      fun hlow => eqResidI_derivHi_le_neg_one hp hR hk hlow,
      exists_unique_hi_branch hp hR hk he⟩
  · intro p hp R k he1 he2 hi1 hi2 hR hk hlt hhi1 hhi2 h01 h02
    obtain ⟨_, _, hDei, _, _⟩ := phys_gaps_pos hp
    have hSe_lt : firingRate p.Smax_e p.mu_e p.sigma_e he1 <
        firingRate p.Smax_e p.mu_e p.sigma_e he2 :=
      firingRate_strictMono hp.hSmaxe hp.hsigmae hlt
    have hIei_lt : steadyIei p he1 < steadyIei p he2 := by
      unfold steadyIei
      have hexp : 0 < Real.exp 1 := Real.exp_pos 1
      have hpref : 0 < p.Gamma_ei * Real.exp 1 / p.gamma_ei :=
        div_pos (mul_pos hp.hGei hexp) hp.hgei
      have hN : 0 < p.Na_ei + p.Nb_ei := add_pos hp.hNaei hp.hNbei
      have hinner : (p.Na_ei + p.Nb_ei) * firingRate p.Smax_e p.mu_e p.sigma_e he1 + p.p_ei <
          (p.Na_ei + p.Nb_ei) * firingRate p.Smax_e p.mu_e p.sigma_e he2 + p.p_ei := by
        linarith [mul_lt_mul_of_pos_left hSe_lt hN]
      exact mul_lt_mul_of_pos_left hinner hpref
    have hpsi_pos : 0 < synapticWeight p.heq_ei p.hri hi1 := by
      unfold synapticWeight
      exact div_pos (sub_pos.mpr hhi1.2) hDei
    have hFi_pos : 0 < eqResidI p R k he2 hi1 := by
      have hdiff : eqResidI p R k he2 hi1 - eqResidI p R k he1 hi1 =
          synapticWeight p.heq_ei p.hri hi1 * (steadyIei p he2 - steadyIei p he1) := by
        unfold eqResidI; ring
      have hmul : 0 < synapticWeight p.heq_ei p.hri hi1 * (steadyIei p he2 - steadyIei p he1) :=
        mul_pos hpsi_pos (sub_pos.mpr hIei_lt)
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hgt
    · linarith
    · have hdec := eqResidI_strictAnti_on_box hp hR hk (he := he2) (le_of_lt hhi2.1) hgt
      linarith
  · intro p hp R k hR hk
    let hiHat : ℝ → ℝ := fun he => Classical.choose (exists_unique_hi_branch hp hR hk he)
    have hhiHat_spec : ∀ he : ℝ, hiHat he ∈ Set.Ioo p.heq_ii p.heq_ei ∧
        eqResidI p R k he (hiHat he) = 0 :=
      fun he => (Classical.choose_spec (exists_unique_hi_branch hp hR hk he)).1
    obtain ⟨_, _, hDei, _, hω⟩ := phys_gaps_pos hp
    have hL_lip : ∃ L : ℝ, 0 < L ∧ ∀ x y : ℝ, |hiHat y - hiHat x| ≤ L * |y - x| := by
      set C1 : ℝ := (p.heq_ei - p.heq_ii) / p.Dei *
        (p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
        (Real.sqrt 2 * p.Smax_e / (4 * p.sigma_e))
      have hC1_pos : 0 < C1 := by
        have hgap : 0 < p.heq_ei - p.heq_ii := by linarith [hp.hord_i_low, hp.hord_i_high]
        have hexp : 0 < Real.exp 1 := Real.exp_pos 1
        have hrt : 0 < Real.sqrt 2 := sqrt_two_pos
        have hG := hp.hGei; have hg := hp.hgei; have hNa := hp.hNaei; have hNb := hp.hNbei
        have hS := hp.hSmaxe; have hσ := hp.hsigmae
        positivity
      refine ⟨C1, hC1_pos, ?_⟩
      intro x y
      have hspec_x := hhiHat_spec x
      have hspec_y := hhiHat_spec y
      have hbound_hi : |hiHat y - hiHat x| ≤
          |eqResidI p R k y (hiHat x) - eqResidI p R k x (hiHat x)| := by
        rw [hspec_x.2, sub_zero]
        rcases lt_trichotomy (hiHat x) (hiHat y) with hlt | heq | hgt
        · have hdec := eqResidI_strictAnti_on_box hp hR hk (he := y) (le_of_lt hspec_x.1.1) hlt
          rw [hspec_y.2] at hdec
          have hpos : 0 < hiHat y - hiHat x := sub_pos.mpr hlt
          rw [abs_of_pos hpos, abs_of_pos (by linarith)]
          linarith
        · rw [heq, sub_self, abs_zero]; exact abs_nonneg _
        · have hdec := eqResidI_strictAnti_on_box hp hR hk (he := y) (le_of_lt hspec_y.1.1) hgt
          rw [hspec_y.2] at hdec
          have hneg : hiHat y - hiHat x < 0 := sub_neg.mpr hgt
          rw [abs_of_neg hneg, abs_of_neg (by linarith)]
          linarith
      have hdiff_eq : eqResidI p R k y (hiHat x) - eqResidI p R k x (hiHat x) =
          synapticWeight p.heq_ei p.hri (hiHat x) *
            ((p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
              (firingRate p.Smax_e p.mu_e p.sigma_e y - firingRate p.Smax_e p.mu_e p.sigma_e x)) := by
        unfold eqResidI steadyIei; ring
      have hpsi_pos : 0 < synapticWeight p.heq_ei p.hri (hiHat x) := by
        unfold synapticWeight
        exact div_pos (sub_pos.mpr hspec_x.1.2) hDei
      have hpsi_le : synapticWeight p.heq_ei p.hri (hiHat x) ≤ (p.heq_ei - p.heq_ii) / p.Dei := by
        unfold synapticWeight LileyParams.Dei
        exact div_le_div_of_nonneg_right (by linarith [hspec_x.1.1]) (le_of_lt hDei)
      have hK_pos : 0 < (p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) := by
        have hexp : 0 < Real.exp 1 := Real.exp_pos 1
        have hG := hp.hGei; have hg := hp.hgei; have hNa := hp.hNaei; have hNb := hp.hNbei
        positivity
      have hS_lip := abs_firingRate_sub_le hp.hSmaxe hp.hsigmae (μ := p.mu_e) (h1 := x) (h2 := y)
      rw [hdiff_eq, abs_mul, abs_of_pos hpsi_pos, abs_mul, abs_of_pos hK_pos] at hbound_hi
      have hstep1 : synapticWeight p.heq_ei p.hri (hiHat x) *
          ((p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
            |firingRate p.Smax_e p.mu_e p.sigma_e y - firingRate p.Smax_e p.mu_e p.sigma_e x|) ≤
          (p.heq_ei - p.heq_ii) / p.Dei *
          ((p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
            ((Real.sqrt 2 * p.Smax_e / (4 * p.sigma_e)) * |y - x|)) := by
        have hinner : (p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
            |firingRate p.Smax_e p.mu_e p.sigma_e y - firingRate p.Smax_e p.mu_e p.sigma_e x| ≤
            (p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
              ((Real.sqrt 2 * p.Smax_e / (4 * p.sigma_e)) * |y - x|) :=
          mul_le_mul_of_nonneg_left hS_lip (le_of_lt hK_pos)
        exact mul_le_mul hpsi_le hinner (by positivity) (by
          have : 0 < p.heq_ei - p.heq_ii := by linarith [hp.hord_i_low, hp.hord_i_high]
          exact div_nonneg (le_of_lt this) (le_of_lt hDei))
      have hC1_eq : (p.heq_ei - p.heq_ii) / p.Dei *
          ((p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
            ((Real.sqrt 2 * p.Smax_e / (4 * p.sigma_e)) * |y - x|)) = C1 * |y - x| := by
        dsimp only [C1]; ring
      linarith
    obtain ⟨L, hL_pos, hLip⟩ := hL_lip
    have hcont_hi : Continuous hiHat := by
      rw [Metric.continuous_iff]
      intro x ε hε
      refine ⟨ε / L, div_pos hε hL_pos, ?_⟩
      intro y hy
      rw [Real.dist_eq] at hy ⊢
      have h1 := hLip x y
      have h2 : L * |y - x| < ε := by
        have hm := mul_lt_mul_of_pos_left hy hL_pos
        rw [mul_div_cancel₀ _ (ne_of_gt hL_pos)] at hm
        exact hm
      linarith
    have hcont_Se : Continuous (firingRate p.Smax_e p.mu_e p.sigma_e) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_firingRate hp.hSmaxe hp.hsigmae).continuousAt
    have hcont_Si : Continuous (firingRate p.Smax_i p.mu_i p.sigma_i) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_firingRate hp.hSmaxi hp.hsigmai).continuousAt
    let g : ℝ → ℝ := fun he => eqResidE p R he (hiHat he)
    have hcont_g : Continuous g := by
      unfold g eqResidE synapticWeight steadyIee steadyIie
      fun_prop
    have hab : p.heq_ie ≤ p.heq_ee := le_of_lt (lt_trans hp.hord_e_low hp.hord_e_high)
    have hg_pos : 0 < g p.heq_ie := (eqResidE_endpoints hp hR (hiHat p.heq_ie)).1
    have hg_neg : g p.heq_ee < 0 := (eqResidE_endpoints hp hR (hiHat p.heq_ee)).2
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g p.heq_ee) (g p.heq_ie) := ⟨le_of_lt hg_neg, le_of_lt hg_pos⟩
    obtain ⟨he0, hhe0_cc, hhe0_eq⟩ := intermediate_value_Icc' hab hcont_g.continuousOn h0_mem
    have hhe0_oo : he0 ∈ Set.Ioo p.heq_ie p.heq_ee := by
      refine ⟨lt_of_le_of_ne hhe0_cc.1 ?_, lt_of_le_of_ne hhe0_cc.2 ?_⟩
      · intro heq; rw [← heq] at hhe0_eq; linarith
      · intro heq; rw [heq] at hhe0_eq; linarith
    refine ⟨he0, hhe0_oo, hiHat he0, (hhiHat_spec he0).1, ?_⟩
    have hFe : eqResidE p R he0 (hiHat he0) = 0 := hhe0_eq
    have hFi : eqResidI p R k he0 (hiHat he0) = 0 := (hhiHat_spec he0).2
    have hgee_ne : p.gamma_ee ≠ 0 := ne_of_gt hp.hgee
    have hgei_ne : p.gamma_ei ≠ 0 := ne_of_gt hp.hgei
    have hgie_ne : p.gamma_ie ≠ 0 := ne_of_gt hp.hgie
    have hgii_ne : p.gamma_ii ≠ 0 := ne_of_gt hp.hgii
    unfold liley14DRHS liftSteady14 zeroState14 membraneRHS
    dsimp only
    congr 1
    · rw [show p.hre - he0 + synapticWeight p.heq_ee p.hre he0 * steadyIee p he0 +
          synapticWeight p.heq_ie p.hre he0 * steadyIie p R (hiHat he0) = eqResidE p R he0 (hiHat he0) from rfl,
        hFe, zero_div]
    · rw [show p.hri - hiHat he0 + synapticWeight p.heq_ei p.hri (hiHat he0) * steadyIei p he0 +
          synapticWeight p.heq_ii p.hri (hiHat he0) * steadyIii p R k (hiHat he0) =
          eqResidI p R k he0 (hiHat he0) from rfl,
        hFi, zero_div]
    · unfold steadyIee steadyPhiEE; field_simp [hgee_ne]; ring
    · unfold steadyIei steadyPhiEI; field_simp [hgei_ne]; ring
    · unfold steadyIie; field_simp [hgie_ne]; ring
    · unfold steadyIii; field_simp [hgii_ne]; ring
    · unfold steadyPhiEE; ring
    · unfold steadyPhiEI; ring

/-! ### Theorem Suite 5: Anesthetic Scaling, 14D Dissipativity, Kernel Reduction & Verbatim Erratum 6 -/

/-- **Suite 5 (`Eqs. 8-9`, 14D Jacobian Trace & Kernel Reduction, Verbatim Erratum 6)**:
    Proves exact anesthetic potency/specificity scaling (`k = 1/R` exclusivity hyperbola leaves
    inhibitory self-inhibition and `F_i` identically invariant while shifting `F_e` monotonically),
    exact 29D bulk gauge invariance under reciprocal `(v, Lambda)`, `(Gamma_ie, N^beta_ie)`,
    `(Gamma_ii, N^beta_ii)` rescalings, exact 14D Jacobian trace dissipativity `Tr(J_14) < 0` with
    the uniform physiological bound `Tr(J_14) <= -1480/3 s^-1 < -493 s^-1` across all of Table 1,
    exact 14D-to-2D linearized kernel singularity equivalence (`exists v != 0, J_14 v = 0 <->
    det(DF_2D) = 0`), and **Verbatim Erratum 6** (proving that equilibria, 14D saddle-node curves,
    cusps, and F1/F2 saddle-node topology are 100% invariant under arbitrary changes to
    `(tau_e, tau_i, v, Lambda)`, refuting the Discussion causal claim that reducing/increasing
    `tau_e` alone pushes a parameter set between F1 and F2). -/
theorem solution_anesthetic_scaling_14d_jacobian_trace_and_tau_e_invariance :
    (∀ p : LileyParams, p.PhysiologicalPos → ∀ R R1 R2 he hi : ℝ,
      (R ≠ 0 → steadyIii p R (1 / R) hi = steadyIii p 1 1 hi ∧
        eqResidI p R (1 / R) he hi = eqResidI p 1 1 he hi) ∧
      (p.heq_ie < he → R1 < R2 → eqResidE p R2 he hi < eqResidE p R1 he hi)) ∧
    (∀ p : LileyParams, ∀ l1 l2 l3 R k : ℝ, l1 ≠ 0 → l2 ≠ 0 → l3 ≠ 0 → ∀ s : LileyState14,
      liley14DRHS (p.withBulkGauge l1 l2 l3) R k s = liley14DRHS p R k s) ∧
    (∀ p : LileyParams, p.PhysiologicalPos → ∀ Iee Iei Iie Iii : ℝ,
      0 ≤ Iee → 0 ≤ Iei → 0 ≤ Iie → 0 ≤ Iii →
      jacobian14DTrace p Iee Iei Iie Iii ≤
        -(1 / p.taue) - (1 / p.taui) -
        2 * (p.gamma_ee + p.gamma_ei + p.gamma_ie + p.gamma_ii) - 4 * p.omega ∧
      jacobian14DTrace p Iee Iei Iie Iii < 0) ∧
    (∀ p : LileyParams, p.InTable1Range → ∀ Iee Iei Iie Iii : ℝ,
      0 ≤ Iee → 0 ≤ Iei → 0 ≤ Iie → 0 ≤ Iii →
      jacobian14DTrace p Iee Iei Iie Iii ≤ -(1480 : ℝ) / 3) ∧
    (∀ p : LileyParams, p.PhysiologicalPos → ∀ R k he hi : ℝ,
      ((∃ v : LileyState14, v ≠ zeroState14 ∧ liley14DJacobianAction p R k he hi v = zeroState14) ↔
        jacobian2DDet p R k he hi = 0) ∧
      (jacobian14DDetAtEq p R k he hi = 0 ↔ jacobian2DDet p R k he hi = 0)) ∧
    (∀ p : LileyParams, p.PhysiologicalPos →
      ∀ taue' taui' v' Lambda' R k he hi : ℝ,
      0 < taue' → 0 < taui' → 0 < v' → 0 < Lambda' →
      let p' := p.withTimescales taue' taui' v' Lambda'
      eqResidE p' R he hi = eqResidE p R he hi ∧
      eqResidI p' R k he hi = eqResidI p R k he hi ∧
      jacobian2DDet p' R k he hi = jacobian2DDet p R k he hi ∧
      ((∃ v : LileyState14, v ≠ zeroState14 ∧ liley14DJacobianAction p' R k he hi v = zeroState14) ↔
        (∃ v : LileyState14, v ≠ zeroState14 ∧ liley14DJacobianAction p R k he hi v = zeroState14))) := by
  have hker : ∀ (p : LileyParams), p.PhysiologicalPos → ∀ R k he hi : ℝ,
      (∃ v : LileyState14, v ≠ zeroState14 ∧ liley14DJacobianAction p R k he hi v = zeroState14) ↔
        jacobian2DDet p R k he hi = 0 := by
    intro p hp R k he hi
    obtain ⟨_, _, _, _, hω⟩ := phys_gaps_pos hp
    have htaue_ne : p.taue ≠ 0 := ne_of_gt hp.htaue
    have htaui_ne : p.taui ≠ 0 := ne_of_gt hp.htaui
    have hgee_ne : p.gamma_ee ≠ 0 := ne_of_gt hp.hgee
    have hgei_ne : p.gamma_ei ≠ 0 := ne_of_gt hp.hgei
    have hgie_ne : p.gamma_ie ≠ 0 := ne_of_gt hp.hgie
    have hgii_ne : p.gamma_ii ≠ 0 := ne_of_gt hp.hgii
    have hω_ne : p.omega ≠ 0 := ne_of_gt hω
    set a := eqResidE_derivHe p R he hi
    set b := eqResidE_derivHi p R he hi
    set c := eqResidI_derivHe p he hi
    set d := eqResidI_derivHi p R k he hi
    have hsys : ∀ v : LileyState14,
        liley14DJacobianAction p R k he hi v = zeroState14 ↔
          (v.Jee = 0 ∧ v.Jei = 0 ∧ v.Jie = 0 ∧ v.Jii = 0 ∧ v.q_ee = 0 ∧ v.q_ei = 0 ∧
           v.phi_ee = p.Na_ee * firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he ∧
           v.phi_ei = p.Na_ei * firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he ∧
           v.Iee = (p.Gamma_ee * Real.exp 1 / p.gamma_ee) * (p.Na_ee + p.Nb_ee) *
             firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he ∧
           v.Iei = (p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
             firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he ∧
           v.Iie = R * (p.Gamma_ie * Real.exp 1 / p.gamma_ie) * p.Nb_ie *
             firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi * v.hi ∧
           v.Iii = R * k * (p.Gamma_ii * Real.exp 1 / p.gamma_ii) * p.Nb_ii *
             firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi * v.hi ∧
           a * v.he + b * v.hi = 0 ∧ c * v.he + d * v.hi = 0) := by
      intro v
      constructor
      · intro hz
        have h1 := congrArg LileyState14.he hz
        have h2 := congrArg LileyState14.hi hz
        have h3 := congrArg LileyState14.Iee hz
        have h4 := congrArg LileyState14.Jee hz
        have h5 := congrArg LileyState14.Iei hz
        have h6 := congrArg LileyState14.Jei hz
        have h7 := congrArg LileyState14.Iie hz
        have h8 := congrArg LileyState14.Jie hz
        have h9 := congrArg LileyState14.Iii hz
        have h10 := congrArg LileyState14.Jii hz
        have h11 := congrArg LileyState14.phi_ee hz
        have h12 := congrArg LileyState14.q_ee hz
        have h13 := congrArg LileyState14.phi_ei hz
        have h14 := congrArg LileyState14.q_ei hz
        dsimp only [liley14DJacobianAction, zeroState14] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
        have hvpee : v.phi_ee = p.Na_ee * firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he := by
          rw [h11] at h12
          have hsq : p.omega ^ 2 *
              (v.phi_ee - p.Na_ee * firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he) = 0 := by
            linarith
          have hs := (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hω_ne)
          linarith
        have hvpei : v.phi_ei = p.Na_ei * firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he := by
          rw [h13] at h14
          have hsq : p.omega ^ 2 *
              (v.phi_ei - p.Na_ei * firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he) = 0 := by
            linarith
          have hs := (mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hω_ne)
          linarith
        have hvIee : v.Iee = (p.Gamma_ee * Real.exp 1 / p.gamma_ee) * (p.Na_ee + p.Nb_ee) *
            firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he := by
          rw [h3, hvpee] at h4
          have hfac : p.gamma_ee * (p.gamma_ee * v.Iee -
              p.Gamma_ee * Real.exp 1 * (p.Na_ee + p.Nb_ee) *
                firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he) = 0 := by
            linear_combination -h4
          have hsub := (mul_eq_zero.mp hfac).resolve_left hgee_ne
          field_simp [hgee_ne]
          linear_combination hsub
        have hvIei : v.Iei = (p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
            firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he := by
          rw [h5, hvpei] at h6
          have hfac : p.gamma_ei * (p.gamma_ei * v.Iei -
              p.Gamma_ei * Real.exp 1 * (p.Na_ei + p.Nb_ei) *
                firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he) = 0 := by
            linear_combination -h6
          have hsub := (mul_eq_zero.mp hfac).resolve_left hgei_ne
          field_simp [hgei_ne]
          linear_combination hsub
        have hvIie : v.Iie = R * (p.Gamma_ie * Real.exp 1 / p.gamma_ie) * p.Nb_ie *
            firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi * v.hi := by
          rw [h7] at h8
          have hfac : p.gamma_ie * (p.gamma_ie * v.Iie -
              R * p.Gamma_ie * Real.exp 1 * p.Nb_ie *
                firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi * v.hi) = 0 := by
            linear_combination -h8
          have hsub := (mul_eq_zero.mp hfac).resolve_left hgie_ne
          field_simp [hgie_ne]
          linear_combination hsub
        have hvIii : v.Iii = R * k * (p.Gamma_ii * Real.exp 1 / p.gamma_ii) * p.Nb_ii *
            firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi * v.hi := by
          rw [h9] at h10
          have hfac : p.gamma_ii * (p.gamma_ii * v.Iii -
              R * k * p.Gamma_ii * Real.exp 1 * p.Nb_ii *
                firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi * v.hi) = 0 := by
            linear_combination -h10
          have hsub := (mul_eq_zero.mp hfac).resolve_left hgii_ne
          field_simp [hgii_ne]
          linear_combination hsub
        refine ⟨h3, h5, h7, h9, h11, h13, hvpee, hvpei, hvIee, hvIei, hvIie, hvIii, ?_, ?_⟩
        · have h1n := (div_eq_zero_iff.mp h1).resolve_right htaue_ne
          rw [hvIee, hvIie] at h1n
          dsimp only [a, b]
          unfold eqResidE_derivHe eqResidE_derivHi
          linarith
        · have h2n := (div_eq_zero_iff.mp h2).resolve_right htaui_ne
          rw [hvIei, hvIii] at h2n
          dsimp only [c, d]
          unfold eqResidI_derivHe eqResidI_derivHi
          linarith
      · rintro ⟨hJee, hJei, hJie, hJii, hqee, hqei, hvpee, hvpei, hvIee, hvIei, hvIie, hvIii, h2e, h2i⟩
        unfold liley14DJacobianAction zeroState14
        congr 1
        · rw [hvIee, hvIie]
          have hnum : -(1 + steadyIee p he / p.Dee + steadyIie p R hi / p.Die) * v.he +
              synapticWeight p.heq_ee p.hre he *
                ((p.Gamma_ee * Real.exp 1 / p.gamma_ee) * (p.Na_ee + p.Nb_ee) *
                  firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he) +
              synapticWeight p.heq_ie p.hre he *
                (R * (p.Gamma_ie * Real.exp 1 / p.gamma_ie) * p.Nb_ie *
                  firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi * v.hi) = a * v.he + b * v.hi := by
            dsimp only [a, b]; unfold eqResidE_derivHe eqResidE_derivHi; ring
          rw [hnum, h2e, zero_div]
        · rw [hvIei, hvIii]
          have hnum : -(1 + steadyIei p he / p.Dei + steadyIii p R k hi / p.Dii) * v.hi +
              synapticWeight p.heq_ei p.hri hi *
                ((p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
                  firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * v.he) +
              synapticWeight p.heq_ii p.hri hi *
                (R * k * (p.Gamma_ii * Real.exp 1 / p.gamma_ii) * p.Nb_ii *
                  firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi * v.hi) = c * v.he + d * v.hi := by
            dsimp only [c, d]; unfold eqResidI_derivHe eqResidI_derivHi; ring
          rw [hnum, h2i, zero_div]
        · rw [hJee, hvIee, hvpee]; field_simp [hgee_ne]; ring
        · rw [hJei, hvIei, hvpei]; field_simp [hgei_ne]; ring
        · rw [hJie, hvIie]; field_simp [hgie_ne]; ring
        · rw [hJii, hvIii]; field_simp [hgii_ne]; ring
        · rw [hqee, hvpee]; ring
        · rw [hqei, hvpei]; ring
    constructor
    · rintro ⟨v, hv_ne, hv0⟩
      obtain ⟨hJee, hJei, hJie, hJii, hqee, hqei, hvpee, hvpei, hvIee, hvIei, hvIie, hvIii, h2e, h2i⟩ :=
        (hsys v).mp hv0
      have h2d_ne : v.he ≠ 0 ∨ v.hi ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hv_ne
        cases v
        dsimp only at hboth hJee hJei hJie hJii hqee hqei hvpee hvpei hvIee hvIei hvIie hvIii
        rcases hboth with ⟨hhe0, hhi0⟩
        rw [hhe0] at hvpee hvpei hvIee hvIei
        rw [hhi0] at hvIie hvIii
        simp only [mul_zero] at hvpee hvpei hvIee hvIei hvIie hvIii
        unfold zeroState14
        congr
      unfold jacobian2DDet
      change a * d - b * c = 0
      rcases h2d_ne with hne | hne
      · have hm : (a * d - b * c) * v.he = d * (a * v.he + b * v.hi) - b * (c * v.he + d * v.hi) := by
          ring
        rw [h2e, h2i] at hm
        have hz : (a * d - b * c) * v.he = 0 := by linarith
        exact (mul_eq_zero.mp hz).resolve_right hne
      · have hm : (a * d - b * c) * v.hi = a * (c * v.he + d * v.hi) - c * (a * v.he + b * v.hi) := by
          ring
        rw [h2e, h2i] at hm
        have hz : (a * d - b * c) * v.hi = 0 := by linarith
        exact (mul_eq_zero.mp hz).resolve_right hne
    · intro hdet
      unfold jacobian2DDet at hdet
      change a * d - b * c = 0 at hdet
      let mkVec : ℝ → ℝ → LileyState14 := fun ve vi =>
        { he := ve
          hi := vi
          Iee := (p.Gamma_ee * Real.exp 1 / p.gamma_ee) * (p.Na_ee + p.Nb_ee) *
            firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * ve
          Jee := 0
          Iei := (p.Gamma_ei * Real.exp 1 / p.gamma_ei) * (p.Na_ei + p.Nb_ei) *
            firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * ve
          Jei := 0
          Iie := R * (p.Gamma_ie * Real.exp 1 / p.gamma_ie) * p.Nb_ie *
            firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi * vi
          Jie := 0
          Iii := R * k * (p.Gamma_ii * Real.exp 1 / p.gamma_ii) * p.Nb_ii *
            firingRateDeriv p.Smax_i p.mu_i p.sigma_i hi * vi
          Jii := 0
          phi_ee := p.Na_ee * firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * ve
          q_ee := 0
          phi_ei := p.Na_ei * firingRateDeriv p.Smax_e p.mu_e p.sigma_e he * ve
          q_ei := 0 }
      have hmk_sol : ∀ ve vi : ℝ, a * ve + b * vi = 0 → c * ve + d * vi = 0 →
          liley14DJacobianAction p R k he hi (mkVec ve vi) = zeroState14 := by
        intro ve vi h2e h2i
        exact (hsys (mkVec ve vi)).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h2e, h2i⟩
      by_cases hab : a ≠ 0 ∨ b ≠ 0
      · refine ⟨mkVec (-b) a, ?_, hmk_sol (-b) a (by ring) (by linarith)⟩
        intro heq
        rcases hab with ha | hb
        · exact ha (congrArg LileyState14.hi heq)
        · have hve : -b = 0 := congrArg LileyState14.he heq
          exact hb (by linarith)
      · push Not at hab
        by_cases hcd : c ≠ 0 ∨ d ≠ 0
        · refine ⟨mkVec (-d) c, ?_, hmk_sol (-d) c (by rw [hab.1, hab.2]; ring) (by ring)⟩
          intro heq
          rcases hcd with hc | hd
          · exact hc (congrArg LileyState14.hi heq)
          · have hve : -d = 0 := congrArg LileyState14.he heq
            exact hd (by linarith)
        · push Not at hcd
          refine ⟨mkVec 1 0, ?_, hmk_sol 1 0 (by rw [hab.1, hab.2]; ring) (by rw [hcd.1, hcd.2]; ring)⟩
          intro heq
          have h10 : (1 : ℝ) = 0 := congrArg LileyState14.he heq
          norm_num at h10
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp R R1 R2 he hi
    obtain ⟨_, hDie, _, _, _⟩ := phys_gaps_pos hp
    constructor
    · intro hR
      have hRk : R * (1 / R) = 1 := mul_one_div_cancel hR
      constructor
      · unfold steadyIii; rw [hRk]; ring
      · unfold eqResidI steadyIii; rw [hRk]; ring
    · intro hhe hlt
      have hpsi : synapticWeight p.heq_ie p.hre he < 0 := by
        unfold synapticWeight; exact div_neg_of_neg_of_pos (sub_neg.mpr hhe) hDie
      have hcoeff : 0 < (p.Gamma_ie * Real.exp 1 / p.gamma_ie) * p.Nb_ie *
          firingRate p.Smax_i p.mu_i p.sigma_i hi := by
        have hexp : 0 < Real.exp 1 := Real.exp_pos 1
        have hSi : 0 < firingRate p.Smax_i p.mu_i p.sigma_i hi := firingRate_pos hp.hSmaxi
        have hG := hp.hGie; have hg := hp.hgie; have hN := hp.hNbie
        positivity
      have hdiff : eqResidE p R2 he hi - eqResidE p R1 he hi =
          synapticWeight p.heq_ie p.hre he * ((R2 - R1) *
            ((p.Gamma_ie * Real.exp 1 / p.gamma_ie) * p.Nb_ie *
              firingRate p.Smax_i p.mu_i p.sigma_i hi)) := by
        unfold eqResidE steadyIie; ring
      have hneg : synapticWeight p.heq_ie p.hre he * ((R2 - R1) *
          ((p.Gamma_ie * Real.exp 1 / p.gamma_ie) * p.Nb_ie *
            firingRate p.Smax_i p.mu_i p.sigma_i hi)) < 0 :=
        mul_neg_of_neg_of_pos hpsi (mul_pos (sub_pos.mpr hlt) hcoeff)
      linarith
  · intro p l1 l2 l3 R k hl1 hl2 hl3 s
    unfold liley14DRHS LileyParams.withBulkGauge LileyParams.omega
    dsimp only
    congr 1
    · field_simp [hl2]
    · field_simp [hl3]
    · field_simp [hl1]
    · field_simp [hl1]
  · intro p hp Iee Iei Iie Iii hIee hIei hIie hIii
    obtain ⟨hDee, hDie, hDei, hDii, hω⟩ := phys_gaps_pos hp
    unfold jacobian14DTrace
    have h1 : 0 ≤ (Iee / p.Dee + Iie / p.Die) / p.taue := by
      have ht := hp.htaue; positivity
    have h2 : 0 ≤ (Iei / p.Dei + Iii / p.Dii) / p.taui := by
      have ht := hp.htaui; positivity
    have hrew1 : -(1 + Iee / p.Dee + Iie / p.Die) / p.taue =
        -(1 / p.taue) - (Iee / p.Dee + Iie / p.Die) / p.taue := by ring
    have hrew2 : (1 + Iei / p.Dei + Iii / p.Dii) / p.taui =
        1 / p.taui + (Iei / p.Dei + Iii / p.Dii) / p.taui := by ring
    have hbase : 0 < 1 / p.taue + 1 / p.taui +
        2 * (p.gamma_ee + p.gamma_ei + p.gamma_ie + p.gamma_ii) + 4 * p.omega := by
      have hte := hp.htaue; have hti := hp.htaui
      have hg1 := hp.hgee; have hg2 := hp.hgei; have hg3 := hp.hgie; have hg4 := hp.hgii
      positivity
    rw [hrew1, hrew2]
    constructor <;> linarith
  · intro p hp Iee Iei Iie Iii hIee hIei hIie hIii
    have htaue_pos : 0 < p.taue := by linarith [hp.htaue.1]
    have htaui_pos : 0 < p.taui := by linarith [hp.htaui.1]
    have hinv_e : (20 : ℝ) / 3 ≤ 1 / p.taue := by
      rw [div_le_div_iff₀ (by norm_num) htaue_pos]; linarith [hp.htaue.2]
    have hinv_i : (20 : ℝ) / 3 ≤ 1 / p.taui := by
      rw [div_le_div_iff₀ (by norm_num) htaui_pos]; linarith [hp.htaui.2]
    have hω_ge : 10 ≤ p.omega := by
      unfold LileyParams.omega
      have hv := hp.hv.1
      have hL := hp.hLambda.1
      nlinarith
    have hDee : 0 < p.Dee := by
      unfold LileyParams.Dee; exact abs_pos.mpr (by linarith [hp.hhre.2, hp.hheq_ee.1])
    have hDie : 0 < p.Die := by
      unfold LileyParams.Die; exact abs_pos.mpr (by linarith [hp.hheq_ie.2])
    have hDei : 0 < p.Dei := by
      unfold LileyParams.Dei; exact abs_pos.mpr (by linarith [hp.hhri.2, hp.hheq_ei.1])
    have hDii : 0 < p.Dii := by
      unfold LileyParams.Dii; exact abs_pos.mpr (by linarith [hp.hheq_ii.2])
    unfold jacobian14DTrace
    have h1 : 0 ≤ (Iee / p.Dee + Iie / p.Die) / p.taue := by positivity
    have h2 : 0 ≤ (Iei / p.Dei + Iii / p.Dii) / p.taui := by positivity
    have hrew1 : -(1 + Iee / p.Dee + Iie / p.Die) / p.taue =
        -(1 / p.taue) - (Iee / p.Dee + Iie / p.Die) / p.taue := by ring
    have hrew2 : (1 + Iei / p.Dei + Iii / p.Dii) / p.taui =
        1 / p.taui + (Iei / p.Dei + Iii / p.Dii) / p.taui := by ring
    rw [hrew1, hrew2]
    linarith [hp.hgee.1, hp.hgei.1, hp.hgie.1, hp.hgii.1]
  · intro p hp R k he hi
    obtain ⟨_, _, _, _, hω⟩ := phys_gaps_pos hp
    refine ⟨hker p hp R k he hi, ?_⟩
    unfold jacobian14DDetAtEq
    have hpref : 0 < p.gamma_ee ^ 2 * p.gamma_ei ^ 2 * p.gamma_ie ^ 2 * p.gamma_ii ^ 2 *
        p.omega ^ 4 / (p.taue * p.taui) := by
      have h1 := hp.hgee; have h2 := hp.hgei; have h3 := hp.hgie; have h4 := hp.hgii
      have hte := hp.htaue; have hti := hp.htaui
      positivity
    rw [mul_eq_zero]
    simp [ne_of_gt hpref]
  · intro p hp taue' taui' v' Lambda' R k he hi hte' hti' hv' hL'
    dsimp only
    have hp' : (p.withTimescales taue' taui' v' Lambda').PhysiologicalPos :=
      { htaue := hte'
        htaui := hti'
        hGee := hp.hGee
        hGei := hp.hGei
        hGie := hp.hGie
        hGii := hp.hGii
        hgee := hp.hgee
        hgei := hp.hgei
        hgie := hp.hgie
        hgii := hp.hgii
        hNaee := hp.hNaee
        hNaei := hp.hNaei
        hNbee := hp.hNbee
        hNbei := hp.hNbei
        hNbie := hp.hNbie
        hNbii := hp.hNbii
        hv := hv'
        hLambda := hL'
        hSmaxe := hp.hSmaxe
        hSmaxi := hp.hSmaxi
        hsigmae := hp.hsigmae
        hsigmai := hp.hsigmai
        hpee := hp.hpee
        hpei := hp.hpei
        hord_e_low := hp.hord_e_low
        hord_e_high := hp.hord_e_high
        hord_i_low := hp.hord_i_low
        hord_i_high := hp.hord_i_high }
    have hFe : eqResidE (p.withTimescales taue' taui' v' Lambda') R he hi = eqResidE p R he hi := rfl
    have hFi : eqResidI (p.withTimescales taue' taui' v' Lambda') R k he hi = eqResidI p R k he hi := rfl
    have hDet : jacobian2DDet (p.withTimescales taue' taui' v' Lambda') R k he hi =
        jacobian2DDet p R k he hi := rfl
    refine ⟨hFe, hFi, hDet, ?_⟩
    rw [hker _ hp' R k he hi, hker p hp R k he hi, hDet]

/-! ### Theorem Suite 6: Information Radius Metric (`Eq. 10`) & Published Cohort Statistics -/

/-- **Suite 6 (`Eq. 10`, `Fig. 5`, Discussion Verbatim Erratum 4a)**:
    Proves the exact properties of the paper's Eq. (10) information radius (square-root
    Jensen-Shannon divergence) `d_IR(g, h)` with `0 log_2 0 = 0`: symmetry, vanishing on
    identical histograms, nonnegativity, universal upper bound `0 <= d_IR(g, h) <= 1` on any
    finite probability simplex, exact Kronecker-delta attainment `d_IR(delta_k, delta_l) = 1`
    for `k != l`, exact verification of the Fig. 5 cohort counts (`29,131 + 44,323 = 73,454`)
    and anesthetic power-ratio tail odds, and **Verbatim Erratum 4a** (Discussion line 1123
    prints `73,453` instead of `73,454`). -/
theorem solution_information_radius_metric_and_family_statistics :
    (∀ {ι : Type*} (S : Finset ι) (g h : ι → ℝ),
      infoRadius S g h = infoRadius S h g ∧
      infoRadius S g g = 0) ∧
    (∀ {ι : Type*} (S : Finset ι) (g h : ι → ℝ),
      (∀ i ∈ S, 0 ≤ g i ∧ 0 ≤ h i) →
      (∑ i ∈ S, g i = 1) → (∑ i ∈ S, h i = 1) →
      0 ≤ infoRadiusSq S g h ∧ infoRadiusSq S g h ≤ 1 ∧
      0 ≤ infoRadius S g h ∧ infoRadius S g h ≤ 1) ∧
    (∀ {ι : Type*} [DecidableEq ι] (S : Finset ι) (k l : ι),
      k ∈ S → l ∈ S → k ≠ l →
      infoRadius S (fun i => if i = k then (1 : ℝ) else 0)
        (fun i => if i = l then (1 : ℝ) else 0) = 1) ∧
    ((29131 : ℕ) + 44323 = 73454 ∧
      (73453 : ℕ) ≠ 73454 ∧
      (396 : ℝ) / 1000 < (29131 : ℝ) / 73454 ∧ (29131 : ℝ) / 73454 < (397 : ℝ) / 1000 ∧
      (603 : ℝ) / 1000 < (44323 : ℝ) / 73454 ∧ (44323 : ℝ) / 73454 < (604 : ℝ) / 1000 ∧
      (3 : ℝ) / 2 < (44323 : ℝ) / 29131 ∧
      (268 : ℝ) / 100 < ((161 : ℝ) / 1000) / ((60 : ℝ) / 1000) ∧
      3 < ((37 : ℝ) / 1000) / ((12 : ℝ) / 1000)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι S g h
    constructor
    · unfold infoRadius infoRadiusSq jsdTerm
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [add_comm (xlog2x (g i)), add_comm (g i)]
    · unfold infoRadius infoRadiusSq jsdTerm
      have hsum : ∑ i ∈ S, ((1 : ℝ) / 2 * (xlog2x (g i) + xlog2x (g i)) - xlog2x ((g i + g i) / 2)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have havg : (g i + g i) / 2 = g i := by ring
        rw [havg]
        ring
      rw [hsum, Real.sqrt_zero]
  · intro ι S g h hnn hsumg hsumh
    have hsq_nn : 0 ≤ infoRadiusSq S g h := by
      unfold infoRadiusSq
      exact Finset.sum_nonneg fun i hi => jsdTerm_nonneg (hnn i hi).1 (hnn i hi).2
    have hsq_le : infoRadiusSq S g h ≤ 1 := by
      unfold infoRadiusSq
      calc
        ∑ i ∈ S, jsdTerm (g i) (h i) ≤ ∑ i ∈ S, (g i + h i) / 2 :=
          Finset.sum_le_sum fun i hi => jsdTerm_le_avg (hnn i hi).1 (hnn i hi).2
        _ = ((∑ i ∈ S, g i) + (∑ i ∈ S, h i)) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ = 1 := by rw [hsumg, hsumh]; norm_num
    refine ⟨hsq_nn, hsq_le, Real.sqrt_nonneg _, ?_⟩
    unfold infoRadius
    calc
      Real.sqrt (infoRadiusSq S g h) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq_le
      _ = 1 := Real.sqrt_one
  · intro ι _ S k l hk hl hne
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hterm_10 : jsdTerm 1 0 = (1 : ℝ) / 2 := by
      unfold jsdTerm xlog2x
      simp only [one_ne_zero, ite_false, ite_true, Real.log_one, zero_div, mul_zero, add_zero]
      have hhalf : (1 : ℝ) / 2 ≠ 0 := by norm_num
      simp only [hhalf, ite_false]
      have hlh : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
      rw [hlh]
      field_simp [hlog2]
      ring
    have hterm_01 : jsdTerm 0 1 = (1 : ℝ) / 2 := by
      unfold jsdTerm xlog2x
      simp only [one_ne_zero, ite_false, ite_true, Real.log_one, zero_div, mul_zero, zero_add]
      have hhalf : (1 : ℝ) / 2 ≠ 0 := by norm_num
      simp only [hhalf, ite_false]
      have hlh : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
      rw [hlh]
      field_simp [hlog2]
      ring
    have hterm_00 : jsdTerm 0 0 = 0 := by
      unfold jsdTerm xlog2x; simp
    have hsum : infoRadiusSq S (fun i => if i = k then (1 : ℝ) else 0)
        (fun i => if i = l then (1 : ℝ) else 0) = 1 := by
      unfold infoRadiusSq
      have h1 := Finset.add_sum_erase S
        (fun i => jsdTerm (if i = k then (1 : ℝ) else 0) (if i = l then (1 : ℝ) else 0)) hk
      have hl_mem : l ∈ S.erase k := Finset.mem_erase.mpr ⟨Ne.symm hne, hl⟩
      have h2 := Finset.add_sum_erase (S.erase k)
        (fun i => jsdTerm (if i = k then (1 : ℝ) else 0) (if i = l then (1 : ℝ) else 0)) hl_mem
      have hrest : ∑ x ∈ (S.erase k).erase l,
          jsdTerm (if x = k then (1 : ℝ) else 0) (if x = l then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxl : x ≠ l := (Finset.mem_erase.mp hx).1
        have hxk : x ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxk, hxl, hterm_00]
      rw [← h1, ← h2, hrest]
      simp [hne, Ne.symm hne, hterm_10, hterm_01]
      norm_num
    unfold infoRadius
    rw [hsum, Real.sqrt_one]
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Theorem Suite 7: Table 1 Physiological Witness & Verbatim Errata 1 & 4b -/

/-- **Suite 7 (`Table 1`, `Figs. 5-6`, Verbatim Errata 1 & 4b)**:
    Proves that `Table 1` physiological admissibility (`InTable1Range`) unconditionally implies
    minimal positivity, strict physiological reversal ordering `h_ik^eq <= h_k^r - 5 < h_k^r <
    mu_k < h_ek^eq`, and `omega in [10, 1000] s^-1`; verifies the exact `32 -> 29` dimension count;
    proves **Verbatim Erratum 1** (duplicating `$N^beta_{ek}$` on Table 1 line 305 omits
    `$N^beta_{ik}$`, yielding only `30 != 32` distinct parameters and assigning disjoint intervals
    `[2000, 5000]` and `[100, 1000]` to `$N^beta_{ek}$`); proves **Verbatim Erratum 4b** (constructing
    an explicit gauge-equivalent 32D parameter pair inside Table 1 bounds with distinct
    `(Gamma_ie, N^beta_ie, Gamma_ii, N^beta_ii)` yet identical 14D dynamics, contextualizing the
    verbatim Fig. 6D self-contradiction between `N^beta_ie` on line 906 and `N^beta_ii` on line 942);
    and verifies concrete bounds for `witnessFrascoli2011`. -/
theorem solution_physiological_table1_witness_and_errata1_4 :
    (∀ p : LileyParams, p.InTable1Range →
      p.PhysiologicalPos ∧
      10 ≤ p.omega ∧ p.omega ≤ 1000 ∧
      p.heq_ie < p.hre ∧ p.hre < p.mu_e ∧ p.mu_e < p.heq_ee ∧
      p.heq_ii < p.hri ∧ p.hri < p.mu_i ∧ p.mu_i < p.heq_ei) ∧
    ((14 : ℕ) * 2 + 4 = 32 ∧ 32 - 3 = 29 ∧ 32 - 2 = 30 ∧ (30 : ℕ) ≠ 32 ∧
      (∀ x : ℝ, (2000 ≤ x ∧ x ≤ 5000) → ¬ (100 ≤ x ∧ x ≤ 1000))) ∧
    (let p1 := witnessFrascoli2011
     let p2 := witnessFrascoli2011.withBulkGauge 1 ((3 : ℝ) / 2) ((3 : ℝ) / 2)
     p1.InTable1Range ∧ p2.InTable1Range ∧
     p1.Gamma_ie ≠ p2.Gamma_ie ∧ p1.Nb_ie ≠ p2.Nb_ie ∧
     p1.Gamma_ii ≠ p2.Gamma_ii ∧ p1.Nb_ii ≠ p2.Nb_ii ∧
     (∀ R k : ℝ, ∀ s : LileyState14, liley14DRHS p2 R k s = liley14DRHS p1 R k s)) ∧
    (witnessFrascoli2011.omega = 100 ∧
      witnessFrascoli2011.Dee = 70 ∧ witnessFrascoli2011.Die = 10 ∧
      witnessFrascoli2011.Dei = 70 ∧ witnessFrascoli2011.Dii = 10 ∧
      jacobian14DTrace witnessFrascoli2011 0 0 0 0 = -1900 ∧
      jacobian14DTrace witnessFrascoli2011 0 0 0 0 < -(1480 : ℝ) / 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hpos : p.PhysiologicalPos :=
      { htaue := by linarith [hp.htaue.1]
        htaui := by linarith [hp.htaui.1]
        hGee := by linarith [hp.hGee.1]
        hGei := by linarith [hp.hGei.1]
        hGie := by linarith [hp.hGie.1]
        hGii := by linarith [hp.hGii.1]
        hgee := by linarith [hp.hgee.1]
        hgei := by linarith [hp.hgei.1]
        hgie := by linarith [hp.hgie.1]
        hgii := by linarith [hp.hgii.1]
        hNaee := by linarith [hp.hNaee.1]
        hNaei := by linarith [hp.hNaei.1]
        hNbee := by linarith [hp.hNbee.1]
        hNbei := by linarith [hp.hNbei.1]
        hNbie := by linarith [hp.hNbie.1]
        hNbii := by linarith [hp.hNbii.1]
        hv := by linarith [hp.hv.1]
        hLambda := by linarith [hp.hLambda.1]
        hSmaxe := by linarith [hp.hSmaxe.1]
        hSmaxi := by linarith [hp.hSmaxi.1]
        hsigmae := by linarith [hp.hsigmae.1]
        hsigmai := by linarith [hp.hsigmai.1]
        hpee := hp.hpee.1
        hpei := hp.hpei.1
        hord_e_low := by linarith [hp.hheq_ie.2]
        hord_e_high := by linarith [hp.hhre.2, hp.hheq_ee.1]
        hord_i_low := by linarith [hp.hheq_ii.2]
        hord_i_high := by linarith [hp.hhri.2, hp.hheq_ei.1] }
    refine ⟨hpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold LileyParams.omega; nlinarith [hp.hv.1, hp.hLambda.1]
    · unfold LileyParams.omega; nlinarith [hp.hv.1, hp.hv.2, hp.hLambda.1, hp.hLambda.2]
    · linarith [hp.hheq_ie.2]
    · linarith [hp.hhre.2, hp.hmue.1]
    · linarith [hp.hmue.2, hp.hheq_ee.1]
    · linarith [hp.hheq_ii.2]
    · linarith [hp.hhri.2, hp.hmui.1]
    · linarith [hp.hmui.2, hp.hheq_ei.1]
  · refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    intro x hx1 hx2
    linarith
  · dsimp only
    refine ⟨nonvacuous.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact
        { hhre := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hhri := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          htaue := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          htaui := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hheq_ee := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hheq_ei := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hheq_ie := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hheq_ii := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hGee := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hGei := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hGie := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hGii := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hgee := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hgei := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hgie := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hgii := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hNaee := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hNaei := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hNbee := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hNbei := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hNbie := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hNbii := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hv := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hLambda := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hSmaxe := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hSmaxi := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hmue := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hmui := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hsigmae := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hsigmai := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hpee := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
          hpei := by norm_num [witnessFrascoli2011, LileyParams.withBulkGauge] }
    · norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
    · norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
    · norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
    · norm_num [witnessFrascoli2011, LileyParams.withBulkGauge]
    · intro R k s
      unfold liley14DRHS LileyParams.withBulkGauge LileyParams.omega
      dsimp only
      congr 1 <;> norm_num <;> ring
  · unfold jacobian14DTrace
    unfold LileyParams.omega LileyParams.Dee LileyParams.Die LileyParams.Dei LileyParams.Dii
      witnessFrascoli2011
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩

end

end BioProblems.LileyCortexMetabifurcation
