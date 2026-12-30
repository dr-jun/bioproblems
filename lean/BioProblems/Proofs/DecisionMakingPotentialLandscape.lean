import BioProblems.Statements.DecisionMakingPotentialLandscape

/-!
# Proofs for Quantifying the Landscape of Decision Making From Spiking Neural Networks

Complete machine-checked Lean 4 proofs for Leijun Ye and Chunhe Li (2021),
*Frontiers in Computational Neuroscience* 15:740601
(DOI:10.3389/fncom.2021.740601, PMID:34776914, PMC8581041).
-/

namespace BioProblems.DecisionMakingPotentialLandscape

/-! ### Helper Lemmas for Theorem 1 -/

private lemma nmdaDenom_pos {Mg : ℝ} (hMg : 0 < Mg) (V : ℝ) :
    0 < 1 + (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V) := by
  have hexp : 0 < Real.exp (-(62 / 1000 : ℝ) * V) := Real.exp_pos _
  positivity

private lemma nmdaDenom_gt_one {Mg : ℝ} (hMg : 0 < Mg) (V : ℝ) :
    1 < 1 + (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V) := by
  have hexp : 0 < Real.exp (-(62 / 1000 : ℝ) * V) := Real.exp_pos _
  have hpos : 0 < (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V) := by positivity
  linarith

private lemma hasDerivAt_nmdaUnitCurrent {Mg : ℝ} (hMg : 0 < Mg) (V : ℝ) :
    HasDerivAt (nmdaUnitCurrent Mg) (nmdaSlopeConductance Mg V) V := by
  set c : ℝ := Mg / (357 / 100 : ℝ)
  set g : ℝ := 62 / 1000
  have hDpos : 0 < 1 + c * Real.exp (-g * V) := nmdaDenom_pos hMg V
  have hDne : 1 + c * Real.exp (-g * V) ≠ 0 := ne_of_gt hDpos
  have hlin : HasDerivAt (fun v : ℝ => -g * v) (-g) V := by
    simpa using (hasDerivAt_id V).const_mul (-g)
  have hexp : HasDerivAt (fun v : ℝ => Real.exp (-g * v)) (Real.exp (-g * V) * (-g)) V :=
    hlin.exp
  have hden : HasDerivAt (fun v : ℝ => 1 + c * Real.exp (-g * v))
      (c * (Real.exp (-g * V) * (-g))) V := by
    simpa using (hexp.const_mul c).const_add (1 : ℝ)
  have hinv : HasDerivAt (nmdaMgBlock Mg)
      (-(c * (Real.exp (-g * V) * (-g))) / (1 + c * Real.exp (-g * V)) ^ 2) V :=
    hden.inv hDne
  have hmul : HasDerivAt (nmdaUnitCurrent Mg)
      (1 * nmdaMgBlock Mg V +
        V * (-(c * (Real.exp (-g * V) * (-g))) / (1 + c * Real.exp (-g * V)) ^ 2)) V :=
    (hasDerivAt_id V).mul hinv
  convert hmul using 1
  unfold nmdaSlopeConductance nmdaMgBlock
  change (1 + c * Real.exp (-g * V) * (1 + g * V)) / (1 + c * Real.exp (-g * V)) ^ 2 =
    1 * (1 + c * Real.exp (-g * V))⁻¹ +
      V * (-(c * (Real.exp (-g * V) * (-g))) / (1 + c * Real.exp (-g * V)) ^ 2)
  field_simp [hDne]
  ring

theorem solution_hebbian_connectivity_and_nmda_block :
    StatementHebbianConnectivityAndNMDABlock := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f wp hf
    have h1f : 1 - f ≠ 0 := sub_ne_zero.mpr (Ne.symm hf)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold hebbianWeightMinus
      field_simp [h1f]
      ring
    · ext i
      fin_cases i <;>
        simp [excitatoryDriveMat, spontaneousVec, hebbianWeightMinus, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three] <;>
        field_simp [h1f] <;>
        ring
    · ext i
      fin_cases i <;>
        simp [excitatoryDriveMat, wtaVec3, hebbianWeightMinus, wtaEigenval, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three] <;>
        field_simp [h1f] <;>
        ring
    · ext i
      fin_cases i <;>
        simp [excitatoryDriveMat, doubleUpVec, hebbianWeightMinus, doubleUpEigenval, wtaEigenval,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        field_simp [h1f] <;>
        ring
    · unfold wtaEigenval hebbianWeightMinus
      ring
    · intro kEI kIE kII
      ext i
      fin_cases i <;>
        simp [fullEIDriveMat, wtaVec4, hebbianWeightMinus, wtaEigenval, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four] <;>
        field_simp [h1f] <;>
        ring
  · intro f wp hf0 hfhalf
    have h1f : 0 < 1 - f := by linarith
    have h12f : 0 < 1 - 2 * f := by linarith
    have h12f_lt : 1 - 2 * f < 1 := by linarith
    have hwm_eq : hebbianWeightMinus f wp = (1 - f * wp) / (1 - f) := by
      unfold hebbianWeightMinus
      field_simp [ne_of_gt h1f]
      ring
    have hiff : (1 < wp ∧ wp < f⁻¹) ↔
        (0 < hebbianWeightMinus f wp ∧ hebbianWeightMinus f wp < 1) := by
      constructor
      · rintro ⟨h1, h2⟩
        have hfwp : f * wp < 1 := by
          have := mul_lt_mul_of_pos_left h2 hf0
          rwa [mul_inv_cancel₀ (ne_of_gt hf0)] at this
        constructor
        · rw [hwm_eq]
          exact div_pos (by linarith) h1f
        · unfold hebbianWeightMinus
          have hpos : 0 < f * (wp - 1) / (1 - f) := div_pos (mul_pos hf0 (by linarith)) h1f
          linarith
      · rintro ⟨hpos, hlt⟩
        rw [hwm_eq] at hpos
        have h1m : 0 < 1 - f * wp := by
          by_contra hle
          push Not at hle
          have := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt h1f)
          linarith
        have hwp_lt : wp < f⁻¹ := by
          rw [← one_div, lt_div_iff₀ hf0]
          linarith
        unfold hebbianWeightMinus at hlt
        have hnum : 0 < f * (wp - 1) / (1 - f) := by linarith
        have hprod : 0 < f * (wp - 1) := by
          by_contra hle
          push Not at hle
          have := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt h1f)
          linarith
        have h1wp : 1 < wp := by nlinarith
        exact ⟨h1wp, hwp_lt⟩
    refine ⟨hiff, ?_⟩
    intro h1 h2
    have hwm := hiff.mp ⟨h1, h2⟩
    have hwta_eq : wtaEigenval f wp = 1 - hebbianWeightMinus f wp := by
      unfold wtaEigenval hebbianWeightMinus; ring
    have hwta_pos : 0 < wtaEigenval f wp := by linarith
    have hwta_lt : wtaEigenval f wp < 1 := by linarith
    unfold doubleUpEigenval
    refine ⟨mul_pos h12f hwta_pos, ?_, hwta_lt⟩
    nlinarith
  · intro f wp1 wp2 hf0 hfhalf hlt
    have h1f : 0 < 1 - f := by linarith
    have h12f : 0 < 1 - 2 * f := by linarith
    have hwta : wtaEigenval f wp1 < wtaEigenval f wp2 := by
      unfold wtaEigenval
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hf0) h1f
    refine ⟨hwta, ?_⟩
    unfold doubleUpEigenval
    exact mul_lt_mul_of_pos_left hwta h12f
  · intro mu c hmu hc0 hc1
    unfold stimulusRate1 stimulusRate2
    refine ⟨by ring, by ring, by nlinarith, by nlinarith⟩
  · intro gL gE gI VL VE hgL hgE hgI hVLVE
    unfold lifEquilibriumPotential
    have hden : 0 < gL + gE + gI := by linarith
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hden]
      nlinarith
    · rw [div_lt_iff₀ hden]
      nlinarith
  · intro Mg V hMg
    have hDpos : 0 < 1 + (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V) :=
      nmdaDenom_pos hMg V
    have hDgt : 1 < 1 + (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V) :=
      nmdaDenom_gt_one hMg V
    refine ⟨?_, ?_, hasDerivAt_nmdaUnitCurrent hMg V, ?_, ?_⟩
    · unfold nmdaMgBlock
      exact inv_pos.mpr hDpos
    · unfold nmdaMgBlock
      exact inv_lt_one_of_one_lt₀ hDgt
    · intro V2 hVlt
      unfold nmdaMgBlock
      have hD2pos : 0 < 1 + (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V2) :=
        nmdaDenom_pos hMg V2
      rw [inv_lt_inv₀ hDpos hD2pos]
      have hexp : Real.exp (-(62 / 1000 : ℝ) * V2) < Real.exp (-(62 / 1000 : ℝ) * V) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hc : 0 < Mg / (357 / 100 : ℝ) := by positivity
      nlinarith
    · intro Mg2 hMglt
      unfold nmdaMgBlock
      have hMg2 : 0 < Mg2 := lt_trans hMg hMglt
      have hD2pos : 0 < 1 + (Mg2 / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V) :=
        nmdaDenom_pos hMg2 V
      rw [inv_lt_inv₀ hD2pos hDpos]
      have hexp : 0 < Real.exp (-(62 / 1000 : ℝ) * V) := Real.exp_pos _
      have hdiv : Mg / (357 / 100 : ℝ) < Mg2 / (357 / 100 : ℝ) := by linarith
      nlinarith
  · have hneg : ∀ V : ℝ, -70 ≤ V → V ≤ -50 → nmdaSlopeConductance 1 V < 0 := by
      intro V _ hVle
      unfold nmdaSlopeConductance
      have hDpos : 0 < 1 + ((1 : ℝ) / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V) :=
        nmdaDenom_pos (by norm_num) V
      have hden_pos : 0 < (1 + ((1 : ℝ) / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V)) ^ 2 :=
        sq_pos_of_pos hDpos
      apply div_neg_of_neg_of_pos _ hden_pos
      have hexp_ge : (41 / 10 : ℝ) ≤ Real.exp (-(62 / 1000 : ℝ) * V) := by
        have h1 := Real.add_one_le_exp (-(62 / 1000 : ℝ) * V)
        linarith
      have hfac_le : 1 + (62 / 1000 : ℝ) * V ≤ -(21 / 10 : ℝ) := by linarith
      have hprod : Real.exp (-(62 / 1000 : ℝ) * V) * (1 + (62 / 1000 : ℝ) * V) ≤
          (41 / 10 : ℝ) * (-(21 / 10 : ℝ)) := by nlinarith
      nlinarith
    have hpos : ∀ Mg V : ℝ, 0 < Mg → -(500 / 31 : ℝ) ≤ V → 0 < nmdaSlopeConductance Mg V := by
      intro Mg V hMg hVge
      unfold nmdaSlopeConductance
      have hDpos : 0 < 1 + (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V) :=
        nmdaDenom_pos hMg V
      have hden_pos : 0 < (1 + (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V)) ^ 2 :=
        sq_pos_of_pos hDpos
      apply div_pos _ hden_pos
      have hfac : 0 ≤ 1 + (62 / 1000 : ℝ) * V := by linarith
      have hexp : 0 < Real.exp (-(62 / 1000 : ℝ) * V) := Real.exp_pos _
      have hterm : 0 ≤ (Mg / (357 / 100 : ℝ)) * Real.exp (-(62 / 1000 : ℝ) * V) *
          (1 + (62 / 1000 : ℝ) * V) := by positivity
      linarith
    refine ⟨hneg, hpos, ?_⟩
    have hcont : ContinuousOn (nmdaSlopeConductance 1) (Set.Icc (-50 : ℝ) (-16 : ℝ)) := by
      unfold nmdaSlopeConductance
      refine Continuous.continuousOn ?_
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro v
        exact ne_of_gt (sq_pos_of_pos (nmdaDenom_pos (by norm_num) v))
    have hlt50 : nmdaSlopeConductance 1 (-50) < 0 := hneg (-50) (by norm_num) (le_refl _)
    have hgt16 : 0 < nmdaSlopeConductance 1 (-16) := hpos 1 (-16) (by norm_num) (by norm_num)
    have hmem : (0 : ℝ) ∈ Set.Icc (nmdaSlopeConductance 1 (-50)) (nmdaSlopeConductance 1 (-16)) :=
      ⟨le_of_lt hlt50, le_of_lt hgt16⟩
    obtain ⟨Vstar, ⟨hVge, hVle⟩, hzero⟩ :=
      intermediate_value_Icc (by norm_num : (-50 : ℝ) ≤ -16) hcont hmem
    refine ⟨Vstar, ?_, ?_, hzero⟩
    · refine lt_of_le_of_ne hVge ?_
      intro heq
      rw [← heq] at hzero
      linarith
    · refine lt_of_le_of_ne hVle ?_
      intro heq
      rw [heq] at hzero
      linarith

/-! ### Helper Lemmas for Theorem 2 -/

private lemma hasDerivAt_nmdaIntegratingFactor {td tr alpha x0 : ℝ}
    (htr : 0 < tr) (t : ℝ) :
    HasDerivAt (nmdaIntegratingFactor td tr alpha x0)
      (nmdaIntegratingFactor td tr alpha x0 t * (1 / td + alpha * x0 * Real.exp (-t / tr))) t := by
  have h1 : HasDerivAt (fun u : ℝ => u / td) (1 / td) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).div_const td
  have h2 : HasDerivAt (fun u : ℝ => -u / tr) (-1 / tr) t := by
    simpa using (hasDerivAt_id t).neg.div_const tr
  have h3 : HasDerivAt (fun u : ℝ => Real.exp (-u / tr)) (Real.exp (-t / tr) * (-1 / tr)) t :=
    h2.exp
  have h4 : HasDerivAt (fun u : ℝ => 1 - Real.exp (-u / tr)) (-(Real.exp (-t / tr) * (-1 / tr))) t := by
    simpa [sub_eq_add_neg] using h3.neg.const_add (1 : ℝ)
  have h5 : HasDerivAt (fun u : ℝ => alpha * tr * x0 * (1 - Real.exp (-u / tr)))
      (alpha * tr * x0 * (-(Real.exp (-t / tr) * (-1 / tr)))) t :=
    h4.const_mul (alpha * tr * x0)
  have h6 : HasDerivAt
      (fun u : ℝ => u / td + alpha * tr * x0 * (1 - Real.exp (-u / tr)))
      (1 / td + alpha * x0 * Real.exp (-t / tr)) t := by
    refine (h1.add h5).congr_deriv ?_
    have htrne : tr ≠ 0 := ne_of_gt htr
    field_simp [htrne]
  exact h6.exp

theorem solution_nmda_gating_invariance_and_kinetics :
    StatementNMDAGatingInvarianceAndKinetics := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro td tr alpha x0 s htd htr halpha hx0 hs0_lo hs0_hi hode t ht
    let μ : ℝ → ℝ := nmdaIntegratingFactor td tr alpha x0
    let f1 : ℝ → ℝ := fun u => μ u * s u
    let f2 : ℝ → ℝ := fun u => μ u * (1 - s u)
    have hμ0 : μ 0 = 1 := by
      simp [μ, nmdaIntegratingFactor]
    have hμ_pos : ∀ u : ℝ, 0 < μ u := fun u => Real.exp_pos _
    have hf1_deriv : ∀ u : ℝ, 0 ≤ u →
        HasDerivAt f1 (μ u * (alpha * x0 * Real.exp (-u / tr))) u := by
      intro u hu
      have hprod := (hasDerivAt_nmdaIntegratingFactor (td := td) (alpha := alpha) (x0 := x0) htr u).mul (hode u hu)
      refine hprod.congr_deriv ?_
      dsimp only [μ]
      ring
    have hf2_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivAt f2 (μ u / td) u := by
      intro u hu
      have h1ms : HasDerivAt (fun v => 1 - s v)
          (-(-s u / td + alpha * x0 * Real.exp (-u / tr) * (1 - s u))) u := by
        simpa [sub_eq_add_neg] using (hode u hu).neg.const_add (1 : ℝ)
      have hprod := (hasDerivAt_nmdaIntegratingFactor (td := td) (alpha := alpha) (x0 := x0) htr u).mul h1ms
      refine hprod.congr_deriv ?_
      dsimp only [μ]
      ring
    have hf1_cont : ContinuousOn f1 (Set.Ici (0 : ℝ)) :=
      fun u hu => (hf1_deriv u hu).continuousAt.continuousWithinAt
    have hf2_cont : ContinuousOn f2 (Set.Ici (0 : ℝ)) :=
      fun u hu => (hf2_deriv u hu).continuousAt.continuousWithinAt
    have hf1_mono : MonotoneOn f1 (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf1_cont ?_ ?_
      · intro u hu
        rw [interior_Ici] at hu
        exact (hf1_deriv u (le_of_lt hu)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        rw [(hf1_deriv u (le_of_lt hu)).deriv]
        have hμu : 0 < μ u := hμ_pos u
        have hexp : 0 < Real.exp (-u / tr) := Real.exp_pos _
        positivity
    have hf2_smono : StrictMonoOn f2 (Set.Ici (0 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf2_cont ?_
      intro u hu
      rw [interior_Ici] at hu
      rw [(hf2_deriv u (le_of_lt hu)).deriv]
      exact div_pos (hμ_pos u) htd
    have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (le_refl 0)
    have hμt : 0 < μ t := hμ_pos t
    have h1_le : s 0 ≤ μ t * s t := by
      have := hf1_mono h0_mem ht ht
      simpa [f1, hμ0] using this
    have h2_le : 1 - s 0 ≤ μ t * (1 - s t) := by
      have := hf2_smono.monotoneOn h0_mem ht ht
      simpa [f2, hμ0] using this
    have hs_ge : s 0 / μ t ≤ s t := (div_le_iff₀ hμt).mpr (by linarith)
    have h1ms_ge : (1 - s 0) / μ t ≤ 1 - s t := (div_le_iff₀ hμt).mpr (by linarith)
    have hs_nn : 0 ≤ s t := le_trans (div_nonneg hs0_lo (le_of_lt hμt)) hs_ge
    have hs_le1 : s t ≤ 1 := by
      have : 0 ≤ (1 - s 0) / μ t := div_nonneg (by linarith) (le_of_lt hμt)
      linarith
    refine ⟨hs_nn, hs_le1, hs_ge, h1ms_ge, ?_, ?_⟩
    · intro ht_pos
      have hlt : f2 0 < f2 t := hf2_smono h0_mem ht ht_pos
      have h2_lt : 1 - s 0 < μ t * (1 - s t) := by simpa [f2, hμ0] using hlt
      have hprod_pos : 0 < μ t * (1 - s t) := by linarith
      have h1ms_pos : 0 < 1 - s t := by nlinarith
      linarith
    · intro hx0_pos ht_pos
      have hf1_smono : StrictMonoOn f1 (Set.Ici (0 : ℝ)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici 0) hf1_cont ?_
        intro u hu
        rw [interior_Ici] at hu
        rw [(hf1_deriv u (le_of_lt hu)).deriv]
        have hμu : 0 < μ u := hμ_pos u
        have hexp : 0 < Real.exp (-u / tr) := Real.exp_pos _
        positivity
      have hlt : f1 0 < f1 t := hf1_smono h0_mem ht ht_pos
      have h1_lt : s 0 < μ t * s t := by simpa [f1, hμ0] using hlt
      have hprod_pos : 0 < μ t * s t := by linarith
      nlinarith
  · intro alpha tr td nu halpha htr htd hnu
    dsimp only
    set c : ℝ := alpha * tr * td
    have hc : 0 < c := by positivity
    have hden : 0 < 1 + c * nu := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold nmdaMeanFieldSteady
      positivity
    · unfold nmdaMeanFieldSteady
      rw [div_lt_one hden]
      linarith
    · unfold nmdaMeanFieldSteady
      field_simp [ne_of_gt htd, ne_of_gt hden]
      ring
    · intro nu2 hlt
      unfold nmdaMeanFieldSteady
      have hnu2 : 0 ≤ nu2 := le_of_lt (lt_of_le_of_lt hnu hlt)
      have hden2 : 0 < 1 + c * nu2 := by positivity
      rw [div_lt_div_iff₀ hden hden2]
      have : c * nu < c * nu2 := mul_lt_mul_of_pos_left hlt hc
      nlinarith
    · intro nu1 nu2 lam hnu1 hnu2 hlam0 hlam1
      unfold nmdaMeanFieldSteady
      set a : ℝ := c * nu1
      set b : ℝ := c * nu2
      have ha : 0 ≤ a := by positivity
      have hb : 0 ≤ b := by positivity
      have h1a : 0 < 1 + a := by linarith
      have h1b : 0 < 1 + b := by linarith
      have h1m : 0 < 1 + c * (lam * nu1 + (1 - lam) * nu2) := by
        have : 0 ≤ lam * nu1 + (1 - lam) * nu2 := by nlinarith
        positivity
      have hdiff :
          c * (lam * nu1 + (1 - lam) * nu2) / (1 + c * (lam * nu1 + (1 - lam) * nu2)) -
            (lam * (a / (1 + a)) + (1 - lam) * (b / (1 + b))) =
          lam * (1 - lam) * (a - b) ^ 2 /
            ((1 + a) * (1 + b) * (1 + c * (lam * nu1 + (1 - lam) * nu2))) := by
        have hrew : c * (lam * nu1 + (1 - lam) * nu2) = lam * a + (1 - lam) * b := by
          simp only [a, b]; ring
        rw [hrew] at h1m ⊢
        field_simp [ne_of_gt h1a, ne_of_gt h1b, ne_of_gt h1m]
        ring
      have hnn : 0 ≤ lam * (1 - lam) * (a - b) ^ 2 /
          ((1 + a) * (1 + b) * (1 + c * (lam * nu1 + (1 - lam) * nu2))) := by
        have h1ml : 0 ≤ 1 - lam := by linarith
        positivity
      have : lam * (a / (1 + a)) + (1 - lam) * (b / (1 + b)) ≤
          c * (lam * nu1 + (1 - lam) * nu2) / (1 + c * (lam * nu1 + (1 - lam) * nu2)) := by
        linarith
      simpa [a, b, c] using this
  · intro nu _
    unfold nmdaMeanFieldSteady
    ring
  · intro td alpha xbar s htd halpha hxbar hode
    dsimp only
    set sStar : ℝ := alpha * xbar * td / (1 + alpha * xbar * td)
    set r : ℝ := 1 / td + alpha * xbar
    have hden : 0 < 1 + alpha * xbar * td := by positivity
    let g : ℝ → ℝ := fun u => (s u - sStar) * Real.exp (r * u)
    have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := by
      intro u
      have h1 : HasDerivAt (fun v => s v - sStar) (-s u / td + alpha * xbar * (1 - s u)) u :=
        (hode u).sub_const sStar
      have h2 : HasDerivAt (fun v => Real.exp (r * v)) (Real.exp (r * u) * r) u := by
        simpa using ((hasDerivAt_id u).const_mul r).exp
      have hprod := h1.mul h2
      refine hprod.congr_deriv ?_
      have hzero : (-s u / td + alpha * xbar * (1 - s u)) + (s u - sStar) * r = 0 := by
        simp only [sStar, r]
        field_simp [ne_of_gt htd, ne_of_gt hden]
        ring
      linear_combination (Real.exp (r * u)) * hzero
    have hg_const : ∀ t : ℝ, g t = g 0 := by
      intro t
      exact is_const_of_deriv_eq_zero (fun u => (hg_deriv u).differentiableAt)
        (fun u => (hg_deriv u).deriv) t 0
    intro t
    have ht_eq := hg_const t
    simp only [g, mul_zero, Real.exp_zero, mul_one] at ht_eq
    have hexp_mul : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
      rw [← Real.exp_add]
      have : r * t + -r * t = 0 := by ring
      rw [this, Real.exp_zero]
    calc s t - sStar = (s t - sStar) * (Real.exp (r * t) * Real.exp (-r * t)) := by
          rw [hexp_mul, mul_one]
      _ = ((s t - sStar) * Real.exp (r * t)) * Real.exp (-r * t) := by ring
      _ = (s 0 - sStar) * Real.exp (-r * t) := by rw [ht_eq]
  · intro T tau hT htau
    unfold linearSynapsePeriodicPeak
    set e : ℝ := Real.exp (-T / tau)
    have hneg : -T / tau < 0 := div_neg_of_neg_of_pos (by linarith) htau
    have hexp_pos : 0 < e := Real.exp_pos _
    have hexp_lt : e < 1 := Real.exp_lt_one_iff.mpr hneg
    have h1me_pos : 0 < 1 - e := by linarith
    have h1me_lt : 1 - e < 1 := by linarith
    refine ⟨one_lt_inv₀ h1me_pos |>.mpr h1me_lt, ?_, by linarith⟩
    field_simp [ne_of_gt h1me_pos]
    ring

/-! ### Helper Lemmas for Theorem 3 -/

private lemma hasDerivAt_rotDensity_x1 (a x1 x2 : ℝ) :
    HasDerivAt (fun u => rotDensity a u x2) (-a * x1 * rotDensity a x1 x2) x1 := by
  have h1 : HasDerivAt (fun u : ℝ => -a * (u ^ 2 + x2 ^ 2) / 2) (-a * x1) x1 := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x1 ^ (2 - 1)) x1 := hasDerivAt_pow 2 x1
    have hadd : HasDerivAt (fun u : ℝ => u ^ 2 + x2 ^ 2) (2 * x1) x1 := by
      simpa using hsq.add_const (x2 ^ 2)
    have hmul := (hadd.const_mul (-a)).div_const (2 : ℝ)
    refine hmul.congr_deriv ?_
    ring
  have h2 := (h1.exp).const_mul (a / (2 * Real.pi))
  refine h2.congr_deriv ?_
  unfold rotDensity
  ring

private lemma hasDerivAt_rotDensity_x2 (a x1 x2 : ℝ) :
    HasDerivAt (fun v => rotDensity a x1 v) (-a * x2 * rotDensity a x1 x2) x2 := by
  have h1 : HasDerivAt (fun v : ℝ => -a * (x1 ^ 2 + v ^ 2) / 2) (-a * x2) x2 := by
    have hsq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * x2 ^ (2 - 1)) x2 := hasDerivAt_pow 2 x2
    have hadd : HasDerivAt (fun v : ℝ => x1 ^ 2 + v ^ 2) (2 * x2) x2 := by
      simpa using hsq.const_add (x1 ^ 2)
    have hmul := (hadd.const_mul (-a)).div_const (2 : ℝ)
    refine hmul.congr_deriv ?_
    ring
  have h2 := (h1.exp).const_mul (a / (2 * Real.pi))
  refine h2.congr_deriv ?_
  unfold rotDensity
  ring

theorem solution_fokker_planck_landscape_flux_and_action :
    StatementFokkerPlanckLandscapeFluxAndAction := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D P F1 F2 dP1 dP2 hP
    dsimp only
    unfold fpFluxVec
    have hPne : P ≠ 0 := ne_of_gt hP
    refine ⟨by field_simp [hPne]; ring, by field_simp [hPne]; ring, ?_⟩
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> (field_simp [hPne]; linarith)
    · rintro ⟨h1, h2⟩
      constructor
      · have : F1 * P = D * dP1 := by
          have := congrArg (· * P) h1
          field_simp [hPne] at this
          linarith
        linarith
      · have : F2 * P = D * dP2 := by
          have := congrArg (· * P) h2
          field_simp [hPne] at this
          linarith
        linarith
  · intro D a omega x1 x2 hD ha
    dsimp only
    have hP_pos : 0 < rotDensity a x1 x2 := by
      unfold rotDensity
      have hpi : 0 < Real.pi := Real.pi_pos
      have hexp : 0 < Real.exp (-a * (x1 ^ 2 + x2 ^ 2) / 2) := Real.exp_pos _
      positivity
    have hP1 := hasDerivAt_rotDensity_x1 a x1 x2
    have hP2 := hasDerivAt_rotDensity_x2 a x1 x2
    refine ⟨hP_pos, hP1, hP2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold fpFluxVec rotDrift rotFlux
      ext <;> dsimp only <;> ring
    · have h := hP1.const_mul (-omega * x2)
      refine h.congr_deriv ?_
      unfold rotFlux
      dsimp only
      ring
    · have h := hP2.const_mul (omega * x1)
      refine h.congr_deriv ?_
      unfold rotFlux
      dsimp only
      ring
    · unfold rotFlux
      dsimp only
      ring
    · unfold rotFlux
      dsimp only
      ring
    · unfold rotEntropyProd rotFlux
      dsimp only
      field_simp [ne_of_gt hD, ne_of_gt hP_pos]
      ring
    · intro hom hr
      rw [show rotEntropyProd D a omega x1 x2 =
          (omega ^ 2 * (x1 ^ 2 + x2 ^ 2) / D) * rotDensity a x1 x2 by
        unfold rotEntropyProd rotFlux; dsimp only; field_simp [ne_of_gt hD, ne_of_gt hP_pos]; ring]
      have hom2 : 0 < omega ^ 2 := sq_pos_of_ne_zero hom
      have hr_nn : 0 ≤ x1 ^ 2 + x2 ^ 2 := by positivity
      have hr_pos : 0 < x1 ^ 2 + x2 ^ 2 := lt_of_le_of_ne hr_nn (Ne.symm hr)
      positivity
  · intro Ps P1 P2 tau0 D hPs hP1 hP2 htau0 hD
    have hBH1 : barrierHeight Ps P1 = Real.log (P1 / Ps) := by
      unfold barrierHeight potentialLandscape
      rw [Real.log_div (ne_of_gt hP1) (ne_of_gt hPs)]
      ring
    have hBH2 : barrierHeight Ps P2 = Real.log (P2 / Ps) := by
      unfold barrierHeight potentialLandscape
      rw [Real.log_div (ne_of_gt hP2) (ne_of_gt hPs)]
      ring
    have hRB : relativeBarrierHeight Ps P1 P2 = Real.log (P1 / P2) := by
      unfold relativeBarrierHeight barrierHeight potentialLandscape
      rw [Real.log_div (ne_of_gt hP1) (ne_of_gt hP2)]
      ring
    refine ⟨hBH1, hBH2, hRB, ?_, ?_, ?_, ?_, ?_⟩
    · intro hlt
      rw [hBH1]
      exact Real.log_pos ((one_lt_div hPs).mpr hlt)
    · rw [hRB]
      constructor
      · intro h
        have h1 : P1 / P2 = 1 := by
          have := congrArg Real.exp h
          rw [Real.exp_log (div_pos hP1 hP2), Real.exp_zero] at this
          exact this
        exact (div_eq_one_iff_eq (ne_of_gt hP2)).mp h1
      · intro heq
        rw [heq, div_self (ne_of_gt hP2), Real.log_one]
    · rw [hRB]
      constructor
      · intro h
        have h1 : 1 < P1 / P2 := by
          have := Real.exp_lt_exp.mpr h
          rwa [Real.exp_zero, Real.exp_log (div_pos hP1 hP2)] at this
        exact (one_lt_div hP2).mp h1
      · intro hlt
        exact Real.log_pos ((one_lt_div hP2).mpr hlt)
    · unfold kramersMFPT relativeBarrierHeight
      rw [mul_div_mul_left _ _ (ne_of_gt htau0), ← Real.exp_sub, Real.log_exp]
      ring
    · intro Delta hDelta
      unfold kramersMFPT
      have hadd : (barrierHeight Ps P1 + Delta) / D = barrierHeight Ps P1 / D + Delta / D := by
        ring
      have heq : tau0 * Real.exp ((barrierHeight Ps P1 + Delta) / D) =
          tau0 * Real.exp (barrierHeight Ps P1 / D) * Real.exp (Delta / D) := by
        rw [hadd, Real.exp_add]
        ring
      refine ⟨heq, ?_⟩
      rw [heq]
      have h1 : 1 < Real.exp (Delta / D) := Real.one_lt_exp_iff.mpr (div_pos hDelta hD)
      have hpos : 0 < tau0 * Real.exp (barrierHeight Ps P1 / D) := by positivity
      nlinarith
  · intro D F1 F2 v1 v2 hD
    unfold omLagrangian
    field_simp [ne_of_gt hD]
    ring
  · intro D a omega R hD ha hR
    dsimp only
    have hpt_upper : ∀ theta : ℝ,
        omLagrangian D (rotDrift D a omega (semiUpper R theta).1 (semiUpper R theta).2).1
          (rotDrift D a omega (semiUpper R theta).1 (semiUpper R theta).2).2
          (semiUpperVel R theta).1 (semiUpperVel R theta).2 =
        R ^ 2 * ((1 + omega) ^ 2 + (D * a) ^ 2) / (4 * D) := by
      intro theta
      unfold omLagrangian rotDrift semiUpper semiUpperVel
      dsimp only
      have hsq := Real.sin_sq_add_cos_sq theta
      have hnum :
          (R * Real.sin theta - (-D * a * (-R * Real.cos theta) - omega * (R * Real.sin theta))) ^ 2 +
          (R * Real.cos theta - (-D * a * (R * Real.sin theta) + omega * (-R * Real.cos theta))) ^ 2 =
          R ^ 2 * ((1 + omega) ^ 2 + (D * a) ^ 2) * (Real.sin theta ^ 2 + Real.cos theta ^ 2) := by
        ring
      rw [hnum, hsq, mul_one]
    have hpt_lower : ∀ theta : ℝ,
        omLagrangian D (rotDrift D a omega (semiLower R theta).1 (semiLower R theta).2).1
          (rotDrift D a omega (semiLower R theta).1 (semiLower R theta).2).2
          (semiLowerVel R theta).1 (semiLowerVel R theta).2 =
        R ^ 2 * ((1 - omega) ^ 2 + (D * a) ^ 2) / (4 * D) := by
      intro theta
      unfold omLagrangian rotDrift semiLower semiLowerVel
      dsimp only
      have hsq := Real.sin_sq_add_cos_sq theta
      have hnum :
          (R * Real.sin theta - (-D * a * (-R * Real.cos theta) - omega * (-R * Real.sin theta))) ^ 2 +
          (-R * Real.cos theta - (-D * a * (-R * Real.sin theta) + omega * (-R * Real.cos theta))) ^ 2 =
          R ^ 2 * ((1 - omega) ^ 2 + (D * a) ^ 2) * (Real.sin theta ^ 2 + Real.cos theta ^ 2) := by
        ring
      rw [hnum, hsq, mul_one]
    have hpt_upper_rev : ∀ theta : ℝ,
        omLagrangian D (rotDrift D a omega (semiUpper R theta).1 (semiUpper R theta).2).1
          (rotDrift D a omega (semiUpper R theta).1 (semiUpper R theta).2).2
          (-(semiUpperVel R theta).1) (-(semiUpperVel R theta).2) =
        R ^ 2 * ((1 - omega) ^ 2 + (D * a) ^ 2) / (4 * D) := by
      intro theta
      unfold omLagrangian rotDrift semiUpper semiUpperVel
      dsimp only
      have hsq := Real.sin_sq_add_cos_sq theta
      have hnum :
          (-(R * Real.sin theta) - (-D * a * (-R * Real.cos theta) - omega * (R * Real.sin theta))) ^ 2 +
          (-(R * Real.cos theta) - (-D * a * (R * Real.sin theta) + omega * (-R * Real.cos theta))) ^ 2 =
          R ^ 2 * ((1 - omega) ^ 2 + (D * a) ^ 2) * (Real.sin theta ^ 2 + Real.cos theta ^ 2) := by
        ring
      rw [hnum, hsq, mul_one]
    have hpt_lower_rev : ∀ theta : ℝ,
        omLagrangian D (rotDrift D a omega (semiLower R theta).1 (semiLower R theta).2).1
          (rotDrift D a omega (semiLower R theta).1 (semiLower R theta).2).2
          (-(semiLowerVel R theta).1) (-(semiLowerVel R theta).2) =
        R ^ 2 * ((1 + omega) ^ 2 + (D * a) ^ 2) / (4 * D) := by
      intro theta
      unfold omLagrangian rotDrift semiLower semiLowerVel
      dsimp only
      have hsq := Real.sin_sq_add_cos_sq theta
      have hnum :
          (-(R * Real.sin theta) - (-D * a * (-R * Real.cos theta) - omega * (-R * Real.sin theta))) ^ 2 +
          (-(-R * Real.cos theta) - (-D * a * (-R * Real.sin theta) + omega * (-R * Real.cos theta))) ^ 2 =
          R ^ 2 * ((1 + omega) ^ 2 + (D * a) ^ 2) * (Real.sin theta ^ 2 + Real.cos theta ^ 2) := by
        ring
      rw [hnum, hsq, mul_one]
    have hSu :
        (∫ theta in (0 : ℝ)..Real.pi,
          omLagrangian D (rotDrift D a omega (semiUpper R theta).1 (semiUpper R theta).2).1
            (rotDrift D a omega (semiUpper R theta).1 (semiUpper R theta).2).2
            (semiUpperVel R theta).1 (semiUpperVel R theta).2) =
        Real.pi * R ^ 2 * ((1 + omega) ^ 2 + (D * a) ^ 2) / (4 * D) := by
      simp_rw [hpt_upper]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hSl :
        (∫ theta in (0 : ℝ)..Real.pi,
          omLagrangian D (rotDrift D a omega (semiLower R theta).1 (semiLower R theta).2).1
            (rotDrift D a omega (semiLower R theta).1 (semiLower R theta).2).2
            (semiLowerVel R theta).1 (semiLowerVel R theta).2) =
        Real.pi * R ^ 2 * ((1 - omega) ^ 2 + (D * a) ^ 2) / (4 * D) := by
      simp_rw [hpt_lower]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hSur :
        (∫ theta in (0 : ℝ)..Real.pi,
          omLagrangian D (rotDrift D a omega (semiUpper R theta).1 (semiUpper R theta).2).1
            (rotDrift D a omega (semiUpper R theta).1 (semiUpper R theta).2).2
            (-(semiUpperVel R theta).1) (-(semiUpperVel R theta).2)) =
        Real.pi * R ^ 2 * ((1 - omega) ^ 2 + (D * a) ^ 2) / (4 * D) := by
      simp_rw [hpt_upper_rev]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hSlr :
        (∫ theta in (0 : ℝ)..Real.pi,
          omLagrangian D (rotDrift D a omega (semiLower R theta).1 (semiLower R theta).2).1
            (rotDrift D a omega (semiLower R theta).1 (semiLower R theta).2).2
            (-(semiLowerVel R theta).1) (-(semiLowerVel R theta).2)) =
        Real.pi * R ^ 2 * ((1 + omega) ^ 2 + (D * a) ^ 2) / (4 * D) := by
      simp_rw [hpt_lower_rev]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    have hdiff :
        Real.pi * R ^ 2 * ((1 + omega) ^ 2 + (D * a) ^ 2) / (4 * D) -
        Real.pi * R ^ 2 * ((1 - omega) ^ 2 + (D * a) ^ 2) / (4 * D) =
        Real.pi * omega * R ^ 2 / D := by
      field_simp [ne_of_gt hD]
      ring
    refine ⟨hSu, hSl, by rw [hSur, hSl], by rw [hSlr, hSu], by rw [hSu, hSl, hdiff], ?_, ?_⟩
    · rw [hSu, hSl]
      constructor
      · intro heq
        have h0 : Real.pi * omega * R ^ 2 / D = 0 := by linarith
        have hpi : 0 < Real.pi := Real.pi_pos
        have hcoeff : Real.pi * R ^ 2 / D ≠ 0 := ne_of_gt (by positivity)
        have : omega * (Real.pi * R ^ 2 / D) = 0 := by
          rw [← h0]; ring
        exact (mul_eq_zero.mp this).resolve_right hcoeff
      · intro hom
        rw [hom]
        ring
    · intro hom
      have hpi : 0 < Real.pi := Real.pi_pos
      have hpos : 0 < Real.pi * omega * R ^ 2 / D := by positivity
      rw [hSu, hSl, hSur, hSlr]
      exact ⟨by linarith, by linarith⟩
  · intro K phi c rad t hK _ hball
    unfold avgTransitionPath
    dsimp only
    have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKr
    have hx_rew : (∑ k : Fin K, (phi k t).1) / (K : ℝ) - c.1 =
        (∑ k : Fin K, ((phi k t).1 - c.1)) / (K : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hKne]
    have hy_rew : (∑ k : Fin K, (phi k t).2) / (K : ℝ) - c.2 =
        (∑ k : Fin K, ((phi k t).2 - c.2)) / (K : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hKne]
    rw [hx_rew, hy_rew, div_pow, div_pow, ← add_div, div_le_iff₀ (sq_pos_of_pos hKr)]
    have hcs1 : (∑ k : Fin K, ((phi k t).1 - c.1)) ^ 2 ≤
        (K : ℝ) * ∑ k : Fin K, ((phi k t).1 - c.1) ^ 2 := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
          (f := fun k => (phi k t).1 - c.1)
    have hcs2 : (∑ k : Fin K, ((phi k t).2 - c.2)) ^ 2 ≤
        (K : ℝ) * ∑ k : Fin K, ((phi k t).2 - c.2) ^ 2 := by
      simpa [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
          (f := fun k => (phi k t).2 - c.2)
    have hsum_le :
        ∑ k : Fin K, (((phi k t).1 - c.1) ^ 2 + ((phi k t).2 - c.2) ^ 2) ≤ (K : ℝ) * rad ^ 2 := by
      calc ∑ k : Fin K, (((phi k t).1 - c.1) ^ 2 + ((phi k t).2 - c.2) ^ 2)
          ≤ ∑ _k : Fin K, rad ^ 2 := Finset.sum_le_sum (fun k _ => hball k)
        _ = (K : ℝ) * rad ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_add_distrib] at hsum_le
    nlinarith
  · intro K phi tEnd t
    rfl

/-! ### Helper Lemmas for Theorem 4 -/

private lemma kirchhoff_single_step (u v α : ℤ × ℤ) (h : IsAdjacent u v) :
    (((if u = α ∧ v = stepRight α then (1 : ℝ) else 0) -
      (if u = stepRight α ∧ v = α then (1 : ℝ) else 0)) -
     ((if u = stepLeft α ∧ v = α then (1 : ℝ) else 0) -
      (if u = α ∧ v = stepLeft α then (1 : ℝ) else 0))) +
    (((if u = α ∧ v = stepUp α then (1 : ℝ) else 0) -
      (if u = stepUp α ∧ v = α then (1 : ℝ) else 0)) -
     ((if u = stepDown α ∧ v = α then (1 : ℝ) else 0) -
      (if u = α ∧ v = stepDown α then (1 : ℝ) else 0))) =
    (if u = α then (1 : ℝ) else 0) - (if v = α then (1 : ℝ) else 0) := by
  rcases u with ⟨ux, uy⟩
  rcases α with ⟨ax, ay⟩
  rcases h with rfl | rfl | rfl | rfl
  · by_cases h1 : ux = ax ∧ uy = ay
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : ¬ (ux + 1 = ux - 1) := by omega
      simp [stepRight, stepLeft, stepUp, stepDown, hne]
    · by_cases h2 : ux + 1 = ax ∧ uy = ay
      · rcases h2 with ⟨rfl, rfl⟩
        have hne : ¬ (ux = ux + 1) := by omega
        have hne2 : ¬ (ux + 1 = ux + 1 + 1) := by omega
        have hne3 : ¬ (ux = ux + 1 + 1) := by omega
        have hne4 : ¬ (uy = uy + 1) := by omega
        have hne5 : ¬ (uy = uy - 1) := by omega
        simp [stepRight, stepLeft, stepUp, stepDown, hne, hne2, hne3, hne4, hne5]
      · simp [stepRight, stepLeft, stepUp, stepDown, h1, h2]
  · by_cases h1 : ux = ax ∧ uy = ay
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : ¬ (ux - 1 = ux + 1) := by omega
      simp [stepRight, stepLeft, stepUp, stepDown, hne]
    · by_cases h2 : ux - 1 = ax ∧ uy = ay
      · rcases h2 with ⟨rfl, rfl⟩
        have hne : ¬ (ux = ux - 1) := by omega
        have hne2 : ¬ (ux = ux - 1 - 1) := by omega
        have hne3 : ¬ (ux - 1 = ux - 1 - 1) := by omega
        have hne4 : ¬ (uy = uy + 1) := by omega
        have hne5 : ¬ (uy = uy - 1) := by omega
        have heq : ux - 1 + 1 = ux := by omega
        simp [stepRight, stepLeft, stepUp, stepDown, hne, hne2, hne3, hne4, hne5, heq]
      · simp [stepRight, stepLeft, stepUp, stepDown, h1, h2]
  · by_cases h1 : ux = ax ∧ uy = ay
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : ¬ (uy + 1 = uy - 1) := by omega
      simp [stepRight, stepLeft, stepUp, stepDown, hne]
    · by_cases h2 : ux = ax ∧ uy + 1 = ay
      · rcases h2 with ⟨rfl, rfl⟩
        have hne : ¬ (uy = uy + 1) := by omega
        have hne2 : ¬ (uy + 1 = uy + 1 + 1) := by omega
        have hne3 : ¬ (uy = uy + 1 + 1) := by omega
        have hne4 : ¬ (ux = ux + 1) := by omega
        have hne5 : ¬ (ux = ux - 1) := by omega
        simp [stepRight, stepLeft, stepUp, stepDown, hne, hne2, hne3, hne4, hne5]
      · simp [stepRight, stepLeft, stepUp, stepDown, h1, h2]
  · by_cases h1 : ux = ax ∧ uy = ay
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : ¬ (uy - 1 = uy + 1) := by omega
      simp [stepRight, stepLeft, stepUp, stepDown, hne]
    · by_cases h2 : ux = ax ∧ uy - 1 = ay
      · rcases h2 with ⟨rfl, rfl⟩
        have hne : ¬ (uy = uy - 1) := by omega
        have hne2 : ¬ (uy = uy - 1 - 1) := by omega
        have hne3 : ¬ (uy - 1 = uy - 1 - 1) := by omega
        have hne4 : ¬ (ux = ux + 1) := by omega
        have hne5 : ¬ (ux = ux - 1) := by omega
        have heq : uy - 1 + 1 = uy := by omega
        simp [stepRight, stepLeft, stepUp, stepDown, hne, hne2, hne3, hne4, hne5, heq]
      · simp [stepRight, stepLeft, stepUp, stepDown, h1, h2]

theorem solution_discrete_trajectory_flux_conservation :
    StatementDiscreteTrajectoryFluxConservation := by
  refine ⟨?_, ?_, ?_⟩
  · intro N tTotal α β
    refine ⟨?_, ?_, ?_⟩
    · unfold netTransitionRate; ring
    · unfold netTransitionRate; ring
    · intro hdb
      refine ⟨?_, ?_⟩
      · unfold netTransitionRate
        rw [hdb α β]; ring
      · unfold fluxPrintedE6 netTransitionRate
        rw [hdb (stepLeft α) α, hdb α (stepRight α), hdb (stepDown α) α, hdb α (stepUp α)]
        ext <;> dsimp only <;> ring
  · intro L γ tTotal htTotal hpath
    dsimp only
    have hkirch : ∀ α : ℤ × ℤ,
        discreteKirchhoffDiv (netTransitionRate (trajCount L γ) tTotal) α =
          ((if γ 0 = α then (1 : ℝ) else 0) - (if γ L = α then (1 : ℝ) else 0)) / tTotal := by
      intro α
      unfold discreteKirchhoffDiv netTransitionRate trajCount
      have hpull :
          ((∑ m ∈ Finset.range L, if γ m = α ∧ γ (m + 1) = stepRight α then (1 : ℝ) else 0) -
           (∑ m ∈ Finset.range L, if γ m = stepRight α ∧ γ (m + 1) = α then (1 : ℝ) else 0)) / tTotal -
          ((∑ m ∈ Finset.range L, if γ m = stepLeft α ∧ γ (m + 1) = α then (1 : ℝ) else 0) -
           (∑ m ∈ Finset.range L, if γ m = α ∧ γ (m + 1) = stepLeft α then (1 : ℝ) else 0)) / tTotal +
          (((∑ m ∈ Finset.range L, if γ m = α ∧ γ (m + 1) = stepUp α then (1 : ℝ) else 0) -
            (∑ m ∈ Finset.range L, if γ m = stepUp α ∧ γ (m + 1) = α then (1 : ℝ) else 0)) / tTotal -
           ((∑ m ∈ Finset.range L, if γ m = stepDown α ∧ γ (m + 1) = α then (1 : ℝ) else 0) -
            (∑ m ∈ Finset.range L, if γ m = α ∧ γ (m + 1) = stepDown α then (1 : ℝ) else 0)) / tTotal) =
          (∑ m ∈ Finset.range L,
            ((((if γ m = α ∧ γ (m + 1) = stepRight α then (1 : ℝ) else 0) -
               (if γ m = stepRight α ∧ γ (m + 1) = α then (1 : ℝ) else 0)) -
              ((if γ m = stepLeft α ∧ γ (m + 1) = α then (1 : ℝ) else 0) -
               (if γ m = α ∧ γ (m + 1) = stepLeft α then (1 : ℝ) else 0))) +
             (((if γ m = α ∧ γ (m + 1) = stepUp α then (1 : ℝ) else 0) -
               (if γ m = stepUp α ∧ γ (m + 1) = α then (1 : ℝ) else 0)) -
              ((if γ m = stepDown α ∧ γ (m + 1) = α then (1 : ℝ) else 0) -
               (if γ m = α ∧ γ (m + 1) = stepDown α then (1 : ℝ) else 0))))) / tTotal := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [hpull]
      have hcongr :
          (∑ m ∈ Finset.range L,
            ((((if γ m = α ∧ γ (m + 1) = stepRight α then (1 : ℝ) else 0) -
               (if γ m = stepRight α ∧ γ (m + 1) = α then (1 : ℝ) else 0)) -
              ((if γ m = stepLeft α ∧ γ (m + 1) = α then (1 : ℝ) else 0) -
               (if γ m = α ∧ γ (m + 1) = stepLeft α then (1 : ℝ) else 0))) +
             (((if γ m = α ∧ γ (m + 1) = stepUp α then (1 : ℝ) else 0) -
               (if γ m = stepUp α ∧ γ (m + 1) = α then (1 : ℝ) else 0)) -
              ((if γ m = stepDown α ∧ γ (m + 1) = α then (1 : ℝ) else 0) -
               (if γ m = α ∧ γ (m + 1) = stepDown α then (1 : ℝ) else 0))))) =
          ∑ m ∈ Finset.range L,
            ((if γ m = α then (1 : ℝ) else 0) - (if γ (m + 1) = α then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        exact kirchhoff_single_step (γ m) (γ (m + 1)) α (hpath m (Finset.mem_range.mp hm))
      rw [hcongr]
      have htele :
          (∑ m ∈ Finset.range L,
            ((if γ m = α then (1 : ℝ) else 0) - (if γ (m + 1) = α then (1 : ℝ) else 0))) =
          (if γ 0 = α then (1 : ℝ) else 0) - (if γ L = α then (1 : ℝ) else 0) :=
        Finset.sum_range_sub' (fun m => if γ m = α then (1 : ℝ) else 0) L
      rw [htele]
    refine ⟨hkirch, ?_, ?_⟩
    · intro α
      rw [hkirch α, abs_div, abs_of_pos htTotal]
      apply div_le_div_of_nonneg_right _ (le_of_lt htTotal)
      split_ifs <;> norm_num
    · intro hclosed α
      rw [hkirch α, hclosed]
      ring
  · intro tTotal htTotal
    dsimp only
    have hpath4 : IsLatticePath 4 plaquettePath := by
      intro m hm
      interval_cases m <;>
        simp [plaquettePath, IsAdjacent, stepRight, stepLeft, stepUp, stepDown]
    have hclosed4 : plaquettePath 4 = plaquettePath 0 := rfl
    refine ⟨hpath4, hclosed4, ?_, ?_, ?_⟩
    · intro α
      have hstep :
          discreteKirchhoffDiv (netTransitionRate (trajCount 4 plaquettePath) tTotal) α =
            ((if plaquettePath 0 = α then (1 : ℝ) else 0) -
             (if plaquettePath 4 = α then (1 : ℝ) else 0)) / tTotal := by
        unfold discreteKirchhoffDiv netTransitionRate trajCount
        have hpull :
            ((∑ m ∈ Finset.range 4, if plaquettePath m = α ∧ plaquettePath (m + 1) = stepRight α then (1 : ℝ) else 0) -
             (∑ m ∈ Finset.range 4, if plaquettePath m = stepRight α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0)) / tTotal -
            ((∑ m ∈ Finset.range 4, if plaquettePath m = stepLeft α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0) -
             (∑ m ∈ Finset.range 4, if plaquettePath m = α ∧ plaquettePath (m + 1) = stepLeft α then (1 : ℝ) else 0)) / tTotal +
            (((∑ m ∈ Finset.range 4, if plaquettePath m = α ∧ plaquettePath (m + 1) = stepUp α then (1 : ℝ) else 0) -
              (∑ m ∈ Finset.range 4, if plaquettePath m = stepUp α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0)) / tTotal -
             ((∑ m ∈ Finset.range 4, if plaquettePath m = stepDown α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0) -
              (∑ m ∈ Finset.range 4, if plaquettePath m = α ∧ plaquettePath (m + 1) = stepDown α then (1 : ℝ) else 0)) / tTotal) =
            (∑ m ∈ Finset.range 4,
              ((((if plaquettePath m = α ∧ plaquettePath (m + 1) = stepRight α then (1 : ℝ) else 0) -
                 (if plaquettePath m = stepRight α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0)) -
                ((if plaquettePath m = stepLeft α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0) -
                 (if plaquettePath m = α ∧ plaquettePath (m + 1) = stepLeft α then (1 : ℝ) else 0))) +
               (((if plaquettePath m = α ∧ plaquettePath (m + 1) = stepUp α then (1 : ℝ) else 0) -
                 (if plaquettePath m = stepUp α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0)) -
                ((if plaquettePath m = stepDown α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0) -
                 (if plaquettePath m = α ∧ plaquettePath (m + 1) = stepDown α then (1 : ℝ) else 0))))) / tTotal := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          ring
        rw [hpull]
        have hcongr :
            (∑ m ∈ Finset.range 4,
              ((((if plaquettePath m = α ∧ plaquettePath (m + 1) = stepRight α then (1 : ℝ) else 0) -
                 (if plaquettePath m = stepRight α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0)) -
                ((if plaquettePath m = stepLeft α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0) -
                 (if plaquettePath m = α ∧ plaquettePath (m + 1) = stepLeft α then (1 : ℝ) else 0))) +
               (((if plaquettePath m = α ∧ plaquettePath (m + 1) = stepUp α then (1 : ℝ) else 0) -
                 (if plaquettePath m = stepUp α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0)) -
                ((if plaquettePath m = stepDown α ∧ plaquettePath (m + 1) = α then (1 : ℝ) else 0) -
                 (if plaquettePath m = α ∧ plaquettePath (m + 1) = stepDown α then (1 : ℝ) else 0))))) =
            ∑ m ∈ Finset.range 4,
              ((if plaquettePath m = α then (1 : ℝ) else 0) -
               (if plaquettePath (m + 1) = α then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro m hm
          exact kirchhoff_single_step (plaquettePath m) (plaquettePath (m + 1)) α
            (hpath4 m (Finset.mem_range.mp hm))
        rw [hcongr]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        ring
      rw [hstep, hclosed4]
      ring
    · unfold netTransitionRate trajCount
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, plaquettePath]
      norm_num
      ring
    · unfold fluxPrintedE6 netTransitionRate trajCount
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, plaquettePath]
      norm_num
      constructor <;> ring

/-! ### Helper Lemmas for Theorem 5 -/

private lemma card_lt18 :
    (Finset.univ.filter (fun k : Fin 100 => k.val < 18)).card = 18 := by
  decide

private lemma card_18_36 :
    (Finset.univ.filter (fun k : Fin 100 => ¬ k.val < 18 ∧ k.val < 36)).card = 18 := by
  decide

private lemma card_ge36 :
    (Finset.univ.filter (fun k : Fin 100 => ¬ k.val < 18 ∧ ¬ k.val < 36)).card = 64 := by
  decide

private lemma sum_witnessQ_eq_one : (∑ k : Fin 100, errataWitnessQ k) = 1 := by
  unfold errataWitnessQ
  rw [Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, card_lt18, card_18_36, card_ge36]
  norm_num

private lemma sum_witnessDiff_sq :
    (∑ k : Fin 100, (errataWitnessQ k - errataWitnessP k) ^ 2) = 1 / 4000000 := by
  have hterm : ∀ k : Fin 100,
      (errataWitnessQ k - errataWitnessP k) ^ 2 =
        if k.val < 18 then (1 / 144000000 : ℝ)
        else if k.val < 36 then (1 / 144000000 : ℝ)
        else 0 := by
    intro k
    unfold errataWitnessQ errataWitnessP
    split_ifs <;> norm_num
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_ite]
  simp only [Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, card_lt18, card_18_36, card_ge36]
  norm_num

theorem solution_published_methods_errata_audit :
    StatementPublishedMethodsErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M Q P hM hPnn hPsum
    have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hPsq_ge : 1 / (M : ℝ) ≤ ∑ k : Fin M, P k ^ 2 := by
      have hcs : (∑ k : Fin M, P k) ^ 2 ≤ (M : ℝ) * ∑ k : Fin M, P k ^ 2 := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M))) (f := P)
      rw [hPsum, one_pow] at hcs
      exact (div_le_iff₀ hMr).mpr (by linarith)
    have hPsq_pos : 0 < ∑ k : Fin M, P k ^ 2 :=
      lt_of_lt_of_le (div_pos one_pos hMr) hPsq_ge
    have hPle1 : ∀ k : Fin M, P k ≤ 1 := by
      intro k
      calc P k ≤ ∑ j : Fin M, P j :=
            Finset.single_le_sum (fun j _ => hPnn j) (Finset.mem_univ k)
        _ = 1 := hPsum
    have hPsq_le : ∑ k : Fin M, P k ^ 2 ≤ 1 := by
      calc ∑ k : Fin M, P k ^ 2 ≤ ∑ k : Fin M, P k :=
            Finset.sum_le_sum (fun k _ => by nlinarith [hPnn k, hPle1 k])
        _ = 1 := hPsum
    have hDnn : 0 ≤ ∑ k : Fin M, (Q k - P k) ^ 2 :=
      Finset.sum_nonneg (fun k _ => sq_nonneg _)
    have hprinted : sigmaPrintedM7 Q P = Real.sqrt (∑ k : Fin M, (Q k - P k) ^ 2) := by
      unfold sigmaPrintedM7
      rw [hPsum, one_pow, div_one]
    have hexact_eq : sigmaExactRelL2 Q P =
        sigmaPrintedM7 Q P / Real.sqrt (∑ k : Fin M, P k ^ 2) := by
      unfold sigmaExactRelL2
      rw [hprinted, Real.sqrt_div hDnn]
    have hsP_pos : 0 < Real.sqrt (∑ k : Fin M, P k ^ 2) := Real.sqrt_pos.mpr hPsq_pos
    have hsP_le1 : Real.sqrt (∑ k : Fin M, P k ^ 2) ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hPsq_le
    have hsP_ge : 1 / Real.sqrt (M : ℝ) ≤ Real.sqrt (∑ k : Fin M, P k ^ 2) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
      exact Real.sqrt_le_sqrt hPsq_ge
    refine ⟨hprinted, hPsq_ge, hPsq_le, hexact_eq, ?_, ?_, ?_⟩
    · rw [hexact_eq, le_div_iff₀ hsP_pos]
      have hsp_nn : 0 ≤ sigmaPrintedM7 Q P := by rw [hprinted]; exact Real.sqrt_nonneg _
      nlinarith
    · rw [hexact_eq, div_le_iff₀ hsP_pos]
      have hsp_nn : 0 ≤ sigmaPrintedM7 Q P := by rw [hprinted]; exact Real.sqrt_nonneg _
      have hsM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMr
      have h1 : 1 ≤ Real.sqrt (M : ℝ) * Real.sqrt (∑ k : Fin M, P k ^ 2) := by
        have := mul_le_mul_of_nonneg_left hsP_ge (le_of_lt hsM_pos)
        rwa [mul_one_div_cancel (ne_of_gt hsM_pos)] at this
      nlinarith
    · intro hQP ⟨k1, k2, hne, hk1, hk2⟩
      have hk1_lt : P k1 < 1 := by
        have hpair : P k1 + P k2 ≤ ∑ k : Fin M, P k := by
          have hsub : ({k1, k2} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
          have hsum_pair : ∑ k ∈ ({k1, k2} : Finset (Fin M)), P k = P k1 + P k2 := by
            rw [Finset.sum_pair hne]
          rw [← hsum_pair]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hPnn k)
        linarith
      have hPsq_lt : ∑ k : Fin M, P k ^ 2 < 1 := by
        calc ∑ k : Fin M, P k ^ 2 < ∑ k : Fin M, P k := by
              refine Finset.sum_lt_sum (fun k _ => by nlinarith [hPnn k, hPle1 k]) ?_
              exact ⟨k1, Finset.mem_univ k1, by nlinarith⟩
          _ = 1 := hPsum
      refine ⟨hPsq_lt, ?_⟩
      have hQdiff : ∃ k : Fin M, Q k ≠ P k := by
        by_contra hall
        push Not at hall
        exact hQP (funext hall)
      obtain ⟨kd, hkd⟩ := hQdiff
      have hDpos : 0 < ∑ k : Fin M, (Q k - P k) ^ 2 := by
        have hkd_pos : 0 < (Q kd - P kd) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hkd)
        exact lt_of_lt_of_le hkd_pos
          (Finset.single_le_sum (f := fun k : Fin M => (Q k - P k) ^ 2)
            (fun k _ => sq_nonneg _) (Finset.mem_univ kd))
      have hsp_pos : 0 < sigmaPrintedM7 Q P := by
        rw [hprinted]
        exact Real.sqrt_pos.mpr hDpos
      have hsP_lt1 : Real.sqrt (∑ k : Fin M, P k ^ 2) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (le_of_lt hPsq_pos) hPsq_lt
      rw [hexact_eq, lt_div_iff₀ hsP_pos]
      nlinarith
  · have hPpos : ∀ k : Fin 100, 0 < errataWitnessP k := by
      intro k; unfold errataWitnessP; norm_num
    have hPsum : (∑ k : Fin 100, errataWitnessP k) = 1 := by
      unfold errataWitnessP
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hPsq : (∑ k : Fin 100, errataWitnessP k ^ 2) = 1 / 100 := by
      unfold errataWitnessP
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hQpos : ∀ k : Fin 100, 0 < errataWitnessQ k := by
      intro k; unfold errataWitnessQ; split_ifs <;> norm_num
    have hsp : sigmaPrintedM7 errataWitnessQ errataWitnessP = 1 / 2000 := by
      unfold sigmaPrintedM7
      rw [sum_witnessDiff_sq, hPsum]
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    have hse : sigmaExactRelL2 errataWitnessQ errataWitnessP = 1 / 200 := by
      unfold sigmaExactRelL2
      rw [sum_witnessDiff_sq, hPsq]
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    refine ⟨hPpos, hPsum, hQpos, sum_witnessQ_eq_one, hsp, by rw [hsp]; norm_num,
      hse, by rw [hse]; norm_num⟩
  · intro dr1 dr2 j1 j2 hdr1 hdr2
    dsimp only
    unfold fluxExactRect fluxPrintedE6
    refine ⟨?_, ?_, by ring⟩
    · ext <;> dsimp only <;> field_simp [ne_of_gt hdr1, ne_of_gt hdr2] <;> ring
    · ext <;> dsimp only <;> ring
  · intro dr1 dr2 wIn1 wOut1 wIn2 wOut2 hdr1 hdr2 hbal
    have hExact : physicalDivExact dr1 dr2 wIn1 wOut1 wIn2 wOut2 = 0 := by
      unfold physicalDivExact
      have hsub : wOut2 - wIn2 = -(wOut1 - wIn1) := by linarith
      field_simp [ne_of_gt hdr1, ne_of_gt hdr2]
      linarith
    have hPrinted : physicalDivPrintedE6 dr1 dr2 wIn1 wOut1 wIn2 wOut2 =
        (wOut1 - wIn1) * (1 / dr1 - 1 / dr2) := by
      unfold physicalDivPrintedE6
      have hsub : wOut2 - wIn2 = -(wOut1 - wIn1) := by linarith
      field_simp [ne_of_gt hdr1, ne_of_gt hdr2]
      nlinarith
    refine ⟨hExact, hPrinted, ?_⟩
    rw [hPrinted, mul_eq_zero]
    constructor
    · rintro (h1 | h2)
      · right; linarith
      · left
        have : 1 / dr1 = 1 / dr2 := sub_eq_zero.mp h2
        field_simp [ne_of_gt hdr1, ne_of_gt hdr2] at this
        linarith
    · rintro (heq | heq)
      · right; rw [heq]; ring
      · left; linarith
  · unfold physicalDivExact physicalDivPrintedE6 fluxExactRect fluxPrintedE6
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · ext <;> dsimp only <;> norm_num
    · ext <;> dsimp only <;> norm_num

end BioProblems.DecisionMakingPotentialLandscape
