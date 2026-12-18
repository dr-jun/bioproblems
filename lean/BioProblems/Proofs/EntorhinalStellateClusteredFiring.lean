import BioProblems.Statements.EntorhinalStellateClusteredFiring

/-!
# Verified Proofs: Entorhinal Cortex Stellate Cell Clustered Firing Model & Appendix A Audits

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.EntorhinalStellateClusteredFiring` for Tait et al. (2018),
*Journal of Theoretical Biology*, DOI `10.1016/j.jtbi.2018.04.013`.
-/

namespace BioProblems.Proofs.EntorhinalStellateClusteredFiring

open BioProblems.Statements.EntorhinalStellateClusteredFiring

private lemma hhRate_pos (c k V0 V : ℝ) (hck : c * k < 0) (hV : V ≠ V0) :
    0 < hhRate c k V0 V := by
  unfold hhRate
  have hu : V - V0 ≠ 0 := sub_ne_zero.mpr hV
  have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hck; exact lt_irrefl 0 hck
  have hku_ne : k * (V - V0) ≠ 0 := mul_ne_zero hk_ne hu
  have hprod_neg : (c * (V - V0)) * (k * (V - V0)) < 0 := by
    have hsq : 0 < (V - V0) ^ 2 := sq_pos_of_ne_zero hu
    have : (c * (V - V0)) * (k * (V - V0)) = (c * k) * (V - V0) ^ 2 := by ring
    rw [this]
    exact mul_neg_of_neg_of_pos hck hsq
  rcases lt_or_gt_of_ne hku_ne with hku_neg | hku_pos
  · have hden : 0 < 1 - Real.exp (k * (V - V0)) := sub_pos.mpr (Real.exp_lt_one_iff.mpr hku_neg)
    have hnum : 0 < c * (V - V0) := by nlinarith
    exact div_pos hnum hden
  · have hden : 1 - Real.exp (k * (V - V0)) < 0 := sub_neg.mpr (Real.one_lt_exp_iff.mpr hku_pos)
    have hnum : c * (V - V0) < 0 := by nlinarith
    exact div_pos_of_neg_of_neg hnum hden

private lemma hhRate_neg (c k V0 V : ℝ) (hck : 0 < c * k) (hV : V ≠ V0) :
    hhRate c k V0 V < 0 := by
  have hpos : 0 < hhRate (-c) k V0 V := hhRate_pos (-c) k V0 V (by linarith) hV
  have hneg : hhRate (-c) k V0 V = -hhRate c k V0 V := by unfold hhRate; ring
  linarith

private lemma hhRate_tendsto (c k V0 : ℝ) (hk : k ≠ 0) :
    Filter.Tendsto (hhRate c k V0) (nhdsWithin V0 {V0}ᶜ) (nhds (-c / k)) := by
  set g : ℝ → ℝ := fun V => 1 - Real.exp (k * (V - V0))
  have hg_deriv : HasDerivAt g (-k) V0 := by
    have h1 : HasDerivAt (fun V : ℝ => k * (V - V0)) (k * 1) V0 :=
      ((hasDerivAt_id V0).sub_const V0).const_mul k
    have h2 : HasDerivAt (fun V : ℝ => Real.exp (k * (V - V0)))
        (Real.exp (k * (V0 - V0)) * (k * 1)) V0 := h1.exp
    have h3 : HasDerivAt g (0 - Real.exp (k * (V0 - V0)) * (k * 1)) V0 :=
      (hasDerivAt_const V0 (1 : ℝ)).sub h2
    have hval : (0 - Real.exp (k * (V0 - V0)) * (k * 1) : ℝ) = -k := by
      simp only [sub_self, mul_zero, Real.exp_zero, mul_one, one_mul, zero_sub]
    rwa [hval] at h3
  have hslope : Filter.Tendsto (fun V => (g V - g V0) / (V - V0))
      (nhdsWithin V0 {V0}ᶜ) (nhds (-k)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hg_deriv
    refine hs.congr fun V => ?_
    simp [slope_def_field]
  have hdiv : Filter.Tendsto (fun V => c / ((g V - g V0) / (V - V0)))
      (nhdsWithin V0 {V0}ᶜ) (nhds (c / (-k))) :=
    tendsto_const_nhds.div hslope (neg_ne_zero.mpr hk)
  have hlim : c / (-k) = -c / k := by ring
  rw [hlim] at hdiv
  refine hdiv.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun V hV => ?_)
  have hVne : V ≠ V0 := hV
  have hu : V - V0 ≠ 0 := sub_ne_zero.mpr hVne
  have hg0 : g V0 = 0 := by dsimp only [g]; simp
  dsimp only [hhRate, g] at *
  rw [hg0, sub_zero]
  field_simp [hu]

theorem solution_hodgkin_huxley_rate_sign_law_and_audit :
    TargetHodgkinHuxleyRateSignLawAndAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c k V0
    exact ⟨fun h V hV => hhRate_pos c k V0 V h hV,
      fun h V hV => hhRate_neg c k V0 V h hV,
      fun hk => hhRate_tendsto c k V0 hk⟩
  · intro V hV
    exact ⟨hhRate_neg _ _ _ V (by norm_num) hV, hhRate_pos _ _ _ V (by norm_num) hV⟩
  · intro V hV
    exact ⟨hhRate_neg _ _ _ V (by norm_num) hV, hhRate_pos _ _ _ V (by norm_num) hV⟩
  · intro V hV
    exact ⟨hhRate_neg _ _ _ V (by norm_num) hV, hhRate_pos _ _ _ V (by norm_num) hV⟩
  · intro V hV
    exact ⟨hhRate_neg _ _ _ V (by norm_num) hV, hhRate_pos _ _ _ V (by norm_num) hV⟩
  · intro V hV
    have hu_ne : V + 58 ≠ 0 := by intro h; exact hV (by linarith)
    set x : ℝ := (122 / 1000 : ℝ) * (V + 58)
    have hx_ne : x ≠ 0 := mul_ne_zero (by norm_num) hu_ne
    have he_pos : 0 < Real.exp x := Real.exp_pos x
    have he_ne1 : Real.exp x ≠ 1 := by
      intro h1; exact hx_ne (Real.exp_injective (by simpa [Real.exp_zero] using h1))
    have h1me_ne : 1 - Real.exp x ≠ 0 := sub_ne_zero.mpr he_ne1.symm
    have h1mei_ne : 1 - Real.exp (-x) ≠ 0 := by
      rw [Real.exp_neg]
      intro h0
      have : (Real.exp x)⁻¹ = 1 := by linarith
      exact he_ne1 (inv_eq_one.mp this)
    have hsum_inv : 1 / (1 - Real.exp x) + 1 / (1 - Real.exp (-x)) = 1 := by
      rw [Real.exp_neg]
      have he_ne0 : Real.exp x ≠ 0 := ne_of_gt he_pos
      have hm1 : 1 - (Real.exp x)⁻¹ = (Real.exp x - 1) / Real.exp x := by
        field_simp [he_ne0]
      rw [hm1]
      have hem1 : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr he_ne1
      field_simp [h1me_ne, hem1, he_ne0]
      ring
    have hsum : alpha_hKas V + beta_hKas_pub V = -(67 / 1000000) * (V + 58) := by
      unfold alpha_hKas beta_hKas_pub hhRate
      have harg1 : (122 / 1000 : ℝ) * (V - -58) = x := by dsimp only [x]; ring
      have harg2 : -(122 / 1000 : ℝ) * (V - -58) = -x := by dsimp only [x]; ring
      rw [harg1, harg2]
      calc
        -(67 / 1000000 : ℝ) * (V - -58) / (1 - Real.exp x) +
            -(67 / 1000000 : ℝ) * (V - -58) / (1 - Real.exp (-x))
          = -(67 / 1000000 : ℝ) * (V + 58) * (1 / (1 - Real.exp x) + 1 / (1 - Real.exp (-x))) := by
              ring
        _ = -(67 / 1000000 : ℝ) * (V + 58) := by rw [hsum_inv, mul_one]
    have hbeta_neg : beta_hKas_pub V < 0 := hhRate_neg _ _ _ V (by norm_num) hV
    have hinf : gateInf (alpha_hKas V) (beta_hKas_pub V) =
        1 / (1 - Real.exp ((122 / 1000) * (V + 58))) := by
      unfold gateInf
      rw [hsum]
      unfold alpha_hKas hhRate
      have hc_ne : -(67 / 1000000 : ℝ) * (V + 58) ≠ 0 := mul_ne_zero (by norm_num) hu_ne
      have hVsub : V - (-58 : ℝ) = V + 58 := by ring
      rw [hVsub]
      field_simp [hc_ne, h1me_ne]
    refine ⟨hsum, by linarith, hinf, ?_, ?_⟩
    · intro hgt
      refine ⟨by linarith, ?_⟩
      rw [hinf]
      have hx_pos : 0 < (122 / 1000 : ℝ) * (V + 58) := by linarith
      have he_gt1 : 1 < Real.exp ((122 / 1000 : ℝ) * (V + 58)) := Real.one_lt_exp_iff.mpr hx_pos
      exact div_neg_of_pos_of_neg one_pos (by linarith)
    · intro hlt
      rw [hinf]
      have hx_neg : (122 / 1000 : ℝ) * (V + 58) < 0 := by linarith
      have he_lt1 : Real.exp ((122 / 1000 : ℝ) * (V + 58)) < 1 := Real.exp_lt_one_iff.mpr hx_neg
      have he_pos' : 0 < Real.exp ((122 / 1000 : ℝ) * (V + 58)) := Real.exp_pos _
      rw [one_lt_div (by linarith)]
      linarith

private lemma paired_hh_analysis (c k V0 : ℝ) (hc : 0 < c) (hk : 0 < k) :
    (∀ V : ℝ, V ≠ V0 →
      let a := hhRate c (-k) V0 V
      let b := hhRate (-c) k V0 V
      0 < a ∧ 0 < b ∧
      b / a = Real.exp (-k * (V - V0)) ∧
      gateInf a b = 1 / (1 + Real.exp (-k * (V - V0))) ∧
      0 < gateInf a b ∧ gateInf a b < 1 ∧
      gateTau a b = (Real.exp (k * (V - V0)) - 1) / (c * (V - V0) * (Real.exp (k * (V - V0)) + 1))) ∧
    Filter.Tendsto (fun V => gateTau (hhRate c (-k) V0 V) (hhRate (-c) k V0 V))
      (nhdsWithin V0 {V0}ᶜ) (nhds (k / (2 * c))) := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hk_ne : k ≠ 0 := ne_of_gt hk
  constructor
  · intro V hV
    dsimp only
    set a := hhRate c (-k) V0 V
    set b := hhRate (-c) k V0 V
    have ha_pos : 0 < a := hhRate_pos c (-k) V0 V (by nlinarith) hV
    have hb_pos : 0 < b := hhRate_pos (-c) k V0 V (by nlinarith) hV
    have hu_ne : V - V0 ≠ 0 := sub_ne_zero.mpr hV
    set x := k * (V - V0)
    have hx_ne : x ≠ 0 := mul_ne_zero hk_ne hu_ne
    have he_pos : 0 < Real.exp x := Real.exp_pos x
    have he_ne0 : Real.exp x ≠ 0 := ne_of_gt he_pos
    have he_ne1 : Real.exp x ≠ 1 := by
      intro h1; exact hx_ne (Real.exp_injective (by simpa [Real.exp_zero] using h1))
    have h1me_ne : 1 - Real.exp x ≠ 0 := sub_ne_zero.mpr he_ne1.symm
    have h1mei_ne : 1 - Real.exp (-x) ≠ 0 := by
      rw [Real.exp_neg]
      intro h0
      exact he_ne1 (inv_eq_one.mp (by linarith))
    have hba : b / a = Real.exp (-k * (V - V0)) := by
      dsimp only [a, b, hhRate]
      have hx_eq : k * (V - V0) = x := rfl
      have harg : -k * (V - V0) = -x := by dsimp only [x]; ring
      rw [harg, hx_eq, Real.exp_neg]
      have hfac : 1 - (Real.exp x)⁻¹ = -(1 - Real.exp x) / Real.exp x := by
        field_simp [he_ne0]; ring
      rw [hfac]
      field_simp [hc_ne, hu_ne, h1me_ne, he_ne0]
    have hinf : gateInf a b = 1 / (1 + Real.exp (-k * (V - V0))) := by
      unfold gateInf
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have hden_ne : 1 + b / a ≠ 0 := ne_of_gt (by positivity)
      rw [← hba]
      field_simp [ha_ne]
    have hinf_pos : 0 < gateInf a b := div_pos ha_pos (by linarith)
    have hinf_lt1 : gateInf a b < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have htau : gateTau a b =
        (Real.exp (k * (V - V0)) - 1) / (c * (V - V0) * (Real.exp (k * (V - V0)) + 1)) := by
      unfold gateTau
      dsimp only [a, b, hhRate]
      have hx_eq : k * (V - V0) = x := rfl
      have harg : -k * (V - V0) = -x := by dsimp only [x]; ring
      rw [harg, hx_eq, Real.exp_neg]
      have hfac : 1 - (Real.exp x)⁻¹ = (Real.exp x - 1) / Real.exp x := by
        field_simp [he_ne0]
      rw [hfac]
      have hem1 : Real.exp x - 1 ≠ 0 := sub_ne_zero.mpr he_ne1
      have hep1 : Real.exp x + 1 ≠ 0 := ne_of_gt (by linarith)
      have hsum : c * (V - V0) / ((Real.exp x - 1) / Real.exp x) +
          -c * (V - V0) / (1 - Real.exp x) =
          c * (V - V0) * (Real.exp x + 1) / (Real.exp x - 1) := by
        field_simp [hem1, h1me_ne, he_ne0]
        ring
      rw [hsum]
      field_simp [hc_ne, hu_ne, hep1, hem1]
    exact ⟨ha_pos, hb_pos, hba, hinf, hinf_pos, hinf_lt1, htau⟩
  · have ha_lim := hhRate_tendsto c (-k) V0 (neg_ne_zero.mpr hk_ne)
    have hb_lim := hhRate_tendsto (-c) k V0 hk_ne
    have hsum_lim := ha_lim.add hb_lim
    have hval : -c / -k + -(-c) / k = 2 * c / k := by field_simp [hk_ne]; ring
    rw [hval] at hsum_lim
    have hden_ne : 2 * c / k ≠ 0 := div_ne_zero (by linarith) hk_ne
    have hinv : Filter.Tendsto (fun x => (1 : ℝ) / (hhRate c (-k) V0 x + hhRate (-c) k V0 x))
        (nhdsWithin V0 {V0}ᶜ) (nhds ((1 : ℝ) / (2 * c / k))) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hsum_lim hden_ne
    have hlim : (1 : ℝ) / (2 * c / k) = k / (2 * c) := by field_simp [hc_ne, hk_ne]
    simpa only [gateTau, hlim] using hinv

theorem solution_atype_boltzmann_and_slow_manifold_separation :
    TargetATypeBoltzmannAndSlowManifoldSeparation := by
  refine ⟨fun c k V0 hc hk => paired_hh_analysis c k V0 hc hk, ?_, ?_, ?_, by norm_num, ?_, by norm_num⟩
  · intro V hV
    have h1 := (paired_hh_analysis (1 / 100) (67 / 1000) (-(183 / 10)) (by norm_num) (by norm_num)).1 V hV
    have h2 := (paired_hh_analysis (1 / 1000) (67 / 1000) (-(183 / 10)) (by norm_num) (by norm_num)).1 V hV
    dsimp only at h1 h2
    have hm1 : alpha_mKaf V = hhRate (1 / 100) (-(67 / 1000)) (-(183 / 10)) V := rfl
    have mb1 : beta_mKaf V = hhRate (-(1 / 100)) (67 / 1000) (-(183 / 10)) V := rfl
    have hm2 : alpha_mKas V = hhRate (1 / 1000) (-(67 / 1000)) (-(183 / 10)) V := rfl
    have mb2 : beta_mKas V = hhRate (-(1 / 1000)) (67 / 1000) (-(183 / 10)) V := rfl
    rw [hm1, mb1, hm2, mb2]
    have hsub : V - -(183 / 10 : ℝ) = V + 183 / 10 := by ring
    refine ⟨by rw [h1.2.2.2.1, h2.2.2.2.1], by rw [h1.2.2.2.1, hsub], ?_⟩
    rw [h1.2.2.2.2.2.2, h2.2.2.2.2.2.2]
    set num := Real.exp (67 / 1000 * (V - -(183 / 10))) - 1
    set den := (V - -(183 / 10)) * (Real.exp (67 / 1000 * (V - -(183 / 10))) + 1)
    have h1d : (1 / 100 : ℝ) * (V - -(183 / 10)) * (Real.exp (67 / 1000 * (V - -(183 / 10))) + 1) =
        10 * ((1 / 1000 : ℝ) * den) := by dsimp only [den]; ring
    have h2d : (1 / 1000 : ℝ) * (V - -(183 / 10)) * (Real.exp (67 / 1000 * (V - -(183 / 10))) + 1) =
        (1 / 1000 : ℝ) * den := by dsimp only [den]; ring
    rw [h1d, h2d, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (10 : ℝ) ≠ 0)]
  · intro V hV
    have h1 := (paired_hh_analysis (1 / 100) (122 / 1000) (-58) (by norm_num) (by norm_num)).1 V hV
    have h2 := (paired_hh_analysis (67 / 1000000) (122 / 1000) (-58) (by norm_num) (by norm_num)).1 V hV
    dsimp only at h1 h2
    have hsub : V - (-58 : ℝ) = V + 58 := by ring
    have ha1 : alpha_hKaf V = hhRate (-(1 / 100)) (122 / 1000) (-58) V := rfl
    have hb1 : beta_hKaf V = hhRate (1 / 100) (-(122 / 1000)) (-58) V := rfl
    have ha2 : alpha_hKas V = hhRate (-(67 / 1000000)) (122 / 1000) (-58) V := rfl
    have hb2 : beta_hKas_corr V = hhRate (67 / 1000000) (-(122 / 1000)) (-58) V := rfl
    have hswap : ∀ x y : ℝ, 0 < x → 0 < y → gateInf y x = 1 - gateInf x y := fun x y hx hy => by
      unfold gateInf
      have hne : x + y ≠ 0 := by linarith
      have hne' : y + x ≠ 0 := by linarith
      field_simp [hne, hne']
      ring
    have hboltz : 1 - 1 / (1 + Real.exp (-(122 / 1000 : ℝ) * (V - -58))) =
        1 / (1 + Real.exp ((122 / 1000 : ℝ) * (V + 58))) := by
      have he_pos : 0 < Real.exp ((122 / 1000 : ℝ) * (V + 58)) := Real.exp_pos _
      have he_ne : Real.exp ((122 / 1000 : ℝ) * (V + 58)) ≠ 0 := ne_of_gt he_pos
      have hneg : -(122 / 1000 : ℝ) * (V - -58) = -((122 / 1000 : ℝ) * (V + 58)) := by ring
      rw [hneg, Real.exp_neg]
      have hd1 : 1 + (Real.exp ((122 / 1000 : ℝ) * (V + 58)))⁻¹ ≠ 0 := by positivity
      have hd2 : 1 + Real.exp ((122 / 1000 : ℝ) * (V + 58)) ≠ 0 := by positivity
      field_simp [he_ne, hd1, hd2]
      ring
    rw [ha1, hb1, ha2, hb2]
    have hinf1 : gateInf (hhRate (-(1 / 100)) (122 / 1000) (-58) V)
        (hhRate (1 / 100) (-(122 / 1000)) (-58) V) =
        1 / (1 + Real.exp ((122 / 1000 : ℝ) * (V + 58))) := by
      rw [hswap _ _ h1.1 h1.2.1, h1.2.2.2.1, hboltz]
    have hinf2 : gateInf (hhRate (-(67 / 1000000)) (122 / 1000) (-58) V)
        (hhRate (67 / 1000000) (-(122 / 1000)) (-58) V) =
        1 / (1 + Real.exp ((122 / 1000 : ℝ) * (V + 58))) := by
      rw [hswap _ _ h2.1 h2.2.1, h2.2.2.2.1, hboltz]
    have htau_comm : ∀ x y : ℝ, gateTau y x = gateTau x y := fun x y => by
      unfold gateTau; rw [add_comm]
    refine ⟨by rw [hinf1, hinf2], hinf1, ?_⟩
    rw [htau_comm (hhRate (67 / 1000000) _ _ _) (hhRate (-(67 / 1000000)) _ _ _),
      htau_comm (hhRate (1 / 100) _ _ _) (hhRate (-(1 / 100)) _ _ _),
      h1.2.2.2.2.2.2, h2.2.2.2.2.2.2]
    set den := (V - (-58 : ℝ)) * (Real.exp (122 / 1000 * (V - (-58 : ℝ))) + 1)
    have h1d : (1 / 100 : ℝ) * (V - (-58 : ℝ)) * (Real.exp (122 / 1000 * (V - (-58 : ℝ))) + 1) =
        (10000 / 67 : ℝ) * ((67 / 1000000 : ℝ) * den) := by dsimp only [den]; ring
    have h2d : (67 / 1000000 : ℝ) * (V - (-58 : ℝ)) * (Real.exp (122 / 1000 * (V - (-58 : ℝ))) + 1) =
        (67 / 1000000 : ℝ) * den := by dsimp only [den]; ring
    rw [h1d, h2d, ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (10000 / 67 : ℝ) ≠ 0)]
  · have hlim := (paired_hh_analysis (67 / 1000000) (122 / 1000) (-58) (by norm_num) (by norm_num)).2
    have hval : (122 / 1000 : ℝ) / (2 * (67 / 1000000)) = 61000 / 67 := by norm_num
    rw [hval] at hlim
    refine hlim.congr fun V => ?_
    unfold gateTau alpha_hKas beta_hKas_corr
    rw [add_comm]
  · intro m hm0 hm1
    unfold slowManifoldHKas
    constructor
    · rintro ⟨hnn, _⟩; linarith
    · intro hle; exact ⟨by linarith, by linarith⟩

private lemma exp_one_bounds : (271 / 100 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 272 / 100 := by
  exact ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private lemma exp_nat_gt (n : ℕ) : (271 / 100 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h1 : (271 / 100 : ℝ) ≤ Real.exp 1 := le_of_lt exp_one_bounds.1
  have hpow : (271 / 100 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
  have hexp : (Real.exp 1) ^ n = Real.exp (n : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rwa [hexp] at hpow

private lemma alpha_nh_pos (V : ℝ) : 0 < alpha_nh V := by
  unfold alpha_nh; positivity

private lemma beta_nh_pub_pos (V : ℝ) : 0 < beta_nh_pub V := by
  unfold beta_nh_pub; positivity

private lemma beta_nh_corr_pos (V : ℝ) : 0 < beta_nh_corr V := by
  unfold beta_nh_corr; positivity

theorem solution_ih_nap_and_ahp_audit :
    TargetIhNaPAndAHPAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Eq. (A.18) `I_h` printed `n_{h,∞}(V) → 1` as `V → +∞`
    have hp2_top : Filter.Tendsto (fun V : ℝ => (V + 515 / 10) / (1094 / 100))
        Filter.atTop Filter.atTop := by
      have hadd : Filter.Tendsto (fun V : ℝ => V + (515 / 10 : ℝ)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right Filter.atTop _ Filter.tendsto_id
      exact Filter.Tendsto.atTop_div_const (by norm_num) hadd
    have hneg_p2 : Filter.Tendsto (fun V : ℝ => -((V + 515 / 10) / (1094 / 100)))
        Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atTop_atBot.comp hp2_top
    have hexp_m2 : Filter.Tendsto (fun V : ℝ => Real.exp (-((V + 515 / 10) / (1094 / 100))))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hneg_p2
    have hdiff_bot : Filter.Tendsto
        (fun V : ℝ => (V + 1142 / 10) / (2033 / 100) - (V + 515 / 10) / (1094 / 100))
        Filter.atTop Filter.atBot := by
      have hlin : (fun V : ℝ => (V + 1142 / 10) / (2033 / 100) - (V + 515 / 10) / (1094 / 100)) =
          fun V => (100 / 2033 - 100 / 1094 : ℝ) * V +
            (1142 / 10 / (2033 / 100) - 515 / 10 / (1094 / 100)) := by
        ext V; ring
      rw [hlin]
      have hmul : Filter.Tendsto (fun V : ℝ => (100 / 2033 - 100 / 1094 : ℝ) * V)
          Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id
      exact Filter.tendsto_atBot_add_const_right Filter.atTop _ hmul
    have hexp_diff : Filter.Tendsto
        (fun V : ℝ => Real.exp ((V + 1142 / 10) / (2033 / 100) - (V + 515 / 10) / (1094 / 100)))
        Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hdiff_bot
    have hratio : Filter.Tendsto (fun V : ℝ => beta_nh_pub V / alpha_nh V)
        Filter.atTop (nhds 0) := by
      have haux : Filter.Tendsto
          (fun V : ℝ => ((33 / 1000 : ℝ) / (183 / 10000)) *
            ((Real.exp (-((V + 515 / 10) / (1094 / 100))) +
              Real.exp ((V + 1142 / 10) / (2033 / 100) - (V + 515 / 10) / (1094 / 100))) /
              (Real.exp (-((V + 515 / 10) / (1094 / 100))) + 1)))
          Filter.atTop (nhds (((33 / 1000 : ℝ) / (183 / 10000)) * ((0 + 0) / (0 + 1)))) :=
        ((hexp_m2.add hexp_diff).div (hexp_m2.add tendsto_const_nhds) (by norm_num)).const_mul _
      have h0 : ((33 / 1000 : ℝ) / (183 / 10000)) * ((0 + 0) / (0 + 1)) = 0 := by norm_num
      rw [h0] at haux
      refine haux.congr fun V => ?_
      unfold beta_nh_pub alpha_nh
      set e1 := Real.exp ((V + 1142 / 10) / (2033 / 100))
      set e2 := Real.exp ((V + 515 / 10) / (1094 / 100))
      have he2_ne : e2 ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hd1 : 1 + e1 ≠ 0 := by positivity
      have hd2 : 1 + e2 ≠ 0 := by positivity
      have hexp1 : Real.exp (-((V + 515 / 10) / (1094 / 100))) = e2⁻¹ := Real.exp_neg _
      have hexp2 : Real.exp ((V + 1142 / 10) / (2033 / 100) - (V + 515 / 10) / (1094 / 100)) =
          e1 / e2 := Real.exp_sub _ _
      rw [hexp1, hexp2]
      have hd3 : e2⁻¹ + 1 ≠ 0 := by positivity
      field_simp [he2_ne, hd1, hd2, hd3]
    have hinf_lim : Filter.Tendsto (fun V : ℝ => 1 / (1 + beta_nh_pub V / alpha_nh V))
        Filter.atTop (nhds (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hratio) (by norm_num)
    have h1 : (1 : ℝ) / (1 + 0) = 1 := by norm_num
    rw [h1] at hinf_lim
    refine hinf_lim.congr fun V => ?_
    unfold gateInf
    have ha_ne : alpha_nh V ≠ 0 := ne_of_gt (alpha_nh_pos V)
    have hden_ne : alpha_nh V + beta_nh_pub V ≠ 0 := by
      linarith [alpha_nh_pos V, beta_nh_pub_pos V]
    field_simp [ha_ne, hden_ne]
  · -- `gateInf (alpha_nh (-70)) (beta_nh_pub (-70)) < 1/10`
    unfold gateInf alpha_nh beta_nh_pub
    have he1_gt : (271 / 100 : ℝ) ^ 2 < Real.exp (((-70 : ℝ) + 1142 / 10) / (2033 / 100)) := by
      calc (271 / 100 : ℝ) ^ 2 ≤ Real.exp ((2 : ℕ) : ℝ) := exp_nat_gt 2
        _ < Real.exp (((-70 : ℝ) + 1142 / 10) / (2033 / 100)) :=
            Real.exp_lt_exp.mpr (by norm_num)
    have he2_lt : Real.exp (((-70 : ℝ) + 515 / 10) / (1094 / 100)) < (271 / 100 : ℝ)⁻¹ := by
      have h1 : Real.exp (((-70 : ℝ) + 515 / 10) / (1094 / 100)) < Real.exp (-1) :=
        Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp 1)⁻¹ < (271 / 100 : ℝ)⁻¹ :=
        inv_strictAnti₀ (by norm_num) exp_one_bounds.1
      linarith
    have ha_lt : (183 / 10000 : ℝ) / (1 + Real.exp (((-70 : ℝ) + 1142 / 10) / (2033 / 100))) <
        22 / 10000 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hb_gt : (24 / 1000 : ℝ) <
        (33 / 1000 : ℝ) / (1 + Real.exp (((-70 : ℝ) + 515 / 10) / (1094 / 100))) := by
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    set a := (183 / 10000 : ℝ) / (1 + Real.exp (((-70 : ℝ) + 1142 / 10) / (2033 / 100)))
    set b := (33 / 1000 : ℝ) / (1 + Real.exp (((-70 : ℝ) + 515 / 10) / (1094 / 100)))
    have ha_p : 0 < a := by dsimp only [a]; positivity
    have hb_p : 0 < b := by dsimp only [b]; positivity
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · -- `1/2 < gateInf (alpha_nh 40) (beta_nh_pub 40)`
    unfold gateInf alpha_nh beta_nh_pub
    set e1 := Real.exp (((40 : ℝ) + 1142 / 10) / (2033 / 100))
    set e2 := Real.exp (((40 : ℝ) + 515 / 10) / (1094 / 100))
    have he1_gt : (100 : ℝ) < e1 := by
      have h5 : (271 / 100 : ℝ) ^ 5 ≤ Real.exp ((5 : ℕ) : ℝ) := exp_nat_gt 5
      have hlt : Real.exp ((5 : ℕ) : ℝ) < e1 := Real.exp_lt_exp.mpr (by norm_num)
      have hnum : (100 : ℝ) < (271 / 100 : ℝ) ^ 5 := by norm_num
      exact lt_trans hnum (lt_of_le_of_lt h5 hlt)
    have hratio_gt : (21 / 10 : ℝ) * e1 < e2 := by
      have hdiff_pow : (21 / 10 : ℝ) ^ 4 <
          (Real.exp (((40 : ℝ) + 515 / 10) / (1094 / 100) -
            ((40 : ℝ) + 1142 / 10) / (2033 / 100))) ^ 4 := by
        rw [← Real.exp_nat_mul]
        have h3 : (271 / 100 : ℝ) ^ 3 ≤ Real.exp ((3 : ℕ) : ℝ) := exp_nat_gt 3
        have hlt : Real.exp ((3 : ℕ) : ℝ) <
            Real.exp ((4 : ℕ) * (((40 : ℝ) + 515 / 10) / (1094 / 100) -
              ((40 : ℝ) + 1142 / 10) / (2033 / 100))) :=
          Real.exp_lt_exp.mpr (by norm_num)
        have hnum : (21 / 10 : ℝ) ^ 4 < (271 / 100 : ℝ) ^ 3 := by norm_num
        linarith
      have hsub_gt : (21 / 10 : ℝ) <
          Real.exp (((40 : ℝ) + 515 / 10) / (1094 / 100) -
            ((40 : ℝ) + 1142 / 10) / (2033 / 100)) := by
        by_contra hle
        push Not at hle
        have := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 4
        linarith
      rw [Real.exp_sub] at hsub_gt
      have h1 : (21 / 10 : ℝ) * e1 < e2 := (lt_div_iff₀ (Real.exp_pos _)).mp hsub_gt
      exact h1
    set a := (183 / 10000 : ℝ) / (1 + e1)
    set b := (33 / 1000 : ℝ) / (1 + e2)
    have ha_p : 0 < a := by dsimp only [a]; positivity
    have hb_p : 0 < b := by dsimp only [b]; positivity
    have hba : b < a := by
      dsimp only [a, b]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · -- `StrictAnti (fun V => gateInf (alpha_nh V) (beta_nh_corr V))`
    intro V1 V2 hlt
    unfold gateInf
    have ha1_p : 0 < alpha_nh V1 := alpha_nh_pos V1
    have ha2_p : 0 < alpha_nh V2 := alpha_nh_pos V2
    have hb1_p : 0 < beta_nh_corr V1 := beta_nh_corr_pos V1
    have hb2_p : 0 < beta_nh_corr V2 := beta_nh_corr_pos V2
    have ha_lt : alpha_nh V2 < alpha_nh V1 := by
      unfold alpha_nh
      refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
      have hexp : Real.exp ((V1 + 1142 / 10) / (2033 / 100)) <
          Real.exp ((V2 + 1142 / 10) / (2033 / 100)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hb_lt : beta_nh_corr V1 < beta_nh_corr V2 := by
      unfold beta_nh_corr
      refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
      have hexp : Real.exp (-(V2 + 515 / 10) / (1094 / 100)) <
          Real.exp (-(V1 + 515 / 10) / (1094 / 100)) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · -- `Tendsto (gateInf alpha_nh beta_nh_corr) atBot (nhds 1)`
    have ha_bot : Filter.Tendsto alpha_nh Filter.atBot (nhds (183 / 10000)) := by
      unfold alpha_nh
      have harg : Filter.Tendsto (fun V : ℝ => (V + 1142 / 10) / (2033 / 100))
          Filter.atBot Filter.atBot :=
        Filter.Tendsto.atBot_div_const (by norm_num)
          (Filter.tendsto_atBot_add_const_right Filter.atBot _ Filter.tendsto_id)
      have hexp : Filter.Tendsto (fun V : ℝ => Real.exp ((V + 1142 / 10) / (2033 / 100)))
          Filter.atBot (nhds 0) :=
        Real.tendsto_exp_atBot.comp harg
      have hdiv : Filter.Tendsto
          (fun V : ℝ => (183 / 10000 : ℝ) / (1 + Real.exp ((V + 1142 / 10) / (2033 / 100))))
          Filter.atBot (nhds ((183 / 10000 : ℝ) / (1 + 0))) :=
        (tendsto_const_nhds (x := (183 / 10000 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num)
      simpa using hdiv
    have hb_bot : Filter.Tendsto beta_nh_corr Filter.atBot (nhds 0) := by
      unfold beta_nh_corr
      have harg : Filter.Tendsto (fun V : ℝ => -(V + 515 / 10) / (1094 / 100))
          Filter.atBot Filter.atTop := by
        have h1 : Filter.Tendsto (fun V : ℝ => -(V + 515 / 10)) Filter.atBot Filter.atTop :=
          Filter.tendsto_neg_atBot_atTop.comp
            (Filter.tendsto_atBot_add_const_right Filter.atBot _ Filter.tendsto_id)
        exact Filter.Tendsto.atTop_div_const (by norm_num) h1
      have hden : Filter.Tendsto
          (fun V : ℝ => 1 + Real.exp (-(V + 515 / 10) / (1094 / 100)))
          Filter.atBot Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atBot 1 (Real.tendsto_exp_atTop.comp harg)
      exact tendsto_const_nhds.div_atTop hden
    have hq : Filter.Tendsto (fun V => alpha_nh V / (alpha_nh V + beta_nh_corr V))
        Filter.atBot (nhds ((183 / 10000 : ℝ) / (183 / 10000 + 0))) :=
      ha_bot.div (ha_bot.add hb_bot) (by norm_num)
    have h1 : (183 / 10000 : ℝ) / (183 / 10000 + 0) = 1 := by norm_num
    simpa only [gateInf, h1] using hq
  · -- `Tendsto (gateInf alpha_nh beta_nh_corr) atTop (nhds 0)`
    have ha_top : Filter.Tendsto alpha_nh Filter.atTop (nhds 0) := by
      unfold alpha_nh
      have harg : Filter.Tendsto (fun V : ℝ => (V + 1142 / 10) / (2033 / 100))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_div_const (by norm_num)
          (Filter.tendsto_atTop_add_const_right Filter.atTop _ Filter.tendsto_id)
      have hden : Filter.Tendsto
          (fun V : ℝ => 1 + Real.exp ((V + 1142 / 10) / (2033 / 100)))
          Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_left Filter.atTop 1 (Real.tendsto_exp_atTop.comp harg)
      exact tendsto_const_nhds.div_atTop hden
    have hb_top : Filter.Tendsto beta_nh_corr Filter.atTop (nhds (33 / 1000)) := by
      unfold beta_nh_corr
      have harg : Filter.Tendsto (fun V : ℝ => -(V + 515 / 10) / (1094 / 100))
          Filter.atTop Filter.atBot := by
        have h1 : Filter.Tendsto (fun V : ℝ => -(V + 515 / 10)) Filter.atTop Filter.atBot :=
          Filter.tendsto_neg_atTop_atBot.comp
            (Filter.tendsto_atTop_add_const_right Filter.atTop _ Filter.tendsto_id)
        exact Filter.Tendsto.atBot_div_const (by norm_num) h1
      have hexp : Filter.Tendsto (fun V : ℝ => Real.exp (-(V + 515 / 10) / (1094 / 100)))
          Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp harg
      have hdiv : Filter.Tendsto
          (fun V : ℝ => (33 / 1000 : ℝ) / (1 + Real.exp (-(V + 515 / 10) / (1094 / 100))))
          Filter.atTop (nhds ((33 / 1000 : ℝ) / (1 + 0))) :=
        (tendsto_const_nhds (x := (33 / 1000 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num)
      simpa using hdiv
    have hq : Filter.Tendsto (fun V => alpha_nh V / (alpha_nh V + beta_nh_corr V))
        Filter.atTop (nhds ((0 : ℝ) / (0 + 33 / 1000))) :=
      ha_top.div (ha_top.add hb_top) (by norm_num)
    have h0 : (0 : ℝ) / (0 + 33 / 1000) = 0 := by norm_num
    simpa only [gateInf, h0] using hq
  · -- Eqs. (A.11)–(A.12): `9999/10000 < gateInf (alpha_mNaP (-60)) (beta_mNaP_pub (-60))`
    unfold gateInf alpha_mNaP beta_mNaP_pub hhRate
    have he_lt1 : Real.exp (-(38023 / 100000 : ℝ) * (-60 - -(64409 / 1000))) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    have he_pos : 0 < Real.exp (-(38023 / 100000 : ℝ) * (-60 - -(64409 / 1000))) := Real.exp_pos _
    have ha_gt : (2 / 10000 : ℝ) <
        16 / 100000 * (38 / 100) * (-60 - -(64409 / 1000)) /
          (1 - Real.exp (-(38023 / 100000 : ℝ) * (-60 - -(64409 / 1000)))) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    have hexp_b : (10 ^ 10 : ℝ) < Real.exp ((421 / 10 - (-60 : ℝ)) / 3) := by
      have h30 : (271 / 100 : ℝ) ^ 30 ≤ Real.exp ((30 : ℕ) : ℝ) := exp_nat_gt 30
      have hlt : Real.exp ((30 : ℕ) : ℝ) < Real.exp ((421 / 10 - (-60 : ℝ)) / 3) :=
        Real.exp_lt_exp.mpr (by norm_num)
      have hnum : (10 ^ 10 : ℝ) < (271 / 100 : ℝ) ^ 30 := by norm_num
      linarith
    have hb_lt : (1 : ℝ) / (1 + Real.exp ((421 / 10 - (-60 : ℝ)) / 3)) < 1 / 10 ^ 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    set a := 16 / 100000 * (38 / 100) * (-60 - -(64409 / 1000)) /
      (1 - Real.exp (-(38023 / 100000 : ℝ) * (-60 - -(64409 / 1000))))
    set b := (1 : ℝ) / (1 + Real.exp ((421 / 10 - (-60 : ℝ)) / 3))
    have hb_pos : 0 < b := by dsimp only [b]; positivity
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · -- Eqs. (A.11)–(A.12): `gateInf (alpha_mNaP (421/10)) (beta_mNaP_pub (421/10)) < 2/100`
    unfold gateInf alpha_mNaP beta_mNaP_pub hhRate
    have hb_eq : (1 : ℝ) / (1 + Real.exp ((421 / 10 - 421 / 10 : ℝ) / 3)) = 1 / 2 := by
      norm_num
    have he_lt : Real.exp (-(38023 / 100000 : ℝ) * (421 / 10 - -(64409 / 1000))) < 1 / 2 := by
      have h1 : Real.exp (-(38023 / 100000 : ℝ) * (421 / 10 - -(64409 / 1000))) < Real.exp (-1) :=
        Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp 1)⁻¹ < 1 / 2 := by
        rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [exp_one_bounds.1]
      linarith
    have ha_lt : 16 / 100000 * (38 / 100) * (421 / 10 - -(64409 / 1000)) /
        (1 - Real.exp (-(38023 / 100000 : ℝ) * (421 / 10 - -(64409 / 1000)))) < 14 / 1000 := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have ha_pos : 0 < 16 / 100000 * (38 / 100) * (421 / 10 - -(64409 / 1000)) /
        (1 - Real.exp (-(38023 / 100000 : ℝ) * (421 / 10 - -(64409 / 1000)))) :=
      div_pos (by norm_num) (by linarith)
    rw [hb_eq]
    set a := 16 / 100000 * (38 / 100) * (421 / 10 - -(64409 / 1000)) /
      (1 - Real.exp (-(38023 / 100000 : ℝ) * (421 / 10 - -(64409 / 1000))))
    -- Note: actually `a < 1/100`! Let's get `a < 1/100` using `e < 1/4`
    have he_lt4 : Real.exp (-(38023 / 100000 : ℝ) * (421 / 10 - -(64409 / 1000))) < 1 / 4 := by
      have h1 : Real.exp (-(38023 / 100000 : ℝ) * (421 / 10 - -(64409 / 1000))) <
          Real.exp (-((2 : ℕ) : ℝ)) :=
        Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp ((2 : ℕ) : ℝ))⁻¹ < 1 / 4 := by
        rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        have hsq := exp_nat_gt 2
        have hnum : (4 : ℝ) < (271 / 100 : ℝ) ^ 2 := by norm_num
        linarith
      linarith
    have ha_lt100 : a < 1 / 100 := by
      dsimp only [a]
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · intro V hV; exact hhRate_pos _ _ _ V (by norm_num) hV
  · intro V hV; exact hhRate_pos _ _ _ V (by norm_num) hV
  · -- Sec. 2.1 (`τ = 60`) vs Eq. (A.19) (`τ = 25`) AHP comparison
    intro s hs
    unfold alpha_nAHP
    refine ⟨?_, ?_⟩
    · have hexp : Real.exp (-s / 25) < Real.exp (-s / 60) :=
        Real.exp_lt_exp.mpr (by linarith)
      linarith
    · rw [mul_div_mul_left _ _ (by norm_num : (3 / 2 : ℝ) ≠ 0), ← Real.exp_sub]
      congr 1; ring
  · -- Ratio at `s = 100 ms` exceeds 10 (`exp(7/3) > 10`)
    unfold alpha_nAHP
    rw [mul_div_mul_left _ _ (by norm_num : (3 / 2 : ℝ) ≠ 0), ← Real.exp_sub]
    have harg : -(100 : ℝ) / 60 - -(100 : ℝ) / 25 = 7 / 3 := by norm_num
    rw [harg]
    have hpow : (10 : ℝ) ^ 3 < (Real.exp (7 / 3 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]
      have h7 : (271 / 100 : ℝ) ^ 7 ≤ Real.exp ((7 : ℕ) : ℝ) := exp_nat_gt 7
      have heq : ((3 : ℕ) : ℝ) * (7 / 3 : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
      rw [heq]
      have hnum : (10 : ℝ) ^ 3 < (271 / 100 : ℝ) ^ 7 := by norm_num
      exact lt_of_lt_of_le hnum h7
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hle 3
    linarith
  · -- Non-autonomous post-spike AHP ODE: `[0, 1]`-invariance & exponential decay to 0
    intro tau n htau hrate hn0_ge hn0_le hode
    have htau_ne : tau ≠ 0 := ne_of_gt htau
    have hdiff_pos : 0 < beta_nAHP - 1 / tau := sub_pos.mpr hrate
    have hdiff_ne : beta_nAHP - 1 / tau ≠ 0 := ne_of_gt hdiff_pos
    set mu : ℝ → ℝ := fun s => Real.exp (beta_nAHP * s + (3 / 2) * tau * (1 - Real.exp (-s / tau)))
    have hmu_pos : ∀ s, 0 < mu s := fun s => Real.exp_pos _
    have hmu_deriv : ∀ s : ℝ, HasDerivAt mu ((beta_nAHP + alpha_nAHP tau s) * mu s) s := by
      intro s
      have h1 : HasDerivAt (fun u : ℝ => -u / tau) (-1 / tau) s := by
        have := ((hasDerivAt_id s).neg).div_const tau
        simpa using this
      have h2 : HasDerivAt (fun u : ℝ => 1 - Real.exp (-u / tau))
          (0 - Real.exp (-s / tau) * (-1 / tau)) s :=
        (hasDerivAt_const s (1 : ℝ)).sub h1.exp
      have h3 : HasDerivAt (fun u : ℝ => beta_nAHP * u + (3 / 2) * tau * (1 - Real.exp (-u / tau)))
          (beta_nAHP * 1 + (3 / 2) * tau * (0 - Real.exp (-s / tau) * (-1 / tau))) s :=
        ((hasDerivAt_id s).const_mul beta_nAHP).add (h2.const_mul ((3 / 2) * tau))
      have h4 : HasDerivAt mu
          (mu s * (beta_nAHP * 1 + (3 / 2) * tau * (0 - Real.exp (-s / tau) * (-1 / tau)))) s :=
        h3.exp
      have hval : mu s * (beta_nAHP * 1 + (3 / 2) * tau * (0 - Real.exp (-s / tau) * (-1 / tau))) =
          (beta_nAHP + alpha_nAHP tau s) * mu s := by
        unfold alpha_nAHP
        field_simp [htau_ne]
        ring
      rwa [hval] at h4
    have hmu0 : mu 0 = 1 := by dsimp only [mu]; simp
    -- 1. `0 ≤ n s` for all `s ≥ 0` via monotonicity of `mu * n`
    have hmn_mono : MonotoneOn (fun s => mu s * n s) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · intro s hs
        exact ((hmu_deriv s).mul (hode s hs)).continuousAt.continuousWithinAt
      · intro s hs
        exact ((hmu_deriv s).mul (hode s (interior_subset hs))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hd : HasDerivAt (fun u => mu u * n u) (alpha_nAHP tau s * mu s) s := by
          have hm : HasDerivAt (fun u => mu u * n u)
              ((beta_nAHP + alpha_nAHP tau s) * mu s * n s +
                mu s * (alpha_nAHP tau s * (1 - n s) - beta_nAHP * n s)) s :=
            (hmu_deriv s).mul (hode s (interior_subset hs))
          have hval : (beta_nAHP + alpha_nAHP tau s) * mu s * n s +
              mu s * (alpha_nAHP tau s * (1 - n s) - beta_nAHP * n s) =
              alpha_nAHP tau s * mu s := by ring
          rwa [hval] at hm
        rw [hd.deriv]
        unfold alpha_nAHP
        exact mul_nonneg (by positivity) (le_of_lt (hmu_pos s))
    have hn_nonneg : ∀ s : ℝ, 0 ≤ s → 0 ≤ n s := by
      intro s hs
      have hle := hmn_mono (Set.mem_Ici.mpr le_rfl) hs hs
      dsimp only at hle
      rw [hmu0, one_mul] at hle
      have h0 : 0 ≤ mu s * n s := le_trans hn0_ge hle
      exact nonneg_of_mul_nonneg_right h0 (hmu_pos s)
    -- 2. `n s ≤ 1` for all `s ≥ 0` via monotonicity of `mu * (1 - n)`
    have hm1n_mono : MonotoneOn (fun s => mu s * (1 - n s)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · intro s hs
        exact ((hmu_deriv s).mul ((hasDerivAt_const s (1 : ℝ)).sub (hode s hs))).continuousAt.continuousWithinAt
      · intro s hs
        exact ((hmu_deriv s).mul ((hasDerivAt_const s (1 : ℝ)).sub (hode s (interior_subset hs)))).differentiableAt.differentiableWithinAt
      · intro s hs
        have hd : HasDerivAt (fun u => mu u * (1 - n u)) (beta_nAHP * mu s) s := by
          have hm : HasDerivAt (fun u => mu u * (1 - n u))
              ((beta_nAHP + alpha_nAHP tau s) * mu s * (1 - n s) +
                mu s * (0 - (alpha_nAHP tau s * (1 - n s) - beta_nAHP * n s))) s :=
            (hmu_deriv s).mul ((hasDerivAt_const s (1 : ℝ)).sub (hode s (interior_subset hs)))
          have hval : (beta_nAHP + alpha_nAHP tau s) * mu s * (1 - n s) +
              mu s * (0 - (alpha_nAHP tau s * (1 - n s) - beta_nAHP * n s)) =
              beta_nAHP * mu s := by ring
          rwa [hval] at hm
        rw [hd.deriv]
        unfold beta_nAHP
        exact mul_nonneg (by norm_num) (le_of_lt (hmu_pos s))
    have hn_le1 : ∀ s : ℝ, 0 ≤ s → n s ≤ 1 := by
      intro s hs
      have hle := hm1n_mono (Set.mem_Ici.mpr le_rfl) hs hs
      dsimp only at hle
      rw [hmu0, one_mul] at hle
      have h0 : 0 ≤ mu s * (1 - n s) := le_trans (sub_nonneg.mpr hn0_le) hle
      have hsub : 0 ≤ 1 - n s := nonneg_of_mul_nonneg_right h0 (hmu_pos s)
      linarith
    -- 3. Exact exponential decay envelope via antitone Lyapunov function `g`
    set cEnv : ℝ := (3 / 2) / (beta_nAHP - 1 / tau)
    set g : ℝ → ℝ := fun s => Real.exp (beta_nAHP * s) * n s - cEnv * Real.exp ((beta_nAHP - 1 / tau) * s)
    have hg_deriv : ∀ s : ℝ, 0 ≤ s →
        HasDerivAt g (-(3 / 2) * Real.exp ((beta_nAHP - 1 / tau) * s) * n s) s := by
      intro s hs
      have he1 : HasDerivAt (fun u : ℝ => Real.exp (beta_nAHP * u))
          (Real.exp (beta_nAHP * s) * (beta_nAHP * 1)) s :=
        ((hasDerivAt_id s).const_mul beta_nAHP).exp
      have he2 : HasDerivAt (fun u : ℝ => cEnv * Real.exp ((beta_nAHP - 1 / tau) * u))
          (cEnv * (Real.exp ((beta_nAHP - 1 / tau) * s) * ((beta_nAHP - 1 / tau) * 1))) s :=
        (((hasDerivAt_id s).const_mul (beta_nAHP - 1 / tau)).exp).const_mul cEnv
      have hsub : HasDerivAt g
          ((Real.exp (beta_nAHP * s) * (beta_nAHP * 1) * n s +
            Real.exp (beta_nAHP * s) * (alpha_nAHP tau s * (1 - n s) - beta_nAHP * n s)) -
            cEnv * (Real.exp ((beta_nAHP - 1 / tau) * s) * ((beta_nAHP - 1 / tau) * 1))) s :=
        (he1.mul (hode s hs)).sub he2
      have hexp_comb : Real.exp (beta_nAHP * s) * Real.exp (-s / tau) =
          Real.exp ((beta_nAHP - 1 / tau) * s) := by
        rw [← Real.exp_add]
        congr 1; ring
      have hval : (Real.exp (beta_nAHP * s) * (beta_nAHP * 1) * n s +
            Real.exp (beta_nAHP * s) * (alpha_nAHP tau s * (1 - n s) - beta_nAHP * n s)) -
            cEnv * (Real.exp ((beta_nAHP - 1 / tau) * s) * ((beta_nAHP - 1 / tau) * 1)) =
          -(3 / 2) * Real.exp ((beta_nAHP - 1 / tau) * s) * n s := by
        unfold alpha_nAHP
        dsimp only [cEnv]
        have hc : (3 / 2 : ℝ) / (beta_nAHP - 1 / tau) * (Real.exp ((beta_nAHP - 1 / tau) * s) *
            ((beta_nAHP - 1 / tau) * 1)) = (3 / 2) * Real.exp ((beta_nAHP - 1 / tau) * s) := by
          calc
            (3 / 2 : ℝ) / (beta_nAHP - 1 / tau) * (Real.exp ((beta_nAHP - 1 / tau) * s) *
                ((beta_nAHP - 1 / tau) * 1))
              = (3 / 2 : ℝ) * Real.exp ((beta_nAHP - 1 / tau) * s) *
                  ((beta_nAHP - 1 / tau) / (beta_nAHP - 1 / tau)) := by ring
            _ = (3 / 2 : ℝ) * Real.exp ((beta_nAHP - 1 / tau) * s) := by
                  rw [div_self hdiff_ne, mul_one]
        rw [hc]
        calc
          Real.exp (beta_nAHP * s) * (beta_nAHP * 1) * n s +
              Real.exp (beta_nAHP * s) * (3 / 2 * Real.exp (-s / tau) * (1 - n s) - beta_nAHP * n s) -
              3 / 2 * Real.exp ((beta_nAHP - 1 / tau) * s)
            = 3 / 2 * (Real.exp (beta_nAHP * s) * Real.exp (-s / tau)) * (1 - n s) -
                3 / 2 * Real.exp ((beta_nAHP - 1 / tau) * s) := by ring
          _ = 3 / 2 * Real.exp ((beta_nAHP - 1 / tau) * s) * (1 - n s) -
                3 / 2 * Real.exp ((beta_nAHP - 1 / tau) * s) := by rw [hexp_comb]
          _ = -(3 / 2) * Real.exp ((beta_nAHP - 1 / tau) * s) * n s := by ring
      rwa [hval] at hsub
    have hg_anti : AntitoneOn g (Set.Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
      · intro s hs; exact (hg_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs; exact (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg_deriv s (interior_subset hs)).deriv]
        have hnn : 0 ≤ n s := hn_nonneg s (interior_subset hs)
        have he_p : 0 < Real.exp ((beta_nAHP - 1 / tau) * s) := Real.exp_pos _
        nlinarith
    have henv : ∀ s : ℝ, 0 ≤ s →
        n s ≤ n 0 * Real.exp (-beta_nAHP * s) +
          cEnv * (Real.exp (-s / tau) - Real.exp (-beta_nAHP * s)) := by
      intro s hs
      have hle := hg_anti (Set.mem_Ici.mpr le_rfl) hs hs
      dsimp only [g] at hle
      simp only [mul_zero, Real.exp_zero, one_mul, mul_one] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (-beta_nAHP * s)))
      have hc1 : Real.exp (-beta_nAHP * s) * Real.exp (beta_nAHP * s) = 1 := by
        rw [← Real.exp_add]; have : -beta_nAHP * s + beta_nAHP * s = 0 := by ring
        rw [this, Real.exp_zero]
      have hc2 : Real.exp (-beta_nAHP * s) * Real.exp ((beta_nAHP - 1 / tau) * s) =
          Real.exp (-s / tau) := by
        rw [← Real.exp_add]; congr 1; ring
      have hlhs : Real.exp (-beta_nAHP * s) *
          (Real.exp (beta_nAHP * s) * n s - cEnv * Real.exp ((beta_nAHP - 1 / tau) * s)) =
          n s - cEnv * Real.exp (-s / tau) := by
        calc
          Real.exp (-beta_nAHP * s) *
              (Real.exp (beta_nAHP * s) * n s - cEnv * Real.exp ((beta_nAHP - 1 / tau) * s))
            = (Real.exp (-beta_nAHP * s) * Real.exp (beta_nAHP * s)) * n s -
                cEnv * (Real.exp (-beta_nAHP * s) * Real.exp ((beta_nAHP - 1 / tau) * s)) := by ring
          _ = n s - cEnv * Real.exp (-s / tau) := by rw [hc1, hc2, one_mul]
      rw [hlhs] at hmul
      linarith
    refine ⟨fun s hs => ⟨hn_nonneg s hs, hn_le1 s hs, henv s hs⟩, ?_⟩
    -- Squeeze `n s → 0` as `s → +∞`
    have he_beta : Filter.Tendsto (fun s : ℝ => Real.exp (-beta_nAHP * s)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (by unfold beta_nAHP; norm_num) Filter.tendsto_id)
    have he_tau : Filter.Tendsto (fun s : ℝ => Real.exp (-s / tau)) Filter.atTop (nhds 0) := by
      have harg : (fun s : ℝ => Real.exp (-s / tau)) = fun s => Real.exp (-(1 / tau) * s) := by
        ext s; congr 1; ring
      rw [harg]
      exact Real.tendsto_exp_atBot.comp
        (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (one_div_pos.mpr htau))
          Filter.tendsto_id)
    have hupper : Filter.Tendsto
        (fun s : ℝ => n 0 * Real.exp (-beta_nAHP * s) +
          cEnv * (Real.exp (-s / tau) - Real.exp (-beta_nAHP * s)))
        Filter.atTop (nhds 0) := by
      have h := (he_beta.const_mul (n 0)).add ((he_tau.sub he_beta).const_mul cEnv)
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.eventually_atTop.mpr ⟨0, fun s hs => hn_nonneg s hs⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun s hs => henv s hs⟩)

theorem solution_membrane_invariance_equilibrium_and_focus_resonance :
    TargetMembraneInvarianceEquilibriumAndFocusResonance := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a) Voltage-clamped gate ODE exact solution & `(0, 1)`-invariance
    intro a b x0 ha hb hx0_0 hx0_1
    dsimp only
    set xinf := gateInf a b
    set x : ℝ → ℝ := fun t => xinf + (x0 - xinf) * Real.exp (-(a + b) * t)
    have hab_pos : 0 < a + b := by linarith
    have hab_ne : a + b ≠ 0 := ne_of_gt hab_pos
    have hxinf_pos : 0 < xinf := div_pos ha hab_pos
    have hxinf_lt1 : xinf < 1 := (div_lt_one hab_pos).mpr (by linarith)
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro t
      have he : HasDerivAt (fun u : ℝ => Real.exp (-(a + b) * u))
          (Real.exp (-(a + b) * t) * (-(a + b) * 1)) t :=
        ((hasDerivAt_id t).const_mul (-(a + b))).exp
      have hx_d : HasDerivAt x
          (0 + (x0 - xinf) * (Real.exp (-(a + b) * t) * (-(a + b) * 1))) t :=
        (hasDerivAt_const t xinf).add (he.const_mul (x0 - xinf))
      have hval : 0 + (x0 - xinf) * (Real.exp (-(a + b) * t) * (-(a + b) * 1)) =
          a * (1 - x t) - b * x t := by
        dsimp only [x, xinf, gateInf]
        field_simp [hab_ne]
        ring
      rwa [hval] at hx_d
    · intro t ht
      have he_pos : 0 < Real.exp (-(a + b) * t) := Real.exp_pos _
      have he_lt1 : Real.exp (-(a + b) * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hconv : xinf + (x0 - xinf) * Real.exp (-(a + b) * t) =
          (1 - Real.exp (-(a + b) * t)) * xinf + Real.exp (-(a + b) * t) * x0 := by ring
      rw [hconv]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-(a + b) * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id)
      have hlim : Filter.Tendsto
          (fun t : ℝ => xinf + (x0 - xinf) * Real.exp (-(a + b) * t))
          Filter.atTop (nhds (xinf + (x0 - xinf) * 0)) :=
        (tendsto_const_nhds (x := xinf)).add (hexp.const_mul (x0 - xinf))
      simpa [x] using hlim
  · -- (b) Full 8-current Table 1 physiological trapping interval `[-88.5, 55]`
    intro g_h g_AHP V psiNaT psiNaP psiKdr psiKaf psiKas psih psiAHP
      hgh hgA h1a h1b h2a h2b h3a h3b h4a h4b h5a h5b h6a h6b h7a h7b
    unfold stellateMembraneRHS
    refine ⟨?_, ?_⟩
    · intro hV
      have t1 : 0 ≤ 24 * psiNaT * (V - 55) := by nlinarith
      have t2 : 0 ≤ (75 / 1000 : ℝ) * psiNaP * (V - 55) := by nlinarith
      have t3 : 0 ≤ 11 * psiKdr * (V - (-85)) := by nlinarith
      have t4 : 0 ≤ (1 / 10 : ℝ) * psiKaf * (V - (-85)) := by nlinarith
      have t5 : 0 ≤ (1 / 2 : ℝ) * psiKas * (V - (-85)) := by nlinarith
      have t6 : 0 ≤ g_h * psih * (V - (-30)) :=
        mul_nonneg (mul_nonneg hgh h6a) (by linarith)
      have t7 : 0 ≤ g_AHP * psiAHP * (V - (-85)) :=
        mul_nonneg (mul_nonneg hgA h7a) (by linarith)
      linarith
    · intro hV
      have t1 : 24 * psiNaT * (V - 55) ≤ 0 := by nlinarith
      have t2 : (75 / 1000 : ℝ) * psiNaP * (V - 55) ≤ 0 := by nlinarith
      have t3 : 11 * psiKdr * (V - (-85)) ≤ 0 := by nlinarith
      have t4 : (1 / 10 : ℝ) * psiKaf * (V - (-85)) ≤ 0 := by nlinarith
      have t5 : (1 / 2 : ℝ) * psiKas * (V - (-85)) ≤ 0 := by nlinarith
      have t6 : g_h * psih * (V - (-30)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hgh h6a) (by linarith)
      have t7 : g_AHP * psiAHP * (V - (-85)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hgA h7a) (by linarith)
      linarith
  · -- (c) Exact `g_AHP`-independence of deterministic no-spike equilibria
    intro g_h g_AHP1 g_AHP2 V psiNaT psiNaP psiKdr psiKaf psiKas psih
    unfold stellateMembraneRHS
    ring
  · -- (d) Theta-band (`4–12 Hz`) focus resonance equivalence
    intro T Delta _hT hdisc
    unfold focusResonantFreq
    have h4pi : 0 < 4 * Real.pi := by positivity
    have hD : 0 < 4 * Delta - T ^ 2 := sub_pos.mpr hdisc
    constructor
    · rintro ⟨hgt, hlt⟩
      have h1 : 16 * Real.pi < Real.sqrt (4 * Delta - T ^ 2) := by
        have := (lt_div_iff₀ h4pi).mp hgt; linarith
      have h2 : Real.sqrt (4 * Delta - T ^ 2) < 48 * Real.pi := by
        have := (div_lt_iff₀ h4pi).mp hlt; linarith
      exact ⟨(Real.lt_sqrt (by positivity)).mp h1, (Real.sqrt_lt' (by positivity)).mp h2⟩
    · rintro ⟨hgt, hlt⟩
      have h1 : 16 * Real.pi < Real.sqrt (4 * Delta - T ^ 2) :=
        (Real.lt_sqrt (by positivity)).mpr hgt
      have h2 : Real.sqrt (4 * Delta - T ^ 2) < 48 * Real.pi :=
        (Real.sqrt_lt' (by positivity)).mpr hlt
      exact ⟨(lt_div_iff₀ h4pi).mpr (by linarith), (div_lt_iff₀ h4pi).mpr (by linarith)⟩
  · -- Sec. 3.3 witness `f_res = 6.32 Hz ∈ (4, 12)`
    refine ⟨-2, 1 + (2 * Real.pi * (632 / 100)) ^ 2, by norm_num, ?_, ?_, ?_, ?_⟩
    · have hpos : 0 < (2 * Real.pi * (632 / 100)) ^ 2 := sq_pos_of_pos (by positivity)
      linarith
    · unfold focusResonantFreq
      have hsimp : 4 * (1 + (2 * Real.pi * (632 / 100)) ^ 2) - (-2 : ℝ) ^ 2 =
          (4 * Real.pi * (632 / 100)) ^ 2 := by ring
      rw [hsimp, Real.sqrt_sq (by positivity)]
      have h4pi_ne : 4 * Real.pi ≠ 0 := by positivity
      field_simp [h4pi_ne]
    · unfold focusResonantFreq
      have hsimp : 4 * (1 + (2 * Real.pi * (632 / 100)) ^ 2) - (-2 : ℝ) ^ 2 =
          (4 * Real.pi * (632 / 100)) ^ 2 := by ring
      rw [hsimp, Real.sqrt_sq (by positivity)]
      have h4pi_ne : 4 * Real.pi ≠ 0 := by positivity
      have heq : 4 * Real.pi * (632 / 100) / (4 * Real.pi) = 632 / 100 := by
        field_simp [h4pi_ne]
      rw [heq]; norm_num
    · unfold focusResonantFreq
      have hsimp : 4 * (1 + (2 * Real.pi * (632 / 100)) ^ 2) - (-2 : ℝ) ^ 2 =
          (4 * Real.pi * (632 / 100)) ^ 2 := by ring
      rw [hsimp, Real.sqrt_sq (by positivity)]
      have h4pi_ne : 4 * Real.pi ≠ 0 := by positivity
      have heq : 4 * Real.pi * (632 / 100) / (4 * Real.pi) = 632 / 100 := by
        field_simp [h4pi_ne]
      rw [heq]; norm_num

end BioProblems.Proofs.EntorhinalStellateClusteredFiring
