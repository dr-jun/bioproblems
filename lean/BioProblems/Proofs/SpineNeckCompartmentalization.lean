import BioProblems.Statements.SpineNeckCompartmentalization

/-!
# Verified Proofs for Dendritic Spine Neck Compartmentalization Biophysics

Machine-checked Lean 4 proofs for Tønnesen, Katona, Rózsa & Nägerl (2014),
*Nature Neuroscience* (DOI `10.1038/nn.3682`, PMID `24657968`):
1. Diffusion time constant scaling, derivatives, monotonicity & tracer universality
   (`solution_diffusion_morphology_scaling`).
2. Ohm–Fick neck resistance equivalence & LTP biochemical–electrical dissociation
   (`solution_ohm_fick_equivalence_and_ltp_dissociation`).
3. Passive two-compartment voltage-divider EPSP ratio, opposite `R_neck` sensitivities,
   exact LTP 50%-drop bounds & sharp AM–GM peak attenuation
   (`solution_two_compartment_epsp_divider`).
-/

namespace BioProblems.Proofs.SpineNeckCompartmentalization

open BioProblems.Statements.SpineNeckCompartmentalization

private lemma tauSphere_closed (wHead L D wNeck : ℝ) (hD : D ≠ 0) (hw : wNeck ≠ 0) :
    tauSphere wHead L D wNeck = (2 * wHead ^ 3 * L) / (3 * D * wNeck ^ 2) := by
  unfold tauSphere tauDiff sphericalHeadVolume spheroidHeadVolume neckArea
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hD, hw]
  ring

theorem solution_diffusion_morphology_scaling : TargetDiffusionMorphologyScaling := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro wHead hLen L D wNeck hD hw
    constructor
    · unfold tauGeom tauDiff spheroidHeadVolume neckArea
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi, hD, hw]
      ring
    · exact tauSphere_closed wHead L D wNeck hD hw
  · intro wHead L D wNeck kh kL kD kn hD hw hkD hkn
    have hD0 : D ≠ 0 := ne_of_gt hD
    have hw0 : wNeck ≠ 0 := ne_of_gt hw
    have hkD0 : kD * D ≠ 0 := ne_of_gt (mul_pos hkD hD)
    have hkn0 : kn * wNeck ≠ 0 := ne_of_gt (mul_pos hkn hw)
    rw [tauSphere_closed (kh * wHead) (kL * L) (kD * D) (kn * wNeck) hkD0 hkn0,
      tauSphere_closed wHead L D wNeck hD0 hw0]
    have hkD_ne : kD ≠ 0 := ne_of_gt hkD
    have hkn_ne : kn ≠ 0 := ne_of_gt hkn
    field_simp [hD0, hw0, hkD_ne, hkn_ne]
  · intro V L D wNeck kn hD hw hkn
    unfold tauDiff neckArea
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hD0 : D ≠ 0 := ne_of_gt hD
    have hw0 : wNeck ≠ 0 := ne_of_gt hw
    have hkn0 : kn ≠ 0 := ne_of_gt hkn
    field_simp [hpi, hD0, hw0, hkn0]
  · intro V L D wNeck _hV _hL hD hw
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hw0 : wNeck ≠ 0 := ne_of_gt hw
    have hD0 : D ≠ 0 := ne_of_gt hD
    have h1 : HasDerivAt (fun w : ℝ => w / 2) (1 / 2) wNeck :=
      (hasDerivAt_id wNeck).div_const 2
    have h2 : HasDerivAt (fun w : ℝ => (w / 2) ^ 2) (2 * (wNeck / 2) ^ (2 - 1) * (1 / 2)) wNeck :=
      h1.pow 2
    have h3 : HasDerivAt (fun w : ℝ => D * (Real.pi * (w / 2) ^ 2))
        (D * (Real.pi * (2 * (wNeck / 2) ^ (2 - 1) * (1 / 2)))) wNeck :=
      (h2.const_mul Real.pi).const_mul D
    have hden : D * (Real.pi * (wNeck / 2) ^ 2) ≠ 0 := by
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      positivity
    have h4 := (hasDerivAt_const wNeck (V * L)).div h3 hden
    have heq :
        (0 * (D * (Real.pi * (wNeck / 2) ^ 2)) -
            V * L * (D * (Real.pi * (2 * (wNeck / 2) ^ (2 - 1) * (1 / 2))))) /
          (D * (Real.pi * (wNeck / 2) ^ 2)) ^ 2 =
        -(2 / wNeck) * tauDiff V L D (neckArea wNeck) := by
      unfold tauDiff neckArea
      field_simp [hpi, hD0, hw0]
      ring
    rw [← heq]
    exact h4
  · intro wHead L D wNeck hwHead _hL hD hwNeck
    have hD0 : D ≠ 0 := ne_of_gt hD
    have hw0 : wNeck ≠ 0 := ne_of_gt hwNeck
    have hwh0 : wHead ≠ 0 := ne_of_gt hwHead
    have hfun : (fun wh : ℝ => tauSphere wh L D wNeck) =
        (fun wh : ℝ => (2 * L / (3 * D * wNeck ^ 2)) * wh ^ 3) := by
      funext wh
      rw [tauSphere_closed wh L D wNeck hD0 hw0]
      ring
    rw [hfun]
    have hd : HasDerivAt (fun wh : ℝ => (2 * L / (3 * D * wNeck ^ 2)) * wh ^ 3)
        ((2 * L / (3 * D * wNeck ^ 2)) * (3 * wHead ^ 2)) wHead := by
      have hpow : HasDerivAt (fun wh : ℝ => wh ^ 3) (↑(3 : ℕ) * wHead ^ (3 - 1)) wHead :=
        hasDerivAt_pow 3 wHead
      have hpow' : HasDerivAt (fun wh : ℝ => wh ^ 3) (3 * wHead ^ 2) wHead := by
        simpa using hpow
      exact hpow'.const_mul (2 * L / (3 * D * wNeck ^ 2))
    have heq : (2 * L / (3 * D * wNeck ^ 2)) * (3 * wHead ^ 2) =
        (3 / wHead) * tauSphere wHead L D wNeck := by
      rw [tauSphere_closed wHead L D wNeck hD0 hw0]
      field_simp [hD0, hw0, hwh0]
    rw [← heq]
    exact hd
  · intro V L D w1 w2 hV hL hD hw1 hw12
    unfold tauDiff neckArea
    have hpi : 0 < Real.pi := Real.pi_pos
    have hnum : 0 < V * L := mul_pos hV hL
    have hden1 : 0 < D * (Real.pi * (w1 / 2) ^ 2) := by positivity
    have hsq : (w1 / 2) ^ 2 < (w2 / 2) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    have hden_lt : D * (Real.pi * (w1 / 2) ^ 2) < D * (Real.pi * (w2 / 2) ^ 2) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq hpi) hD
    exact div_lt_div_of_pos_left hnum hden1 hden_lt
  · intro h1 h2 L D wNeck hh1 hh12 hL hD hw
    have hD0 : D ≠ 0 := ne_of_gt hD
    have hw0 : wNeck ≠ 0 := ne_of_gt hw
    rw [tauSphere_closed h1 L D wNeck hD0 hw0, tauSphere_closed h2 L D wNeck hD0 hw0]
    have hden : 0 < 3 * D * wNeck ^ 2 := by positivity
    have hcube : h1 ^ 3 < h2 ^ 3 :=
      pow_lt_pow_left₀ hh12 (le_of_lt hh1) (by norm_num)
    have hnum : 2 * h1 ^ 3 * L < 2 * h2 ^ 3 * L :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcube (by norm_num)) hL
    exact div_lt_div_of_pos_right hnum hden
  · intro V L D1 D2 A hV hL hD1 hD2 hA
    unfold tauDiff
    have hV0 : V ≠ 0 := ne_of_gt hV
    have hL0 : L ≠ 0 := ne_of_gt hL
    have hD10 : D1 ≠ 0 := ne_of_gt hD1
    have hD20 : D2 ≠ 0 := ne_of_gt hD2
    have hA0 : A ≠ 0 := ne_of_gt hA
    field_simp [hV0, hL0, hD10, hD20, hA0]

theorem solution_ohm_fick_equivalence_and_ltp_dissociation :
    TargetOhmFickEquivalenceAndLTPDissociation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rho V L D A hV hD hA
    unfold rNeckTau tauDiff rNeckMorph
    field_simp [hV, hD, hA]
  · intro rho V L D1 D2 A hrho hV _hL hD1 hD2 hA
    have hrho0 : rho ≠ 0 := ne_of_gt hrho
    have hV0 : V ≠ 0 := ne_of_gt hV
    have hD10 : D1 ≠ 0 := ne_of_gt hD1
    have hD20 : D2 ≠ 0 := ne_of_gt hD2
    have hA0 : A ≠ 0 := ne_of_gt hA
    constructor
    · unfold tauDiff rNeckMorph
      field_simp [hrho0, hD10, hA0]
    · unfold rNeckTau tauDiff
      field_simp [hV0, hD10, hD20, hA0]
  · intro rho L wNeck alphaL alphaW hrho hL hw hαL hαW
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hw0 : wNeck ≠ 0 := ne_of_gt hw
    have hαW0 : alphaW ≠ 0 := ne_of_gt hαW
    have hscale : rNeckMorphGeom rho (alphaL * L) (alphaW * wNeck) =
        (alphaL / alphaW ^ 2) * rNeckMorphGeom rho L wNeck := by
      unfold rNeckMorphGeom rNeckMorph neckArea
      field_simp [hpi, hw0, hαW0]
    refine ⟨hscale, ?_⟩
    intro hαL1 hαW1
    rw [hscale]
    have hRpos : 0 < rNeckMorphGeom rho L wNeck := by
      unfold rNeckMorphGeom rNeckMorph neckArea
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      positivity
    have h1w : 1 < alphaW ^ 2 := one_lt_pow₀ hαW1 (by norm_num)
    have hfac : alphaL / alphaW ^ 2 < 1 :=
      (div_lt_one (by positivity)).mpr (lt_trans hαL1 h1w)
    exact mul_lt_of_lt_one_left hRpos hfac
  · intro rho V L D wNeck alphaV alphaL alphaW hrho hV hL hD hw hαV hαL hαW
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hD0 : D ≠ 0 := ne_of_gt hD
    have hw0 : wNeck ≠ 0 := ne_of_gt hw
    have hαL0 : alphaL ≠ 0 := ne_of_gt hαL
    have hαW0 : alphaW ≠ 0 := ne_of_gt hαW
    have htau_scale :
        tauDiff (alphaV * V) (alphaL * L) D (neckArea (alphaW * wNeck)) =
          (alphaV * alphaL / alphaW ^ 2) * tauDiff V L D (neckArea wNeck) := by
      unfold tauDiff neckArea
      field_simp [hpi, hD0, hw0, hαW0]
    have htau_pos : 0 < tauDiff V L D (neckArea wNeck) := by
      unfold tauDiff neckArea
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      positivity
    have hiff :
        tauDiff (alphaV * V) (alphaL * L) D (neckArea (alphaW * wNeck)) =
          tauDiff V L D (neckArea wNeck) ↔ alphaV * alphaL = alphaW ^ 2 := by
      rw [htau_scale]
      constructor
      · intro heq
        have hfac : alphaV * alphaL / alphaW ^ 2 = 1 := by
          have hsub : (alphaV * alphaL / alphaW ^ 2 - 1) * tauDiff V L D (neckArea wNeck) = 0 := by
            linarith
          rcases mul_eq_zero.mp hsub with h0 | h0
          · linarith
          · linarith
        exact (div_eq_one_iff_eq (pow_ne_zero 2 hαW0)).mp hfac
      · intro hcond
        rw [hcond, div_self (pow_ne_zero 2 hαW0), one_mul]
    refine ⟨htau_scale, hiff, ?_⟩
    intro hlt hαVeq
    constructor
    · have hRscale : rNeckMorphGeom rho (alphaL * L) (alphaW * wNeck) =
          (alphaL / alphaW ^ 2) * rNeckMorphGeom rho L wNeck := by
        unfold rNeckMorphGeom rNeckMorph neckArea
        field_simp [hpi, hw0, hαW0]
      rw [hRscale]
      have hRpos : 0 < rNeckMorphGeom rho L wNeck := by
        unfold rNeckMorphGeom rNeckMorph neckArea
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        positivity
      have hfac : alphaL / alphaW ^ 2 < 1 := (div_lt_one (by positivity)).mpr hlt
      exact mul_lt_of_lt_one_left hRpos hfac
    · rw [hiff, hαVeq]
      field_simp [hαL0]

theorem solution_two_compartment_epsp_divider : TargetTwoCompartmentEPSPDivider := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eSyn gSyn rNeck rDend _he hg hrn hrd
    dsimp only
    unfold epspSpine epspDend rSpine
    have hden : 1 + gSyn * (rNeck + rDend) ≠ 0 := by positivity
    have hrn0 : rNeck ≠ 0 := ne_of_gt hrn
    have hrd0 : rDend ≠ 0 := ne_of_gt hrd
    constructor
    · field_simp [hden, hrn0]
      ring
    · field_simp [hden, hrn0, hrd0]
      ring
  · intro eSyn gSyn rNeck rDend he hg hrn hrd
    unfold epspSpine epspDend rSpine
    have hden_pos : 0 < 1 + gSyn * (rNeck + rDend) := by positivity
    have hden : 1 + gSyn * (rNeck + rDend) ≠ 0 := ne_of_gt hden_pos
    have he0 : eSyn ≠ 0 := ne_of_gt he
    have hg0 : gSyn ≠ 0 := ne_of_gt hg
    have hrd0 : rDend ≠ 0 := ne_of_gt hrd
    have hrs0 : rNeck + rDend ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hden, he0, hg0, hrd0]
      ring
    · field_simp [hden, he0, hg0, hrs0]
    · positivity
    · apply div_le_div_of_nonneg_right _ (le_of_lt hden_pos)
      have h : 0 ≤ eSyn * gSyn * rNeck := by positivity
      have hsplit : eSyn * gSyn * (rNeck + rDend) = eSyn * gSyn * rNeck + eSyn * gSyn * rDend := by
        ring
      linarith
    · rw [div_lt_iff₀ hden_pos]
      have hsplit : eSyn * (1 + gSyn * (rNeck + rDend)) = eSyn + eSyn * gSyn * (rNeck + rDend) := by
        ring
      linarith
    · intro hrn_pos
      apply div_lt_div_of_pos_right _ hden_pos
      have h : 0 < eSyn * gSyn * rNeck := by positivity
      have hsplit : eSyn * gSyn * (rNeck + rDend) = eSyn * gSyn * rNeck + eSyn * gSyn * rDend := by
        ring
      linarith
  · intro e1 e2 g1 g2 rNeck rDend he1 he2 hg1 hg2 hrn hrd
    unfold epspSpine epspDend rSpine
    have hden1 : 1 + g1 * (rNeck + rDend) ≠ 0 := by positivity
    have hden2 : 1 + g2 * (rNeck + rDend) ≠ 0 := by positivity
    have he10 : e1 ≠ 0 := ne_of_gt he1
    have he20 : e2 ≠ 0 := ne_of_gt he2
    have hg10 : g1 ≠ 0 := ne_of_gt hg1
    have hg20 : g2 ≠ 0 := ne_of_gt hg2
    have hrd0 : rDend ≠ 0 := ne_of_gt hrd
    field_simp [hden1, hden2, he10, he20, hg10, hg20, hrd0]
  · intro eSyn gSyn rNeck rDend _he hg hrn hrd
    have hden : 1 + gSyn * (rNeck + rDend) ≠ 0 := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hr : HasDerivAt (fun r : ℝ => r + rDend) 1 rNeck :=
        (hasDerivAt_id rNeck).add_const rDend
      have hnum : HasDerivAt (fun r : ℝ => eSyn * gSyn * (r + rDend)) (eSyn * gSyn * 1) rNeck :=
        hr.const_mul (eSyn * gSyn)
      have hden_d : HasDerivAt (fun r : ℝ => 1 + gSyn * (r + rDend)) (gSyn * 1) rNeck :=
        (hr.const_mul gSyn).const_add 1
      have hdiv := hnum.div hden_d hden
      have hval :
          (eSyn * gSyn * 1 * (1 + gSyn * (rNeck + rDend)) -
              eSyn * gSyn * (rNeck + rDend) * (gSyn * 1)) /
            (1 + gSyn * (rNeck + rDend)) ^ 2 =
          eSyn * gSyn / (1 + gSyn * (rNeck + rDend)) ^ 2 := by
        congr 1; ring
      rw [← hval]
      exact hdiv
    · have hr : HasDerivAt (fun r : ℝ => r + rDend) 1 rNeck :=
        (hasDerivAt_id rNeck).add_const rDend
      have hnum : HasDerivAt (fun _ : ℝ => eSyn * gSyn * rDend) 0 rNeck :=
        hasDerivAt_const rNeck (eSyn * gSyn * rDend)
      have hden_d : HasDerivAt (fun r : ℝ => 1 + gSyn * (r + rDend)) (gSyn * 1) rNeck :=
        (hr.const_mul gSyn).const_add 1
      have hdiv := hnum.div hden_d hden
      have hval :
          (0 * (1 + gSyn * (rNeck + rDend)) - eSyn * gSyn * rDend * (gSyn * 1)) /
            (1 + gSyn * (rNeck + rDend)) ^ 2 =
          -(eSyn * gSyn ^ 2 * rDend) / (1 + gSyn * (rNeck + rDend)) ^ 2 := by
        congr 1; ring
      rw [← hval]
      exact hdiv
    · have hnum : HasDerivAt (fun g : ℝ => eSyn * g * (rNeck + rDend))
          (eSyn * 1 * (rNeck + rDend)) gSyn :=
        ((hasDerivAt_id gSyn).const_mul eSyn).mul_const (rNeck + rDend)
      have hden_d : HasDerivAt (fun g : ℝ => 1 + g * (rNeck + rDend))
          (1 * (rNeck + rDend)) gSyn :=
        ((hasDerivAt_id gSyn).mul_const (rNeck + rDend)).const_add 1
      have hdiv := hnum.div hden_d hden
      have hval :
          (eSyn * 1 * (rNeck + rDend) * (1 + gSyn * (rNeck + rDend)) -
              eSyn * gSyn * (rNeck + rDend) * (1 * (rNeck + rDend))) /
            (1 + gSyn * (rNeck + rDend)) ^ 2 =
          eSyn * (rNeck + rDend) / (1 + gSyn * (rNeck + rDend)) ^ 2 := by
        congr 1; ring
      rw [← hval]
      exact hdiv
    · have hnum : HasDerivAt (fun g : ℝ => eSyn * g * rDend) (eSyn * 1 * rDend) gSyn :=
        ((hasDerivAt_id gSyn).const_mul eSyn).mul_const rDend
      have hden_d : HasDerivAt (fun g : ℝ => 1 + g * (rNeck + rDend))
          (1 * (rNeck + rDend)) gSyn :=
        ((hasDerivAt_id gSyn).mul_const (rNeck + rDend)).const_add 1
      have hdiv := hnum.div hden_d hden
      have hval :
          (eSyn * 1 * rDend * (1 + gSyn * (rNeck + rDend)) -
              eSyn * gSyn * rDend * (1 * (rNeck + rDend))) /
            (1 + gSyn * (rNeck + rDend)) ^ 2 =
          eSyn * rDend / (1 + gSyn * (rNeck + rDend)) ^ 2 := by
        congr 1; ring
      rw [← hval]
      exact hdiv
  · intro eSyn gSyn rNeck rDend he hg hrn hrd
    have hd1 : 0 < 1 + gSyn * (rNeck + rDend) := by positivity
    have hd2 : 0 < 1 + gSyn * (rNeck / 2 + rDend) := by positivity
    have hd1_ne : 1 + gSyn * (rNeck + rDend) ≠ 0 := ne_of_gt hd1
    have hd2_ne : 1 + gSyn * (rNeck / 2 + rDend) ≠ 0 := ne_of_gt hd2
    have he0 : eSyn ≠ 0 := ne_of_gt he
    have hg0 : gSyn ≠ 0 := ne_of_gt hg
    have hrd0 : rDend ≠ 0 := ne_of_gt hrd
    have hrs0 : rNeck + rDend ≠ 0 := by linarith
    have hdrop_eq :
        (epspSpine eSyn gSyn rNeck rDend - epspSpine eSyn gSyn (rNeck / 2) rDend) /
            epspSpine eSyn gSyn rNeck rDend =
          (rNeck / 2) / ((rNeck + rDend) * (1 + gSyn * (rNeck / 2 + rDend))) := by
      unfold epspSpine rSpine
      field_simp [hd1_ne, hd2_ne, he0, hg0, hrs0]
      ring
    refine ⟨?_, ?_, hdrop_eq, ?_, ?_, ?_, ?_⟩
    · unfold epspSpine rSpine
      have hrewrite :
          (1 / 2) * (eSyn * gSyn * (rNeck + rDend) / (1 + gSyn * (rNeck + rDend))) =
            (eSyn * gSyn * (rNeck + rDend)) / (2 * (1 + gSyn * (rNeck + rDend))) := by
        field_simp [hd1_ne]
      rw [hrewrite, div_lt_div_iff₀ (by positivity) hd2]
      have hdiff :
          (eSyn * gSyn * (rNeck / 2 + rDend)) * (2 * (1 + gSyn * (rNeck + rDend))) -
            (eSyn * gSyn * (rNeck + rDend)) * (1 + gSyn * (rNeck / 2 + rDend)) =
          eSyn * gSyn * (rDend + gSyn * (rNeck + rDend) * (rNeck / 2 + rDend)) := by ring
      have hkey :
          0 < eSyn * gSyn * (rDend + gSyn * (rNeck + rDend) * (rNeck / 2 + rDend)) := by
        positivity
      linarith
    · unfold epspSpine rSpine
      rw [div_lt_div_iff₀ hd2 hd1]
      have hdiff :
          (eSyn * gSyn * (rNeck + rDend)) * (1 + gSyn * (rNeck / 2 + rDend)) -
            (eSyn * gSyn * (rNeck / 2 + rDend)) * (1 + gSyn * (rNeck + rDend)) =
          eSyn * gSyn * (rNeck / 2) := by ring
      have hkey : 0 < eSyn * gSyn * (rNeck / 2) := by positivity
      linarith
    · unfold epspDend rSpine
      apply div_lt_div_of_pos_left (by positivity) hd2
      have hdiff : (1 + gSyn * (rNeck + rDend)) - (1 + gSyn * (rNeck / 2 + rDend)) =
          gSyn * (rNeck / 2) := by ring
      have hkey : 0 < gSyn * (rNeck / 2) := by positivity
      linarith
    · unfold epspDend rSpine
      have hrewrite :
          2 * (eSyn * gSyn * rDend / (1 + gSyn * (rNeck + rDend))) =
            (2 * (eSyn * gSyn * rDend)) / (1 + gSyn * (rNeck + rDend)) := by ring
      rw [hrewrite, div_lt_div_iff₀ hd2 hd1]
      have hdiff :
          (2 * (eSyn * gSyn * rDend)) * (1 + gSyn * (rNeck / 2 + rDend)) -
            (eSyn * gSyn * rDend) * (1 + gSyn * (rNeck + rDend)) =
          eSyn * gSyn * rDend * (1 + gSyn * rDend) := by ring
      have hkey : 0 < eSyn * gSyn * rDend * (1 + gSyn * rDend) := by positivity
      linarith
    · unfold epspDend rSpine
      field_simp [hd1_ne, hd2_ne, he0, hg0, hrd0]
      ring
    · rw [hdrop_eq]
      set s := Real.sqrt (2 * gSyn * rDend * (1 + gSyn * rDend))
      have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = 2 * gSyn * rDend * (1 + gSyn * rDend) :=
        Real.sq_sqrt (by positivity)
      have hden_rhs : 0 < 2 * (1 + (3 / 2) * gSyn * rDend + s) := by positivity
      have hden_lhs : 0 < (rNeck + rDend) * (1 + gSyn * (rNeck / 2 + rDend)) := by positivity
      rw [div_le_div_iff₀ hden_lhs hden_rhs]
      have hA : 0 ≤ (1 / 2) * gSyn * rNeck ^ 2 + rDend * (1 + gSyn * rDend) := by positivity
      have hB : 0 ≤ rNeck * s := mul_nonneg (le_of_lt hrn) hs_nonneg
      have hsq_diff :
          ((1 / 2) * gSyn * rNeck ^ 2 + rDend * (1 + gSyn * rDend)) ^ 2 - (rNeck * s) ^ 2 =
            ((1 / 2) * gSyn * rNeck ^ 2 - rDend * (1 + gSyn * rDend)) ^ 2 := by
        have hmul : (rNeck * s) ^ 2 = rNeck ^ 2 * s ^ 2 := by ring
        rw [hmul, hs_sq]
        ring
      have hsq_le : (rNeck * s) ^ 2 ≤
          ((1 / 2) * gSyn * rNeck ^ 2 + rDend * (1 + gSyn * rDend)) ^ 2 := by
        have hnn : 0 ≤ ((1 / 2) * gSyn * rNeck ^ 2 - rDend * (1 + gSyn * rDend)) ^ 2 :=
          sq_nonneg _
        linarith
      have hlin : rNeck * s ≤ (1 / 2) * gSyn * rNeck ^ 2 + rDend * (1 + gSyn * rDend) := by
        rw [← Real.sqrt_sq hB, ← Real.sqrt_sq hA]
        exact Real.sqrt_le_sqrt hsq_le
      have hident :
          1 * ((rNeck + rDend) * (1 + gSyn * (rNeck / 2 + rDend))) -
            (rNeck / 2) * (2 * (1 + (3 / 2) * gSyn * rDend + s)) =
          ((1 / 2) * gSyn * rNeck ^ 2 + rDend * (1 + gSyn * rDend)) - rNeck * s := by ring
      linarith
  · intro eSyn gSyn rDend he hg hrd
    dsimp only
    set rStar := Real.sqrt (2 * rDend * (1 + gSyn * rDend) / gSyn)
    have hrStar_pos : 0 < rStar := Real.sqrt_pos.mpr (by positivity)
    refine ⟨hrStar_pos, ?_⟩
    have hd1 : 1 + gSyn * (rStar + rDend) ≠ 0 := by positivity
    have hd2 : 1 + gSyn * (rStar / 2 + rDend) ≠ 0 := by positivity
    have he0 : eSyn ≠ 0 := ne_of_gt he
    have hg0 : gSyn ≠ 0 := ne_of_gt hg
    have hrs0 : rStar + rDend ≠ 0 := by positivity
    have hdrop_eq :
        (epspSpine eSyn gSyn rStar rDend - epspSpine eSyn gSyn (rStar / 2) rDend) /
            epspSpine eSyn gSyn rStar rDend =
          (rStar / 2) / ((rStar + rDend) * (1 + gSyn * (rStar / 2 + rDend))) := by
      unfold epspSpine rSpine
      field_simp [hd1, hd2, he0, hg0, hrs0]
      ring
    rw [hdrop_eq]
    set s := Real.sqrt (2 * gSyn * rDend * (1 + gSyn * rDend))
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = 2 * gSyn * rDend * (1 + gSyn * rDend) := Real.sq_sqrt (by positivity)
    have hr_sq : rStar ^ 2 = 2 * rDend * (1 + gSyn * rDend) / gSyn := Real.sq_sqrt (by positivity)
    have hgr_sq : (1 / 2) * gSyn * rStar ^ 2 = rDend * (1 + gSyn * rDend) := by
      rw [hr_sq]
      field_simp [hg0]
    have hrs_eq : rStar * s = 2 * rDend * (1 + gSyn * rDend) := by
      have h1 : 0 ≤ rStar * s := mul_nonneg (le_of_lt hrStar_pos) hs_nonneg
      have h2 : 0 ≤ 2 * rDend * (1 + gSyn * rDend) := by positivity
      have hsq : (rStar * s) ^ 2 = (2 * rDend * (1 + gSyn * rDend)) ^ 2 := by
        calc (rStar * s) ^ 2 = rStar ^ 2 * s ^ 2 := by ring
          _ = (2 * rDend * (1 + gSyn * rDend) / gSyn) *
                (2 * gSyn * rDend * (1 + gSyn * rDend)) := by rw [hr_sq, hs_sq]
          _ = (2 * rDend * (1 + gSyn * rDend)) ^ 2 := by field_simp [hg0]
      rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2, hsq]
    have hden_lhs : (rStar + rDend) * (1 + gSyn * (rStar / 2 + rDend)) ≠ 0 := by positivity
    have hden_rhs : 2 * (1 + (3 / 2) * gSyn * rDend + s) ≠ 0 := by positivity
    rw [div_eq_div_iff hden_lhs hden_rhs]
    have hident :
        (rStar / 2) * (2 * (1 + (3 / 2) * gSyn * rDend + s)) -
          1 * ((rStar + rDend) * (1 + gSyn * (rStar / 2 + rDend))) =
        rStar * s - ((1 / 2) * gSyn * rStar ^ 2 + rDend * (1 + gSyn * rDend)) := by ring
    linarith

end BioProblems.Proofs.SpineNeckCompartmentalization
