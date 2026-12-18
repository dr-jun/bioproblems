import BioProblems.Statements.RegulativeDifferentiationBifurcation

/-!
# Verified Proofs: Regulative Stem-Cell Differentiation & Self-Consistent Bifurcation

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.RegulativeDifferentiationBifurcation` for Nakajima & Kaneko (2007),
`arXiv:0712.0545`.
-/

namespace BioProblems.Proofs.RegulativeDifferentiationBifurcation

open BioProblems.Statements.RegulativeDifferentiationBifurcation

private lemma hillFrac_lt_hillFrac {u1 u2 Kv beta : ℝ}
    (hu2 : 0 < u2) (hlt : u2 < u1) (hKv : 0 < Kv) (hbeta : 0 < beta) :
    hillFrac u2 Kv beta < hillFrac u1 Kv beta := by
  unfold hillFrac
  have hu1 : 0 < u1 := lt_trans hu2 hlt
  have hp2 : 0 < u2 ^ beta := Real.rpow_pos_of_pos hu2 beta
  have hp1 : 0 < u1 ^ beta := Real.rpow_pos_of_pos hu1 beta
  have hK : 0 < Kv ^ beta := Real.rpow_pos_of_pos hKv beta
  have hpow_lt : u2 ^ beta < u1 ^ beta := Real.rpow_lt_rpow (le_of_lt hu2) hlt hbeta
  have hd2 : 0 < Kv ^ beta + u2 ^ beta := by linarith
  have hd1 : 0 < Kv ^ beta + u1 ^ beta := by linarith
  rw [div_lt_div_iff₀ hd2 hd1]
  nlinarith

theorem solution_single_cell_feedback_invariance :
    TargetSingleCellFeedbackInvariance := by
  constructor
  · intro tau Ku Au v htau hKu hAu
    refine ⟨?_, ?_, ?_⟩
    · unfold cellDrift2
      have hden : 0 < Ku ^ 2 + v ^ 2 + Au ^ 2 := by nlinarith [sq_nonneg v]
      have hfrac : 0 < Au ^ 2 / (Ku ^ 2 + v ^ 2 + Au ^ 2) := div_pos (sq_pos_of_pos hAu) hden
      exact div_pos (by linarith) htau
    · unfold cellDrift2
      have hden : 0 < Ku ^ 2 + v ^ 2 + (1 + Au) ^ 2 := by nlinarith [sq_nonneg v]
      have hfrac_lt : (1 + Au) ^ 2 / (Ku ^ 2 + v ^ 2 + (1 + Au) ^ 2) < 1 :=
        (div_lt_one hden).mpr (by nlinarith [sq_nonneg v])
      exact div_neg_of_neg_of_pos (by linarith) htau
    · intro u hu0 hzero
      unfold cellDrift2 at hzero
      have htaune : tau ≠ 0 := ne_of_gt htau
      have hnum : u ^ 2 / (Ku ^ 2 + v ^ 2 + u ^ 2) - u + Au = 0 :=
        (div_eq_zero_iff.mp hzero).resolve_right htaune
      have hden : 0 < Ku ^ 2 + v ^ 2 + u ^ 2 := by nlinarith [sq_nonneg v, sq_nonneg u]
      have hfrac_lt1 : u ^ 2 / (Ku ^ 2 + v ^ 2 + u ^ 2) < 1 :=
        (div_lt_one hden).mpr (by nlinarith [sq_nonneg v])
      have hfrac_nonneg : 0 ≤ u ^ 2 / (Ku ^ 2 + v ^ 2 + u ^ 2) :=
        div_nonneg (sq_nonneg u) (le_of_lt hden)
      have hu_ge : Au ≤ u := by linarith
      have hu_pos : 0 < u := by linarith
      have hfrac_pos : 0 < u ^ 2 / (Ku ^ 2 + v ^ 2 + u ^ 2) :=
        div_pos (sq_pos_of_pos hu_pos) hden
      exact ⟨by linarith, by linarith⟩
  · unfold cellDrift2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

private lemma modelIIA_eq_simplified {u1 u2 Kv beta : ℝ}
    (hu2 : 0 < u2) (hlt : u2 < u1) (hKv : 0 < Kv) (hbeta : 0 < beta) :
    modelIIA u1 u2 Kv beta =
      ((u2 / Kv) ^ beta + (u2 / u1) ^ beta) / (1 - (u2 / u1) ^ beta) := by
  have hu1 : 0 < u1 := lt_trans hu2 hlt
  have hp1 : 0 < u1 ^ beta := Real.rpow_pos_of_pos hu1 beta
  have hp2 : 0 < u2 ^ beta := Real.rpow_pos_of_pos hu2 beta
  have hKp : 0 < Kv ^ beta := Real.rpow_pos_of_pos hKv beta
  have hd1 : Kv ^ beta + u1 ^ beta ≠ 0 := ne_of_gt (by linarith)
  have hd2 : Kv ^ beta + u2 ^ beta ≠ 0 := ne_of_gt (by linarith)
  have hp1_ne : u1 ^ beta ≠ 0 := ne_of_gt hp1
  have hKp_ne : Kv ^ beta ≠ 0 := ne_of_gt hKp
  have hpow_lt : u2 ^ beta < u1 ^ beta := Real.rpow_lt_rpow (le_of_lt hu2) hlt hbeta
  have hsub_ne : u1 ^ beta - u2 ^ beta ≠ 0 := ne_of_gt (by linarith)
  have hdiff_eq :
      hillFrac u1 Kv beta - hillFrac u2 Kv beta =
        Kv ^ beta * (u1 ^ beta - u2 ^ beta) / ((Kv ^ beta + u1 ^ beta) * (Kv ^ beta + u2 ^ beta)) := by
    unfold hillFrac
    field_simp [hd1, hd2]
    ring
  unfold modelIIA
  rw [hdiff_eq]
  unfold hillFrac
  rw [Real.div_rpow (le_of_lt hu2) (le_of_lt hKv), Real.div_rpow (le_of_lt hu2) (le_of_lt hu1)]
  have h1m_ne : 1 - u2 ^ beta / u1 ^ beta ≠ 0 := by
    have hlt1 : u2 ^ beta / u1 ^ beta < 1 := (div_lt_one hp1).mpr hpow_lt
    linarith
  field_simp [hd1, hd2, hp1_ne, hKp_ne, hsub_ne, h1m_ne]
  ring

theorem solution_model_ii_size_regulation :
    TargetModelIISizeRegulation := by
  constructor
  · intro c2 u1 u2 Kv beta N N1 v hc2 hu2 hlt hKv hbeta hv
    have hh_lt : hillFrac u2 Kv beta < hillFrac u1 Kv beta :=
      hillFrac_lt_hillFrac hu2 hlt hKv hbeta
    have hdiff_pos : 0 < hillFrac u1 Kv beta - hillFrac u2 Kv beta := by linarith
    have hdiff_ne : hillFrac u1 Kv beta - hillFrac u2 Kv beta ≠ 0 := ne_of_gt hdiff_pos
    have hh2_pos : 0 < hillFrac u2 Kv beta := by
      unfold hillFrac
      exact div_pos (Real.rpow_pos_of_pos hu2 beta)
        (by linarith [Real.rpow_pos_of_pos hKv beta, Real.rpow_pos_of_pos hu2 beta])
    have hc2ne : c2 ≠ 0 := ne_of_gt hc2
    refine ⟨?_, ?_, ?_, modelIIA_eq_simplified hu2 hlt hKv hbeta⟩
    · unfold modelIIA
      exact div_pos hh2_pos hdiff_pos
    · unfold modelIIB
      exact div_pos hv (mul_pos hc2 hdiff_pos)
    · unfold modelIISignal modelIIA modelIIB
      constructor
      · intro h
        have hlin : c2 * (hillFrac u1 Kv beta - hillFrac u2 Kv beta) * N1 =
            v - c2 * hillFrac u2 Kv beta * N := by linarith
        field_simp [hc2ne, hdiff_ne]
        linarith
      · intro h
        rw [h]
        field_simp [hc2ne, hdiff_ne]
        ring
  · intro u1 u2 Kv b1 b2 hu2 hlt1 hltK hb1 hb12
    have hu1 : 0 < u1 := lt_trans hu2 hlt1
    have hKv : 0 < Kv := lt_trans hu2 hltK
    have hb2 : 0 < b2 := lt_trans hb1 hb12
    rw [modelIIA_eq_simplified hu2 hlt1 hKv hb2, modelIIA_eq_simplified hu2 hlt1 hKv hb1]
    have hr1_pos : 0 < u2 / u1 := div_pos hu2 hu1
    have hr1_lt1 : u2 / u1 < 1 := (div_lt_one hu1).mpr hlt1
    have hrK_pos : 0 < u2 / Kv := div_pos hu2 hKv
    have hrK_lt1 : u2 / Kv < 1 := (div_lt_one hKv).mpr hltK
    have hdec1 : (u2 / u1) ^ b2 < (u2 / u1) ^ b1 := Real.rpow_lt_rpow_of_exponent_gt hr1_pos hr1_lt1 hb12
    have hdecK : (u2 / Kv) ^ b2 < (u2 / Kv) ^ b1 := Real.rpow_lt_rpow_of_exponent_gt hrK_pos hrK_lt1 hb12
    have hpow1_lt1 : (u2 / u1) ^ b1 < 1 := Real.rpow_lt_one (le_of_lt hr1_pos) hr1_lt1 hb1
    have hpow2_lt1 : (u2 / u1) ^ b2 < 1 := lt_trans hdec1 hpow1_lt1
    have hd1 : 0 < 1 - (u2 / u1) ^ b1 := by linarith
    have hd2 : 0 < 1 - (u2 / u1) ^ b2 := by linarith
    have hnum2_pos : 0 < (u2 / Kv) ^ b2 + (u2 / u1) ^ b2 :=
      add_pos (Real.rpow_pos_of_pos hrK_pos b2) (Real.rpow_pos_of_pos hr1_pos b2)
    rw [div_lt_div_iff₀ hd2 hd1]
    nlinarith

theorem solution_model_iii_proportion_regulation :
    TargetModelIIIProportionRegulation := by
  refine ⟨?_, ?_, ?_⟩
  · intro cv1 cv2 u1 u2 Kv beta N N1 v hcv1 hcv2 hu2 hlt hKv hbeta hN hv hne0
    have hu1 : 0 < u1 := lt_trans hu2 hlt
    have hp1 : 0 < u1 ^ beta := Real.rpow_pos_of_pos hu1 beta
    have hp2 : 0 < u2 ^ beta := Real.rpow_pos_of_pos hu2 beta
    have hKp : 0 < Kv ^ beta := Real.rpow_pos_of_pos hKv beta
    have hpow_lt : u2 ^ beta < u1 ^ beta := Real.rpow_lt_rpow (le_of_lt hu2) hlt hbeta
    have hd1_pos : 0 < Kv ^ beta + u1 ^ beta := by linarith
    have hd2_pos : 0 < Kv ^ beta + u2 ^ beta := by linarith
    have hd1_ne : Kv ^ beta + u1 ^ beta ≠ 0 := ne_of_gt hd1_pos
    have hd2_ne : Kv ^ beta + u2 ^ beta ≠ 0 := ne_of_gt hd2_pos
    have hN_ne : N ≠ 0 := ne_of_gt hN
    have hh_lt : hillFrac u2 Kv beta < hillFrac u1 Kv beta :=
      hillFrac_lt_hillFrac hu2 hlt hKv hbeta
    have hinv_diff : 0 < (Kv ^ beta + u2 ^ beta)⁻¹ - (Kv ^ beta + u1 ^ beta)⁻¹ := by
      have : (Kv ^ beta + u1 ^ beta)⁻¹ < (Kv ^ beta + u2 ^ beta)⁻¹ :=
        inv_strictAnti₀ hd2_pos (by linarith)
      linarith
    have hD_pos :
        0 < cv1 * (hillFrac u1 Kv beta - hillFrac u2 Kv beta) +
          cv2 * Kv ^ beta * v * ((Kv ^ beta + u2 ^ beta)⁻¹ - (Kv ^ beta + u1 ^ beta)⁻¹) := by
      have ht1 : 0 < cv1 * (hillFrac u1 Kv beta - hillFrac u2 Kv beta) := mul_pos hcv1 (by linarith)
      have ht2 : 0 < cv2 * Kv ^ beta * v * ((Kv ^ beta + u2 ^ beta)⁻¹ - (Kv ^ beta + u1 ^ beta)⁻¹) :=
        mul_pos (mul_pos (mul_pos hcv2 hKp) hv) hinv_diff
      linarith
    have hD_ne :
        cv1 * (hillFrac u1 Kv beta - hillFrac u2 Kv beta) +
          cv2 * Kv ^ beta * v * ((Kv ^ beta + u2 ^ beta)⁻¹ - (Kv ^ beta + u1 ^ beta)⁻¹) ≠ 0 :=
      ne_of_gt hD_pos
    -- Exact algebraic simplification of D = (cv1 + cv2 * v) * Kv^beta * (u1^beta - u2^beta) / (d1 * d2)
    have hD_simp :
        cv1 * (hillFrac u1 Kv beta - hillFrac u2 Kv beta) +
          cv2 * Kv ^ beta * v * ((Kv ^ beta + u2 ^ beta)⁻¹ - (Kv ^ beta + u1 ^ beta)⁻¹) =
        (cv1 + cv2 * v) * Kv ^ beta * (u1 ^ beta - u2 ^ beta) / ((Kv ^ beta + u1 ^ beta) * (Kv ^ beta + u2 ^ beta)) := by
      unfold hillFrac
      field_simp [hd1_ne, hd2_ne]
      ring
    -- Exact algebraic simplification of modelIIIA
    have hA_simp :
        modelIIIA cv1 cv2 u1 u2 Kv beta v =
          (cv2 * Kv ^ beta * v - cv1 * u2 ^ beta) * (Kv ^ beta + u1 ^ beta) /
            ((cv1 + cv2 * v) * Kv ^ beta * (u1 ^ beta - u2 ^ beta)) := by
      unfold modelIIIA
      have hnum_ne : (cv1 + cv2 * v) * Kv ^ beta * (u1 ^ beta - u2 ^ beta) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ne_of_gt (by nlinarith)) (ne_of_gt hKp)) (ne_of_gt (by linarith))
      have hinner :
          1 + ((cv1 * u1 ^ beta - cv2 * Kv ^ beta * v) / (cv2 * Kv ^ beta * v - cv1 * u2 ^ beta)) *
            ((Kv ^ beta + u2 ^ beta) / (Kv ^ beta + u1 ^ beta)) =
          ((cv1 + cv2 * v) * Kv ^ beta * (u1 ^ beta - u2 ^ beta)) /
            ((cv2 * Kv ^ beta * v - cv1 * u2 ^ beta) * (Kv ^ beta + u1 ^ beta)) := by
        field_simp [hne0, hd1_ne]
        ring
      rw [hinner, inv_div]
    constructor
    · unfold modelIIIB
      exact div_pos hv hD_pos
    · unfold modelIIIDrift modelIIIB
      rw [hD_simp, hA_simp]
      unfold hillFrac
      have hprod_ne : (cv1 + cv2 * v) * Kv ^ beta * (u1 ^ beta - u2 ^ beta) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (ne_of_gt (by nlinarith)) (ne_of_gt hKp)) (ne_of_gt (by linarith))
      have hsub_ne : u1 ^ beta - u2 ^ beta ≠ 0 := ne_of_gt (by linarith)
      constructor
      · intro hdrift
        have hmul :
            ((cv1 + cv2 * v) * Kv ^ beta * (u1 ^ beta - u2 ^ beta)) * N1 =
              N * ((cv2 * Kv ^ beta * v - cv1 * u2 ^ beta) * (Kv ^ beta + u1 ^ beta)) +
                v * ((Kv ^ beta + u1 ^ beta) * (Kv ^ beta + u2 ^ beta)) := by
          field_simp [hd1_ne, hd2_ne] at hdrift
          nlinarith
        field_simp [hN_ne, hprod_ne, hd1_ne, hd2_ne, hsub_ne]
        nlinarith
      · intro hrat
        have hN1 :
            ((cv1 + cv2 * v) * Kv ^ beta * (u1 ^ beta - u2 ^ beta)) * N1 =
              N * ((cv2 * Kv ^ beta * v - cv1 * u2 ^ beta) * (Kv ^ beta + u1 ^ beta)) +
                v * ((Kv ^ beta + u1 ^ beta) * (Kv ^ beta + u2 ^ beta)) := by
          field_simp [hN_ne, hprod_ne, hd1_ne, hd2_ne, hsub_ne] at hrat
          nlinarith
        field_simp [hd1_ne, hd2_ne]
        nlinarith
  · intro cv1 cv2 u1 u2 Kv beta v hcv1 hcv2 hu2 hlt hKv hbeta hv ⟨hlo, hhi⟩
    have hu1 : 0 < u1 := lt_trans hu2 hlt
    have hp1 : 0 < u1 ^ beta := Real.rpow_pos_of_pos hu1 beta
    have hp2 : 0 < u2 ^ beta := Real.rpow_pos_of_pos hu2 beta
    have hKp : 0 < Kv ^ beta := Real.rpow_pos_of_pos hKv beta
    have hc2K : 0 < cv2 * Kv ^ beta := mul_pos hcv2 hKp
    have hnum_pos : 0 < cv1 * u1 ^ beta - cv2 * Kv ^ beta * v := by
      have h1 : v * (cv2 * Kv ^ beta) < cv1 * u1 ^ beta := by
        have := (div_lt_div_iff₀ hp1 hc2K).mp hlo
        linarith
      linarith
    have hden_pos : 0 < cv2 * Kv ^ beta * v - cv1 * u2 ^ beta := by
      have h1 : cv1 * u2 ^ beta < v * (cv2 * Kv ^ beta) := by
        have := (div_lt_div_iff₀ hc2K hp2).mp hhi
        linarith
      linarith
    have hterm_pos :
        0 < ((cv1 * u1 ^ beta - cv2 * Kv ^ beta * v) / (cv2 * Kv ^ beta * v - cv1 * u2 ^ beta)) *
          ((Kv ^ beta + u2 ^ beta) / (Kv ^ beta + u1 ^ beta)) :=
      mul_pos (div_pos hnum_pos hden_pos) (div_pos (by linarith) (by linarith))
    unfold modelIIIA
    constructor
    · exact inv_pos.mpr (by linarith)
    · exact (inv_lt_one_iff₀).mpr (Or.inr (by linarith))
  · intro cv1 cv2 v1 v2 hcv1 hcv2 hv1 hv12
    have hrat : 0 < cv1 / cv2 := div_pos hcv1 hcv2
    have hv2 : 0 < v2 := lt_trans hv1 hv12
    unfold modelIIIAInf
    refine ⟨div_pos hv1 (by linarith), ?_, (div_lt_one (by linarith)).mpr (by linarith)⟩
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem solution_fk_medium_convex_combination :
    TargetFKMediumConvexCombination := by
  intro Denv D V S xbar N hDenv hD hV hN
  have hD_ne : D ≠ 0 := ne_of_gt hD
  have hV_ne : V ≠ 0 := ne_of_gt hV
  have hN_ne : N ≠ 0 := ne_of_gt hN
  have hDenv_ne : Denv ≠ 0 := ne_of_gt hDenv
  have halpha_pos : 0 < (V * Denv / D) * (1 / N) := by positivity
  have hden_pos : 0 < 1 + (V * Denv / D) * (1 / N) := by linarith
  have hden_ne : 1 + (V * Denv / D) * (1 / N) ≠ 0 := ne_of_gt hden_pos
  have hcoeff_pos : 0 < Denv + (D / V) * N := by positivity
  have hcoeff_ne : Denv + (D / V) * N ≠ 0 := ne_of_gt hcoeff_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    unfold fkMediumNutrient
    constructor
    · intro h
      field_simp [hD_ne, hV_ne, hN_ne] at h ⊢
      have hfac : (D * N + V * Denv) * X = D * N * xbar + V * Denv * S := by nlinarith
      have hDN_pos : 0 < D * N + V * Denv := by positivity
      have hDN_ne : D * N + V * Denv ≠ 0 := ne_of_gt hDN_pos
      have hgoal : X * (D * N + V * Denv) = xbar * (D * N) + V * Denv * S := by linarith
      nlinarith
    · intro h
      rw [h]
      field_simp [hD_ne, hV_ne, hN_ne, hden_ne]
      ring
  · unfold fkMediumNutrient
    rw [le_div_iff₀ hden_pos]
    have h1 : min xbar S ≤ xbar := min_le_left _ _
    have h2 : min xbar S ≤ S := min_le_right _ _
    have hmul : (V * Denv / D) * (S / N) = ((V * Denv / D) * (1 / N)) * S := by ring
    rw [hmul]
    nlinarith
  · unfold fkMediumNutrient
    rw [div_le_iff₀ hden_pos]
    have h1 : xbar ≤ max xbar S := le_max_left _ _
    have h2 : S ≤ max xbar S := le_max_right _ _
    have hmul : (V * Denv / D) * (S / N) = ((V * Denv / D) * (1 / N)) * S := by ring
    rw [hmul]
    nlinarith
  · unfold fkMediumNutrient
    have hdiff :
        (xbar + (V * Denv / D) * (S / N)) / (1 + (V * Denv / D) * (1 / N)) - xbar =
          (S - xbar) / (1 + (D / (V * Denv)) * N) := by
      have hden2_pos : 0 < 1 + (D / (V * Denv)) * N := by positivity
      have hden2_ne : 1 + (D / (V * Denv)) * N ≠ 0 := ne_of_gt hden2_pos
      field_simp [hD_ne, hV_ne, hN_ne, hDenv_ne, hden_ne, hden2_ne]
      ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < 1 + (D / (V * Denv)) * N)]

end BioProblems.Proofs.RegulativeDifferentiationBifurcation
