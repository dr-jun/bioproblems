import BioProblems.Statements.AlzheimerHomeostasisRNNStability

/-!
# Verified Proofs: Firing Rate Homeostasis & Linear Stability in Alzheimer's RNNs

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.AlzheimerHomeostasisRNNStability` for Bachmann, Tetzlaff,
Duarte, and Morrison (2020), *PLoS Computational Biology* (`PMC7505475`).
-/

namespace BioProblems.Proofs.AlzheimerHomeostasisRNNStability

open BioProblems.Statements.AlzheimerHomeostasisRNNStability

private lemma zDot_exponent_eq (eta_lh eps_lh ca : ℝ) (h : eta_lh < eps_lh) :
    ((ca - (eta_lh + eps_lh) / 2) / ((eps_lh - eta_lh) / (2 * Real.sqrt (Real.log 2)))) ^ 2 =
      ((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 * Real.log 2 := by
  have hdiff : eps_lh - eta_lh ≠ 0 := ne_of_gt (sub_pos.mpr h)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq : Real.sqrt (Real.log 2) ^ 2 = Real.log 2 := Real.sq_sqrt (le_of_lt hlog2_pos)
  have hsq_ne : Real.sqrt (Real.log 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlog2_pos)
  field_simp [hdiff, hsq_ne]
  rw [hsq]

theorem solution_structural_plasticity_homeostasis :
    TargetStructuralPlasticityHomeostasis := by
  intro kappa eta_lh eps_lh ca hkappa hlt
  have hdiff_pos : 0 < eps_lh - eta_lh := sub_pos.mpr hlt
  have hdiff_ne : eps_lh - eta_lh ≠ 0 := ne_of_gt hdiff_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_eq := zDot_exponent_eq eta_lh eps_lh ca hlt
  set u := ((ca - (eta_lh + eps_lh) / 2) /
    ((eps_lh - eta_lh) / (2 * Real.sqrt (Real.log 2)))) ^ 2 with hu_def
  have hz : zDot kappa eta_lh eps_lh ca = kappa * (2 * Real.exp (-u) - 1) := by
    unfold zDot; rfl
  have hfactor : (2 * ca - (eta_lh + eps_lh)) ^ 2 - (eps_lh - eta_lh) ^ 2 =
      4 * (ca - eta_lh) * (ca - eps_lh) := by ring
  have hu_eq : u = ((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 * Real.log 2 := hexp_eq
  have h2exp : (2 : ℝ) * Real.exp (-u) = Real.exp (Real.log 2 - u) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, ← Real.exp_neg]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hz, mul_eq_zero]
    constructor
    · intro h0
      have h1 : 2 * Real.exp (-u) - 1 = 0 := h0.resolve_left (ne_of_gt hkappa)
      have h2 : Real.exp (Real.log 2 - u) = 1 := by linarith [h2exp]
      have h3 : Real.log 2 - u = 0 := Real.exp_injective (by simpa [Real.exp_zero] using h2)
      have h4 : ((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 = 1 := by
        have : (((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 - 1) * Real.log 2 = 0 := by
          linarith [hu_eq]
        have := (mul_eq_zero.mp this).resolve_right (ne_of_gt hlog2_pos)
        linarith
      have h5 : (2 * ca - (eta_lh + eps_lh)) ^ 2 = (eps_lh - eta_lh) ^ 2 := by
        rw [div_pow] at h4
        exact (div_eq_one_iff_eq (pow_ne_zero 2 hdiff_ne)).mp h4
      have h6 : (ca - eta_lh) * (ca - eps_lh) = 0 := by linarith [hfactor]
      rcases mul_eq_zero.mp h6 with hL | hR
      · left; linarith
      · right; linarith
    · intro hca
      right
      have hsq1 : ((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 = 1 := by
        rcases hca with rfl | rfl
        · field_simp [hdiff_ne]; ring
        · field_simp [hdiff_ne]; ring
      have hu_val : u = Real.log 2 := by rw [hu_eq, hsq1, one_mul]
      rw [h2exp, hu_val, sub_self, Real.exp_zero]; ring
  · rw [hz, mul_pos_iff_of_pos_left hkappa]
    constructor
    · intro hpos
      have hgt1 : 1 < Real.exp (Real.log 2 - u) := by linarith [h2exp]
      have hsub_pos : 0 < Real.log 2 - u := by
        by_contra hle
        push Not at hle
        have := Real.exp_le_one_iff.mpr hle
        linarith
      have hlt1 : ((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 < 1 := by
        have : (1 - ((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2) * Real.log 2 > 0 := by
          linarith [hu_eq]
        have := pos_of_mul_pos_left this (le_of_lt hlog2_pos)
        linarith
      have hsq_lt : (2 * ca - (eta_lh + eps_lh)) ^ 2 < (eps_lh - eta_lh) ^ 2 := by
        rw [div_pow] at hlt1
        exact (div_lt_one (sq_pos_of_pos hdiff_pos)).mp hlt1
      have hprod_neg : (ca - eta_lh) * (ca - eps_lh) < 0 := by linarith [hfactor]
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      have hprod_neg : (ca - eta_lh) * (ca - eps_lh) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have hsq_lt : (2 * ca - (eta_lh + eps_lh)) ^ 2 < (eps_lh - eta_lh) ^ 2 := by linarith [hfactor]
      have hlt1 : ((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 < 1 := by
        rw [div_pow]
        exact (div_lt_one (sq_pos_of_pos hdiff_pos)).mpr hsq_lt
      have hsub_pos : 0 < Real.log 2 - u := by
        rw [hu_eq]
        have : 0 < (1 - ((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2) * Real.log 2 :=
          mul_pos (by linarith) hlog2_pos
        linarith
      have hgt1 : 1 < Real.exp (Real.log 2 - u) := Real.one_lt_exp_iff.mpr hsub_pos
      linarith [h2exp]
  · rw [hz, mul_neg_iff]
    constructor
    · intro hneg
      have hlt0 : 2 * Real.exp (-u) - 1 < 0 := by
        rcases hneg with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · linarith
      have hlt1 : Real.exp (Real.log 2 - u) < 1 := by linarith [h2exp]
      have hsub_neg : Real.log 2 - u < 0 := Real.exp_lt_one_iff.mp hlt1
      have hgt1 : 1 < ((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 := by
        have : (((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 - 1) * Real.log 2 > 0 := by
          linarith [hu_eq]
        have := pos_of_mul_pos_left this (le_of_lt hlog2_pos)
        linarith
      have hsq_gt : (eps_lh - eta_lh) ^ 2 < (2 * ca - (eta_lh + eps_lh)) ^ 2 := by
        rw [div_pow] at hgt1
        exact (one_lt_div (sq_pos_of_pos hdiff_pos)).mp hgt1
      have hprod_pos : 0 < (ca - eta_lh) * (ca - eps_lh) := by linarith [hfactor]
      rcases mul_pos_iff.mp hprod_pos with ⟨_, hR⟩ | ⟨hL, _⟩
      · right; linarith
      · left; linarith
    · intro hca
      left
      refine ⟨hkappa, ?_⟩
      have hprod_pos : 0 < (ca - eta_lh) * (ca - eps_lh) := by
        rcases hca with hL | hR
        · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        · exact mul_pos (by linarith) (by linarith)
      have hsq_gt : (eps_lh - eta_lh) ^ 2 < (2 * ca - (eta_lh + eps_lh)) ^ 2 := by linarith [hfactor]
      have hgt1 : 1 < ((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 := by
        rw [div_pow]
        exact (one_lt_div (sq_pos_of_pos hdiff_pos)).mpr hsq_gt
      have hsub_neg : Real.log 2 - u < 0 := by
        rw [hu_eq]
        have : 0 < (((2 * ca - (eta_lh + eps_lh)) / (eps_lh - eta_lh)) ^ 2 - 1) * Real.log 2 :=
          mul_pos (by linarith) hlog2_pos
        linarith
      have hlt1 : Real.exp (Real.log 2 - u) < 1 := Real.exp_lt_one_iff.mpr hsub_neg
      linarith [h2exp]
  · unfold zDot
    simp only [sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, Real.exp_zero]
    ring
  · intro hne
    rw [hz]
    have hnum_ne : 2 * ca - (eta_lh + eps_lh) ≠ 0 := by
      intro h0; apply hne; linarith
    have hu_pos : 0 < u := by
      rw [hu_eq]
      exact mul_pos (sq_pos_of_ne_zero (div_ne_zero hnum_ne hdiff_ne)) hlog2_pos
    have hexp_lt : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith

theorem solution_spectral_radius_and_homeostatic_amplification :
    TargetSpectralRadiusAndHomeostaticAmplification := by
  intro N_E N_I K_EE K_EI K_IE K_II J_EE J_EI J_IE J_II nu tau_m eta sigX2
    hNE hNI hKEE hKEI hKIE hKII hJEE hJEI hJIE hJII hnu htaum heta hsigX2
  have hN_pos : 0 < N_E + N_I := by linarith
  have hN_ne : N_E + N_I ≠ 0 := ne_of_gt hN_pos
  have hnutau_pos : 0 < nu * tau_m := mul_pos hnu htaum
  have hnutau_ne : nu * tau_m ≠ 0 := ne_of_gt hnutau_pos
  have hE_sum_pos : 0 < K_EE * J_EE ^ 2 + K_EI * J_EI ^ 2 :=
    add_pos (mul_pos hKEE (sq_pos_of_ne_zero hJEE)) (mul_pos hKEI (sq_pos_of_ne_zero hJEI))
  have hI_sum_pos : 0 < K_IE * J_IE ^ 2 + K_II * J_II ^ 2 :=
    add_pos (mul_pos hKIE (sq_pos_of_ne_zero hJIE)) (mul_pos hKII (sq_pos_of_ne_zero hJII))
  have hsE_pos : 0 < sigRecE2 K_EE K_EI J_EE J_EI nu tau_m := by
    unfold sigRecE2; exact mul_pos (mul_pos hE_sum_pos hnu) htaum
  have hsI_pos : 0 < sigRecI2 K_IE K_II J_IE J_II nu tau_m := by
    unfold sigRecI2; exact mul_pos (mul_pos hI_sum_pos hnu) htaum
  have hsE_tot_pos : 0 < sigRecE2 K_EE K_EI J_EE J_EI nu tau_m + sigX2 := by linarith
  have hsI_tot_pos : 0 < sigRecI2 K_IE K_II J_IE J_II nu tau_m + sigX2 := by linarith
  have hdecomp :
      rhoSqExact N_E N_I K_EE K_EI K_IE K_II J_EE J_EI J_IE J_II nu tau_m eta sigX2 =
      (eta ^ 2 / (nu * tau_m)) *
        ((N_E / (N_E + N_I)) * (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m /
            (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m + sigX2)) +
         (N_I / (N_E + N_I)) * (sigRecI2 K_IE K_II J_IE J_II nu tau_m /
            (sigRecI2 K_IE K_II J_IE J_II nu tau_m + sigX2))) := by
    unfold rhoSqExact sigRecE2 sigRecI2
    have h1 : (K_EE * J_EE ^ 2 + K_EI * J_EI ^ 2) * nu * tau_m + sigX2 ≠ 0 := ne_of_gt hsE_tot_pos
    have h2 : (K_IE * J_IE ^ 2 + K_II * J_II ^ 2) * nu * tau_m + sigX2 ≠ 0 := ne_of_gt hsI_tot_pos
    field_simp [hN_ne, hnutau_ne, h1, h2]
  have hbound_pos : 0 < eta ^ 2 / (nu * tau_m) := div_pos (sq_pos_of_pos heta) hnutau_pos
  have hfracE_le : sigRecE2 K_EE K_EI J_EE J_EI nu tau_m /
      (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m + sigX2) ≤ 1 :=
    (div_le_one hsE_tot_pos).mpr (by linarith)
  have hfracI_le : sigRecI2 K_IE K_II J_IE J_II nu tau_m /
      (sigRecI2 K_IE K_II J_IE J_II nu tau_m + sigX2) ≤ 1 :=
    (div_le_one hsI_tot_pos).mpr (by linarith)
  have hweights : N_E / (N_E + N_I) + N_I / (N_E + N_I) = 1 := by
    field_simp [hN_ne]
  refine ⟨hdecomp, ?_, ?_, ?_⟩
  · rw [hdecomp]
    have havg : (N_E / (N_E + N_I)) * (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m /
          (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m + sigX2)) +
        (N_I / (N_E + N_I)) * (sigRecI2 K_IE K_II J_IE J_II nu tau_m /
          (sigRecI2 K_IE K_II J_IE J_II nu tau_m + sigX2)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hfracE_le (le_of_lt (div_pos hNE hN_pos))
      have h2 := mul_le_mul_of_nonneg_left hfracI_le (le_of_lt (div_pos hNI hN_pos))
      linarith
    nlinarith
  · constructor
    · intro heq
      rw [hdecomp] at heq
      have havg1 : (N_E / (N_E + N_I)) * (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m /
            (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m + sigX2)) +
          (N_I / (N_E + N_I)) * (sigRecI2 K_IE K_II J_IE J_II nu tau_m /
            (sigRecI2 K_IE K_II J_IE J_II nu tau_m + sigX2)) = 1 := by
        have hmul : (eta ^ 2 / (nu * tau_m)) *
            (((N_E / (N_E + N_I)) * (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m /
              (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m + sigX2)) +
              (N_I / (N_E + N_I)) * (sigRecI2 K_IE K_II J_IE J_II nu tau_m /
              (sigRecI2 K_IE K_II J_IE J_II nu tau_m + sigX2))) - 1) = 0 := by linarith
        have := (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hbound_pos)
        linarith
      by_contra hne0
      have hsig_pos : 0 < sigX2 := lt_of_le_of_ne hsigX2 (Ne.symm hne0)
      have hfracE_lt : sigRecE2 K_EE K_EI J_EE J_EI nu tau_m /
          (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m + sigX2) < 1 :=
        (div_lt_one hsE_tot_pos).mpr (by linarith)
      have h1 := mul_lt_mul_of_pos_left hfracE_lt (div_pos hNE hN_pos)
      have h2 := mul_le_mul_of_nonneg_left hfracI_le (le_of_lt (div_pos hNI hN_pos))
      linarith
    · intro h0
      rw [hdecomp, h0, add_zero, add_zero, div_self (ne_of_gt hsE_pos), div_self (ne_of_gt hsI_pos)]
      nlinarith [hweights]
  · intro s hs0 hs1
    have hs_ne : s ≠ 0 := ne_of_gt hs0
    have htsca : s * K_EE * (J_EE / s) = K_EE * J_EE := by field_simp [hs_ne]
    have hvar : s * K_EE * (J_EE / s) ^ 2 = 1 / s * (K_EE * J_EE ^ 2) := by
      field_simp [hs_ne]
    have hvar_gt : K_EE * J_EE ^ 2 < s * K_EE * (J_EE / s) ^ 2 := by
      rw [hvar]
      have h1s : 1 < 1 / s := (one_lt_div hs0).mpr hs1
      have hkj : 0 < K_EE * J_EE ^ 2 := mul_pos hKEE (sq_pos_of_ne_zero hJEE)
      nlinarith
    refine ⟨htsca, hvar, hvar_gt, ?_⟩
    intro hsig_pos
    have hsE'_gt : sigRecE2 K_EE K_EI J_EE J_EI nu tau_m <
        sigRecE2 (s * K_EE) K_EI (J_EE / s) J_EI nu tau_m := by
      unfold sigRecE2
      have hadd : K_EE * J_EE ^ 2 + K_EI * J_EI ^ 2 <
          s * K_EE * (J_EE / s) ^ 2 + K_EI * J_EI ^ 2 := by linarith
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hadd hnu) htaum
    have hsE'_tot_pos : 0 < sigRecE2 (s * K_EE) K_EI (J_EE / s) J_EI nu tau_m + sigX2 := by
      linarith
    have hdecomp' :
        rhoSqExact N_E N_I (s * K_EE) K_EI K_IE K_II (J_EE / s) J_EI J_IE J_II nu tau_m eta sigX2 =
        (eta ^ 2 / (nu * tau_m)) *
          ((N_E / (N_E + N_I)) * (sigRecE2 (s * K_EE) K_EI (J_EE / s) J_EI nu tau_m /
              (sigRecE2 (s * K_EE) K_EI (J_EE / s) J_EI nu tau_m + sigX2)) +
           (N_I / (N_E + N_I)) * (sigRecI2 K_IE K_II J_IE J_II nu tau_m /
              (sigRecI2 K_IE K_II J_IE J_II nu tau_m + sigX2))) := by
      unfold rhoSqExact sigRecE2 sigRecI2
      have h1 : (s * K_EE * (J_EE / s) ^ 2 + K_EI * J_EI ^ 2) * nu * tau_m + sigX2 ≠ 0 :=
        ne_of_gt hsE'_tot_pos
      have h2 : (K_IE * J_IE ^ 2 + K_II * J_II ^ 2) * nu * tau_m + sigX2 ≠ 0 := ne_of_gt hsI_tot_pos
      field_simp [hN_ne, hnutau_ne, h1, h2]
    rw [hdecomp, hdecomp']
    have hfrac_lt :
        sigRecE2 K_EE K_EI J_EE J_EI nu tau_m /
          (sigRecE2 K_EE K_EI J_EE J_EI nu tau_m + sigX2) <
        sigRecE2 (s * K_EE) K_EI (J_EE / s) J_EI nu tau_m /
          (sigRecE2 (s * K_EE) K_EI (J_EE / s) J_EI nu tau_m + sigX2) := by
      rw [div_lt_div_iff₀ hsE_tot_pos hsE'_tot_pos]
      nlinarith
    have h1 := mul_lt_mul_of_pos_left hfrac_lt (div_pos hNE hN_pos)
    exact mul_lt_mul_of_pos_left (by linarith) hbound_pos

theorem solution_published_variance_denominator_audit :
    TargetPublishedVarianceDenominatorAudit := by
  refine ⟨?_, ?_⟩
  · intro N_E N_I K_EE K_EI K_IE K_II w_EE w_EI w_IE w_II hNE hNI
    have hNE_ne : N_E ≠ 0 := ne_of_gt hNE
    have hNI_ne : N_I ≠ 0 := ne_of_gt hNI
    have hN_ne : N_E + N_I ≠ 0 := ne_of_gt (by linarith)
    constructor
    · unfold vE_corr vI_formula rhoSqEq15
      field_simp [hNE_ne, hNI_ne, hN_ne]
      ring
    · unfold vE_printed vI_formula rhoSqEq15
      field_simp [hNE_ne, hNI_ne, hN_ne]
      ring
  · intro K_EE K_EI K_IE K_II w_EE w_EI w_IE w_II hKIE hwIE
    constructor
    · unfold vE_printed vI_formula rhoSqEq15
      ring
    · exact mul_pos (mul_pos (by norm_num) hKIE) (sq_pos_of_ne_zero hwIE)

end BioProblems.Proofs.AlzheimerHomeostasisRNNStability
