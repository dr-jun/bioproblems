import BioProblems.Statements.AngiogenesisChemoResistance

/-!
# Verified Proofs for Angiogenesis & Chemotherapy Resistance (Bodzioch et al. 2021)

Machine-checked Lean 4 proofs for Bodzioch, Bajger & Foryś (2021),
*J. Cancer Res. Clin. Oncol.*:
1. Positive invariance & global sub-exponential growth bound (`solution_positive_invariance_and_global_bound`).
2. Corrected unique positive equilibrium & chemotherapy selection monotonicity
   (`solution_corrected_unique_positive_equilibrium`).
3. Corrected Jacobian & unconditional Routh–Hurwitz local asymptotic stability
   (`solution_unconditional_routh_hurwitz_stability`).
-/

namespace BioProblems.Proofs.AngiogenesisChemoResistance

open BioProblems.Statements.AngiogenesisChemoResistance

private lemma neg_log_le_inv_sub_one {x : ℝ} (hx : 0 < x) :
    -Real.log x ≤ 1 / x - 1 := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  simpa [one_div] using h

private lemma discrim_pos (P : AngioChemoParams) :
    0 < Statements.AngiogenesisChemoResistance.discrim P := by
  unfold Statements.AngiogenesisChemoResistance.discrim coeffA coeffC
  have h1 : 0 < 4 * (P.l1 * P.t1) * (P.l2 * P.t2) := by
    positivity [P.h_l1, P.h_l2, P.h_t1, P.h_t2]
  have h2 : 0 ≤ (coeffB P) ^ 2 := sq_nonneg _
  linarith

private lemma coeffA_pos (P : AngioChemoParams) : 0 < coeffA P :=
  mul_pos P.h_l1 P.h_t1

private lemma sqrt_discrim_gt_abs_B (P : AngioChemoParams) :
    |coeffB P| < Real.sqrt (Statements.AngiogenesisChemoResistance.discrim P) := by
  have hd : 0 < Statements.AngiogenesisChemoResistance.discrim P := discrim_pos P
  have hsq : (coeffB P) ^ 2 < Statements.AngiogenesisChemoResistance.discrim P := by
    unfold Statements.AngiogenesisChemoResistance.discrim coeffA coeffC
    have h1 : 0 < 4 * (P.l1 * P.t1) * (P.l2 * P.t2) := by
      positivity [P.h_l1, P.h_l2, P.h_t1, P.h_t2]
    linarith
  have h := Real.sqrt_lt_sqrt (sq_nonneg (coeffB P)) hsq
  rwa [Real.sqrt_sq_eq_abs] at h

private lemma ratioR_pos (P : AngioChemoParams) : 0 < ratioR P := by
  unfold ratioR
  have hlt := sqrt_discrim_gt_abs_B P
  have hnum : 0 < Real.sqrt (discrim P) - coeffB P := by
    have := le_abs_self (coeffB P)
    linarith
  exact div_pos hnum (by linarith [coeffA_pos P])

private lemma ratioR_quad (P : AngioChemoParams) :
    coeffA P * (ratioR P) ^ 2 + coeffB P * ratioR P + coeffC P = 0 := by
  unfold ratioR
  have hA : coeffA P ≠ 0 := ne_of_gt (coeffA_pos P)
  have hd : 0 ≤ discrim P := (discrim_pos P).le
  have hsq : Real.sqrt (discrim P) ^ 2 = discrim P := Real.sq_sqrt hd
  field_simp [hA]
  have hdef : discrim P = coeffB P ^ 2 - 4 * coeffA P * coeffC P := rfl
  nlinarith [hsq, hdef]

private lemma denom_eq_pos (P : AngioChemoParams) :
    0 < 2 * coeffA P - coeffB P + Real.sqrt (discrim P) := by
  have h1 : 0 < 2 * coeffA P := by linarith [coeffA_pos P]
  have h2 : 0 < Real.sqrt (discrim P) - coeffB P := by
    have := le_abs_self (coeffB P)
    linarith [sqrt_discrim_gt_abs_B P]
  linarith

theorem solution_positive_invariance_and_global_bound :
    TargetPositiveInvarianceAndGlobalBound := by
  intro P N1 N2 K hN1 hN2 hK
  have hS : 0 < N1 + N2 := by linarith
  constructor
  · unfold dK
    have hpow : (N1 + N2) ^ ((2 : ℝ) / 3) * 0 = 0 := mul_zero _
    nlinarith [P.h_b]
  · have hlog := neg_log_le_inv_sub_one (div_pos hS hK)
    have hinv : 1 / ((N1 + N2) / K) = K / (N1 + N2) := by
      field_simp [ne_of_gt hS, ne_of_gt hK]
    rw [hinv] at hlog
    have hN1_bound : dN1 P N1 N2 K ≤ P.l1 * K + P.t2 * N2 := by
      unfold dN1
      have hmul : P.l1 * N1 * (-Real.log ((N1 + N2) / K)) ≤
          P.l1 * N1 * (K / (N1 + N2) - 1) :=
        mul_le_mul_of_nonneg_left hlog (mul_pos P.h_l1 hN1).le
      have hfrac : N1 * (K / (N1 + N2)) ≤ K := by
        rw [mul_div_assoc', div_le_iff₀ hS]
        nlinarith
      have hbu : 0 ≤ P.beta1 * N1 * P.u := by positivity [P.h_beta1, P.h_u, hN1]
      have ht1 : 0 ≤ P.t1 * N1 := by positivity [P.h_t1, hN1]
      have hl1_nonneg : 0 ≤ P.l1 * N1 := (mul_pos P.h_l1 hN1).le
      have hstep : P.l1 * N1 * (K / (N1 + N2) - 1) ≤ P.l1 * K := by
        have h1 : P.l1 * (N1 * (K / (N1 + N2))) ≤ P.l1 * K :=
          mul_le_mul_of_nonneg_left hfrac P.h_l1.le
        nlinarith
      linarith
    have hN2_bound : dN2 P N1 N2 K ≤ P.l2 * K + P.t1 * N1 := by
      unfold dN2
      have hmul : P.l2 * N2 * (-Real.log ((N1 + N2) / K)) ≤
          P.l2 * N2 * (K / (N1 + N2) - 1) :=
        mul_le_mul_of_nonneg_left hlog (mul_pos P.h_l2 hN2).le
      have hfrac : N2 * (K / (N1 + N2)) ≤ K := by
        rw [mul_div_assoc', div_le_iff₀ hS]
        nlinarith
      have ht2 : 0 ≤ P.t2 * N2 := by positivity [P.h_t2, hN2]
      have hl2_nonneg : 0 ≤ P.l2 * N2 := (mul_pos P.h_l2 hN2).le
      have hstep : P.l2 * N2 * (K / (N1 + N2) - 1) ≤ P.l2 * K := by
        have h1 : P.l2 * (N2 * (K / (N1 + N2))) ≤ P.l2 * K :=
          mul_le_mul_of_nonneg_left hfrac P.h_l2.le
        nlinarith
      linarith
    have hK_bound : dK P N1 N2 K ≤ P.b * (N1 + N2) := by
      unfold dK
      have h1 : 0 ≤ P.mu * K := mul_nonneg P.h_mu hK.le
      have h2 : 0 ≤ P.d * (N1 + N2) ^ ((2 : ℝ) / 3) * K :=
        mul_nonneg (mul_nonneg P.h_d.le (Real.rpow_nonneg hS.le _)) hK.le
      have h3 : 0 ≤ P.beta * K * P.u := mul_nonneg (mul_nonneg P.h_beta hK.le) P.h_u
      have h4 : 0 ≤ P.gamma * K * P.v := mul_nonneg (mul_nonneg P.h_gamma hK.le) P.h_v
      linarith
    set c := max (P.l1 + P.l2) (max (P.t1 + P.b) (P.t2 + P.b))
    have hc1 : P.l1 + P.l2 ≤ c := le_max_left _ _
    have hc2 : P.t1 + P.b ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
    have hc3 : P.t2 + P.b ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
    nlinarith

theorem solution_corrected_unique_positive_equilibrium :
    TargetCorrectedUniquePositiveEquilibrium := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P
    exact ⟨discrim_pos P, ratioR_pos P, ratioR_quad P⟩
  · intro P hX
    have hR : 0 < ratioR P := ratioR_pos P
    have hea : 0 < Real.exp (alphaEq P) := Real.exp_pos _
    have hK : 0 < Keq P := by
      unfold Keq
      exact div_pos (Real.rpow_pos_of_pos (div_pos hX P.h_d) _) hea
    have hden : 0 < 2 * coeffA P - coeffB P + Real.sqrt (discrim P) := denom_eq_pos P
    have hnum1 : 0 < Real.sqrt (discrim P) - coeffB P := by
      have := le_abs_self (coeffB P)
      linarith [sqrt_discrim_gt_abs_B P]
    have hA : 0 < coeffA P := coeffA_pos P
    have hN1 : 0 < N1eq P := by
      unfold N1eq
      exact div_pos (mul_pos (mul_pos hK hea) hnum1) hden
    have hN2 : 0 < N2eq P := by
      unfold N2eq
      exact div_pos (mul_pos (mul_pos hK hea) (by linarith)) hden
    have hrat : N1eq P / N2eq P = ratioR P := by
      unfold N1eq N2eq ratioR
      have hKe : Keq P * Real.exp (alphaEq P) ≠ 0 := ne_of_gt (mul_pos hK hea)
      field_simp [ne_of_gt hden, hKe, ne_of_gt hA]
    have hsum : N1eq P + N2eq P = Keq P * Real.exp (alphaEq P) := by
      unfold N1eq N2eq
      field_simp [ne_of_gt hden]
      ring
    have hlog : Real.log ((N1eq P + N2eq P) / Keq P) = alphaEq P := by
      rw [hsum, mul_div_cancel_left₀ _ (ne_of_gt hK), Real.log_exp]
    have hquad := ratioR_quad P
    have hR_eq : N1eq P = ratioR P * N2eq P := by
      rw [← hrat, div_mul_cancel₀ _ (ne_of_gt hN2)]
    have hd2 : dN2 P (N1eq P) (N2eq P) (Keq P) = 0 := by
      unfold dN2
      rw [hlog, hR_eq]
      unfold alphaEq
      have hl2 : P.l2 ≠ 0 := ne_of_gt P.h_l2
      field_simp [hl2]
      ring
    have hd1 : dN1 P (N1eq P) (N2eq P) (Keq P) = 0 := by
      unfold dN1
      rw [hlog, hR_eq]
      unfold alphaEq
      unfold coeffA coeffB coeffC at hquad
      have hl2 : P.l2 ≠ 0 := ne_of_gt P.h_l2
      have hlin : -P.l1 * ratioR P * ((ratioR P * P.t1 - P.t2) / P.l2) -
          P.t1 * ratioR P + P.t2 - P.beta1 * ratioR P * P.u = 0 := by
        field_simp [hl2]
        nlinarith [hquad]
      calc -P.l1 * (ratioR P * N2eq P) * ((ratioR P * P.t1 - P.t2) / P.l2) -
            P.t1 * (ratioR P * N2eq P) + P.t2 * N2eq P - P.beta1 * (ratioR P * N2eq P) * P.u
          = N2eq P * (-P.l1 * ratioR P * ((ratioR P * P.t1 - P.t2) / P.l2) -
            P.t1 * ratioR P + P.t2 - P.beta1 * ratioR P * P.u) := by ring
        _ = 0 := by rw [hlin, mul_zero]
    have hdK : dK P (N1eq P) (N2eq P) (Keq P) = 0 := by
      unfold dK
      rw [hsum]
      have hKe_eq : Keq P * Real.exp (alphaEq P) = (inhibX P / P.d) ^ ((3 : ℝ) / 2) := by
        unfold Keq
        exact div_mul_cancel₀ _ (ne_of_gt hea)
      have hpow : (Keq P * Real.exp (alphaEq P)) ^ ((2 : ℝ) / 3) = inhibX P / P.d := by
        rw [hKe_eq, ← Real.rpow_mul (div_pos hX P.h_d).le]
        norm_num
      rw [hpow]
      unfold inhibX vascLoss
      have hd_ne : P.d ≠ 0 := ne_of_gt P.h_d
      field_simp [hd_ne]
      ring
    exact ⟨hN1, hN2, hK, hrat, hsum, hd1, hd2, hdK⟩
  · intro P N1 N2 K hN1 hN2 hK hd1 hd2 hdK
    unfold dN1 at hd1
    unfold dN2 at hd2
    unfold dK at hdK
    set L := Real.log ((N1 + N2) / K)
    set x := N1 / N2
    have hx_pos : 0 < x := div_pos hN1 hN2
    have hL_from_2 : L = (P.t1 * x - P.t2) / P.l2 := by
      have hN2_ne : N2 ≠ 0 := ne_of_gt hN2
      have hl2_ne : P.l2 ≠ 0 := ne_of_gt P.h_l2
      have h1 : P.l2 * L = P.t1 * (N1 / N2) - P.t2 := by
        field_simp [hN2_ne]
        linarith
      rw [eq_div_iff hl2_ne]
      linarith
    have hx_quad : coeffA P * x ^ 2 + coeffB P * x + coeffC P = 0 := by
      unfold coeffA coeffB coeffC
      have hN1_eq : N1 = x * N2 := (div_mul_cancel₀ N1 (ne_of_gt hN2)).symm
      rw [hN1_eq, hL_from_2] at hd1
      have hfac : N2 * (-P.l1 * x * ((P.t1 * x - P.t2) / P.l2) - P.t1 * x + P.t2 -
          P.beta1 * x * P.u) = 0 := by linarith
      have hzero : -P.l1 * x * ((P.t1 * x - P.t2) / P.l2) - P.t1 * x + P.t2 -
          P.beta1 * x * P.u = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hN2)
      have hl2_ne : P.l2 ≠ 0 := ne_of_gt P.h_l2
      field_simp [hl2_ne] at hzero
      linarith
    have hx_eq_R : x = ratioR P := by
      have hRq := ratioR_quad P
      have hdiff : (x - ratioR P) * (coeffA P * (x + ratioR P) + coeffB P) = 0 := by
        nlinarith [hx_quad, hRq]
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · exfalso
        have hA := coeffA_pos P
        have h2a : coeffA P * x + coeffA P * ratioR P + coeffB P = 0 := by linarith
        have hR_val : 2 * coeffA P * ratioR P + coeffB P =
            Real.sqrt (Statements.AngiogenesisChemoResistance.discrim P) := by
          unfold ratioR
          field_simp [ne_of_gt hA]
          ring
        have hneg_x : 2 * coeffA P * x =
            -Real.sqrt (Statements.AngiogenesisChemoResistance.discrim P) - coeffB P := by linarith
        have hlt := sqrt_discrim_gt_abs_B P
        have hneg_rhs :
            -Real.sqrt (Statements.AngiogenesisChemoResistance.discrim P) - coeffB P < 0 := by
          have := neg_le_abs (coeffB P)
          linarith
        have hpos_lhs : 0 < 2 * coeffA P * x := by positivity [hA, hx_pos]
        linarith
    have hL_eq : L = alphaEq P := by
      rw [hL_from_2, hx_eq_R]
      unfold alphaEq
      ring
    have hS_eq : N1 + N2 = K * Real.exp (alphaEq P) := by
      have hexp : Real.exp L = (N1 + N2) / K := Real.exp_log (div_pos (by linarith) hK)
      rw [hL_eq] at hexp
      exact ((div_eq_iff (ne_of_gt hK)).mp hexp.symm).trans (mul_comm _ _)
    have hX_eq : P.d * (N1 + N2) ^ ((2 : ℝ) / 3) = inhibX P := by
      unfold inhibX vascLoss
      rw [hS_eq] at hdK
      have hfac : K * (P.b * Real.exp (alphaEq P) - P.mu - P.beta * P.u - P.gamma * P.v -
          P.d * (K * Real.exp (alphaEq P)) ^ ((2 : ℝ) / 3)) = 0 := by linarith
      have hzero := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hK)
      rw [← hS_eq] at hzero
      linarith
    have hX_pos : 0 < inhibX P := by
      rw [← hX_eq]
      exact mul_pos P.h_d (Real.rpow_pos_of_pos (by linarith) _)
    have hS_rpow : N1 + N2 = (inhibX P / P.d) ^ ((3 : ℝ) / 2) := by
      have h1 : (N1 + N2) ^ ((2 : ℝ) / 3) = inhibX P / P.d := by
        rw [eq_div_iff (ne_of_gt P.h_d)]
        linarith
      calc N1 + N2 = ((N1 + N2) ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_mul (by linarith : 0 ≤ N1 + N2)]
            norm_num
        _ = (inhibX P / P.d) ^ ((3 : ℝ) / 2) := by rw [h1]
    have hK_eq : K = Keq P := by
      unfold Keq
      rw [← hS_rpow, hS_eq, mul_div_cancel_right₀ _ (ne_of_gt (Real.exp_pos _))]
    have hN1_rel : N1 = ratioR P * N2 := by
      have h1 : N1 / N2 = ratioR P := hx_eq_R
      exact (div_eq_iff (ne_of_gt hN2)).mp h1
    have hden := denom_eq_pos P
    have hA := coeffA_pos P
    have hN2_eq : N2 = N2eq P := by
      unfold N2eq
      have h1 : (1 + ratioR P) * N2 = Keq P * Real.exp (alphaEq P) := by
        rw [← hK_eq, ← hS_eq, hN1_rel]; ring
      have h1R : 1 + ratioR P = (2 * coeffA P - coeffB P + Real.sqrt (discrim P)) / (2 * coeffA P) := by
        unfold ratioR
        field_simp [ne_of_gt hA]
        ring
      rw [h1R] at h1
      field_simp [ne_of_gt hden, ne_of_gt hA] at h1 ⊢
      linarith
    have hN1_eq : N1 = N1eq P := by
      rw [hN1_rel, hN2_eq]
      unfold N1eq N2eq ratioR
      field_simp [ne_of_gt hden, ne_of_gt hA]
    exact ⟨hX_pos, hN1_eq, hN2_eq, hK_eq⟩
  · intro P1 P2 hl1 hl2 ht1 ht2 hbeta1 hbeta1_pos hu
    have hA_eq : coeffA P1 = coeffA P2 := by unfold coeffA; rw [hl1, ht1]
    have hC_eq : coeffC P1 = coeffC P2 := by unfold coeffC; rw [hl2, ht2]
    have hB_lt : coeffB P1 < coeffB P2 := by
      unfold coeffB
      rw [hl1, hl2, ht1, ht2, hbeta1]
      have hprod : 0 < P2.beta1 * P2.l2 := mul_pos (by linarith) P2.h_l2
      nlinarith
    have hq1 := ratioR_quad P1
    have hq2 := ratioR_quad P2
    rw [hA_eq, hC_eq] at hq1
    have hR1 := ratioR_pos P1
    have hR2 := ratioR_pos P2
    have hA2 := coeffA_pos P2
    have hdiff : (ratioR P1 - ratioR P2) * (coeffA P2 * (ratioR P1 + ratioR P2) + coeffB P2) =
        (coeffB P2 - coeffB P1) * ratioR P1 := by nlinarith [hq1, hq2]
    have hrhs : 0 < (coeffB P2 - coeffB P1) * ratioR P1 := mul_pos (by linarith) hR1
    have hfac_pos : 0 < coeffA P2 * (ratioR P1 + ratioR P2) + coeffB P2 := by
      have hR2_val : coeffA P2 * ratioR P2 + coeffB P2 / 2 = Real.sqrt (discrim P2) / 2 := by
        unfold ratioR
        field_simp [ne_of_gt hA2]
        ring
      have h1 : coeffA P2 * ratioR P2 + coeffB P2 =
          (Real.sqrt (discrim P2) + coeffB P2) / 2 := by linarith
      have hpos2 : 0 < Real.sqrt (discrim P2) + coeffB P2 := by
        have := neg_le_abs (coeffB P2)
        linarith [sqrt_discrim_gt_abs_B P2]
      have hpos1 : 0 < coeffA P2 * ratioR P1 := mul_pos hA2 hR1
      linarith
    nlinarith

theorem solution_unconditional_routh_hurwitz_stability :
    TargetUnconditionalRouthHurwitzStability := by
  refine ⟨?_, ?_⟩
  · intro P lam
    rw [Matrix.det_fin_three]
    simp [trueJacAtEq, rhA2, rhA1, rhA0]
    have hR : ratioR P ≠ 0 := ne_of_gt (ratioR_pos P)
    have h1R : 1 + ratioR P ≠ 0 := ne_of_gt (by linarith [ratioR_pos P])
    have hea : Real.exp (alphaEq P) ≠ 0 := ne_of_gt (Real.exp_pos _)
    field_simp [hR, h1R, hea]
    ring
  · intro P hX
    have hR : 0 < ratioR P := ratioR_pos P
    have h1R : 0 < 1 + ratioR P := by linarith
    have hM : 0 ≤ vascLoss P := by
      unfold vascLoss
      positivity [P.h_mu, P.h_beta, P.h_u, P.h_gamma, P.h_v]
    have hbea : P.b * Real.exp (alphaEq P) = vascLoss P + inhibX P := by
      unfold inhibX; ring
    set R := ratioR P
    set X := inhibX P
    set M := vascLoss P
    set S1 := P.l1 * R / (1 + R) + P.l2 / (1 + R)
    set S2 := P.t1 * R + P.t2 / R
    set S3 := P.l1 * P.t1 * R + P.l2 * P.t2 / R
    have hS1 : 0 < S1 := add_pos (div_pos (mul_pos P.h_l1 hR) h1R) (div_pos P.h_l2 h1R)
    have hS2 : 0 < S2 := add_pos (mul_pos P.h_t1 hR) (div_pos P.h_t2 hR)
    have hS3 : 0 < S3 := add_pos (mul_pos (mul_pos P.h_l1 P.h_t1) hR) (div_pos (mul_pos P.h_l2 P.h_t2) hR)
    have ha2 : rhA2 P = S1 + S2 + (M + X) := by
      unfold rhA2; dsimp only; rw [hbea]; ring
    have ha1 : rhA1 P = (2 / 3) * X * S1 + S3 + (M + X) * S2 := by
      unfold rhA1; dsimp only; rw [hbea]
    have ha0 : rhA0 P = (2 / 3) * X * S3 := rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ha2]; linarith
    · rw [ha1]; positivity
    · rw [ha0]; positivity
    · rw [ha2, ha1, ha0]
      have hterm1 : 0 ≤ ((2 / 3) * X * S1 + (M + X) * S2) * (S1 + S2 + (M + X)) := by positivity
      have hterm2 : 0 < S3 * (S1 + S2 + M + (1 / 3) * X) := by positivity
      nlinarith

/- Bodzioch et al., system (1), (2), (6), (7)–(8), Optimal control problem, Table 2.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8236485.1/PMC8236485.1.xml -/

theorem solution_minimizer (a w u : ℝ) (hu : 0 ≤ u) (hb : u ≤ 1) :
    (∀ v : ℝ, 0 ≤ v → v ≤ 1 → a+w*u ≤ a+w*v) ↔
    (0 < w → u=0) ∧ (w < 0 → u=1) := by
  constructor
  · intro h
    constructor
    · intro hp
      have hl := h 0 le_rfl zero_le_one
      by_contra he
      linarith [mul_pos hp (lt_of_le_of_ne hu (Ne.symm he))]
    · intro hn
      have hl := h 1 zero_le_one le_rfl
      by_contra he
      linarith [mul_lt_mul_of_neg_left (lt_of_le_of_ne hb he) hn]
  · rintro ⟨p,n⟩ v hv hm
    rcases lt_trichotomy w 0 with h|h|h
    · rw [n h]
      linarith [mul_le_mul_of_nonpos_left hm h.le]
    · simp [h]
    · rw [p h]
      linarith [mul_nonneg h.le hv]

theorem solution_switch_derivative (u B beta x z p r fx fz hx hz : ℝ) :
    -B*((fx-u*B*x)*p+x*(-hx+u*B*p)) -
      beta*((fz-u*beta*z)*r+z*(-hz+u*beta*r)) =
      -B*(fx*p-x*hx)-beta*(fz*r-z*hz) := by ring

theorem solution_singular_iff (a b u : ℝ) :
    a+b*u=0 ↔ (b=0 ∧ a=0) ∨ (b≠0 ∧ u= -a/b) := by
  by_cases h : b=0
  · simp [h]
  simp only [h, false_and, false_or, ne_eq, not_false_eq_true, true_and, eq_div_iff h]
  constructor <;> intro h1 <;> linarith

end BioProblems.Proofs.AngiogenesisChemoResistance
