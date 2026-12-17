import BioProblems.Statements.HIVDrugResistanceOptimalControlAudit

/-!
# Verified Proofs: HIV/AIDS Drug-Resistance Optimal Control & Three-Part Audit

Machine-verified Lean 4.33.1 + Mathlib proofs of all three target theorems in
`BioProblems.Statements.HIVDrugResistanceOptimalControlAudit` for Peter et al. (2025),
*Scientific Reports* (`PMC12717074`).
-/

namespace BioProblems.Proofs.HIVDrugResistanceOptimalControlAudit

open BioProblems.Statements.HIVDrugResistanceOptimalControlAudit

private lemma Vmat_det (k1 k2p k3 k4 k5 al th om sig xi eta : ℝ) :
    (Vmat k1 k2p k3 k4 k5 al th om sig xi eta).det = k1 * k2p * k3 * k4 * k5 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Vmat, Fin.succAbove]
  ring

private noncomputable def KmatTrue (B q mu k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  !![B * cStarIa k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4,
     B * cStarIb k2p k3 k4 k5 th om xi eta t1 t2 t3 t4,
     B * cStarT k3 k4 k5 om eta t2 t3 t4,
     B * cStarR k4 k5 eta t3 t4,
     B * cStarA k5 t4;
     q * mu * cStarIa k1 k2p k3 k4 k5 al th om sig xi eta 1 1 1 1,
     q * mu * cStarIb k2p k3 k4 k5 th om xi eta 1 1 1 1,
     q * mu * cStarT k3 k4 k5 om eta 1 1 1,
     q * mu * cStarR k4 k5 eta 1 1,
     q * mu * cStarA k5 1;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 0]

private lemma KmatTrue_mul_Vmat
    (B q mu k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 : ℝ)
    (hk1 : k1 ≠ 0) (hk2 : k2p ≠ 0) (hk3 : k3 ≠ 0) (hk4 : k4 ≠ 0) (hk5 : k5 ≠ 0) :
    KmatTrue B q mu k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 *
      Vmat k1 k2p k3 k4 k5 al th om sig xi eta =
      FmatTrue B q mu t1 t2 t3 t4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KmatTrue, Vmat, FmatTrue, Matrix.mul_apply, Fin.sum_univ_five,
      cStarIa, cStarIb, cStarT, cStarR, cStarA] <;>
    field_simp [hk1, hk2, hk3, hk4, hk5] <;>
    ring

private lemma det_one_sub_KmatTrue (r00 r01 r02 r03 r04 r10 r11 r12 r13 r14 : ℝ) :
    (1 - !![r00, r01, r02, r03, r04;
            r10, r11, r12, r13, r14;
            0, 0, 0, 0, 0;
            0, 0, 0, 0, 0;
            0, 0, 0, 0, 0] : Matrix (Fin 5) (Fin 5) ℝ).det =
      (1 - r00) * (1 - r11) - r01 * r10 := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.sub_apply, Matrix.one_apply,
    Fin.succAbove]
  ring

theorem solution_invariant_region_and_theorem4_refutation :
    TargetInvariantRegionAndTheorem4Refutation := by
  refine ⟨?_, ?_, ?_⟩
  · intro kappa q B t1 t2 t3 t4 al sig th rho xi om eta delt mu S Ia Ib T R A
    unfold dS dIa dIb dT dR dA
    ring
  · intro B q mu k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 hk1 hk2 hk3 hk4 hk5
    have hk1' : k1 ≠ 0 := ne_of_gt hk1
    have hk2' : k2p ≠ 0 := ne_of_gt hk2
    have hk3' : k3 ≠ 0 := ne_of_gt hk3
    have hk4' : k4 ≠ 0 := ne_of_gt hk4
    have hk5' : k5 ≠ 0 := ne_of_gt hk5
    constructor
    · unfold R_hh R0Pub cStarIa cStarIb cStarT cStarR cStarA
      field_simp [hk1', hk2', hk3', hk4', hk5']
      ring
    · have hfac : Vmat k1 k2p k3 k4 k5 al th om sig xi eta - FmatTrue B q mu t1 t2 t3 t4 =
          (1 - KmatTrue B q mu k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4) *
            Vmat k1 k2p k3 k4 k5 al th om sig xi eta := by
        rw [sub_mul, one_mul, KmatTrue_mul_Vmat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          hk1' hk2' hk3' hk4' hk5']
      rw [hfac, Matrix.det_mul, Vmat_det]
      have hdet1 : (1 - KmatTrue B q mu k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4).det =
          (1 - R_hh B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4) *
          (1 - R_vv q mu k2p k3 k4 k5 th om xi eta) -
          R_hv B k2p k3 k4 k5 th om xi eta t1 t2 t3 t4 *
          R_vh q mu k1 k2p k3 k4 k5 al th om sig xi eta := by
        unfold KmatTrue R_hh R_vv R_hv R_vh
        exact det_one_sub_KmatTrue _ _ _ _ _ _ _ _ _ _
      rw [hdet1]
      ring
  · dsimp only
    have hR0 : R0Pub (1 / 6) (1 / 10 + 1 / 10 + 1 / 10) (1 / 10 + 1 / 10 + 1 / 10)
        (1 / 10 + 1 / 10) (1 / 10 + 1 / 10) (1 / 100 + 1 / 10)
        (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10)
        (1 / 2) (1 / 3) (1 / 4) (1 / 5) = 11885 / 14256 := by
      unfold R0Pub; norm_num
    have hRvv : R_vv (1 / 2) (1 / 10) (1 / 10 + 1 / 10 + 1 / 10)
        (1 / 10 + 1 / 10) (1 / 10 + 1 / 10) (1 / 100 + 1 / 10)
        (1 / 10) (1 / 10) (1 / 10) (1 / 10) = 127 / 264 := by
      unfold R_vv cStarIb cStarT cStarR cStarA; norm_num
    have hdetM : (1 - R_hh (1 / 6) (1 / 10 + 1 / 10 + 1 / 10) (1 / 10 + 1 / 10 + 1 / 10)
        (1 / 10 + 1 / 10) (1 / 10 + 1 / 10) (1 / 100 + 1 / 10)
        (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10)
        (1 / 2) (1 / 3) (1 / 4) (1 / 5)) *
        (1 - R_vv (1 / 2) (1 / 10) (1 / 10 + 1 / 10 + 1 / 10)
          (1 / 10 + 1 / 10) (1 / 10 + 1 / 10) (1 / 100 + 1 / 10)
          (1 / 10) (1 / 10) (1 / 10) (1 / 10)) -
        R_hv (1 / 6) (1 / 10 + 1 / 10 + 1 / 10)
          (1 / 10 + 1 / 10) (1 / 10 + 1 / 10) (1 / 100 + 1 / 10)
          (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 2) (1 / 3) (1 / 4) (1 / 5) *
        R_vh (1 / 2) (1 / 10) (1 / 10 + 1 / 10 + 1 / 10) (1 / 10 + 1 / 10 + 1 / 10)
          (1 / 10 + 1 / 10) (1 / 10 + 1 / 10) (1 / 100 + 1 / 10)
          (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) = -4789 / 28512 := by
      unfold R_hh R_vv R_hv R_vh cStarIa cStarIb cStarT cStarR cStarA; norm_num
    refine ⟨hR0, by rw [hR0]; norm_num, hRvv, hdetM, ?_⟩
    have hfac : Vmat (1 / 10 + 1 / 10 + 1 / 10) (1 / 10 + 1 / 10 + 1 / 10)
          (1 / 10 + 1 / 10) (1 / 10 + 1 / 10) (1 / 100 + 1 / 10)
          (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) -
        FmatTrue (1 / 6) (1 / 2) (1 / 10) (1 / 2) (1 / 3) (1 / 4) (1 / 5) =
        (1 - KmatTrue (1 / 6) (1 / 2) (1 / 10)
          (1 / 10 + 1 / 10 + 1 / 10) (1 / 10 + 1 / 10 + 1 / 10)
          (1 / 10 + 1 / 10) (1 / 10 + 1 / 10) (1 / 100 + 1 / 10)
          (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10)
          (1 / 2) (1 / 3) (1 / 4) (1 / 5)) *
        Vmat (1 / 10 + 1 / 10 + 1 / 10) (1 / 10 + 1 / 10 + 1 / 10)
          (1 / 10 + 1 / 10) (1 / 10 + 1 / 10) (1 / 100 + 1 / 10)
          (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) := by
      rw [sub_mul, one_mul, KmatTrue_mul_Vmat] <;> norm_num
    rw [hfac, Matrix.det_mul, Vmat_det]
    have hdet1 : (1 - KmatTrue (1 / 6) (1 / 2) (1 / 10)
          (1 / 10 + 1 / 10 + 1 / 10) (1 / 10 + 1 / 10 + 1 / 10)
          (1 / 10 + 1 / 10) (1 / 10 + 1 / 10) (1 / 100 + 1 / 10)
          (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10) (1 / 10)
          (1 / 2) (1 / 3) (1 / 4) (1 / 5)).det = -4789 / 28512 := by
      unfold KmatTrue
      rw [det_one_sub_KmatTrue]
      simpa only [R_hh, R_vv, R_hv, R_vh] using hdetM
    rw [hdet1]
    norm_num

theorem solution_lyapunov_audit_and_exact_restoration :
    TargetLyapunovAuditAndExactRestoration := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · unfold R0Pub; norm_num
    · unfold dLPubZeroQRho; norm_num
  · intro th rho Ib c2 c3 hth hrho hIb
    have hden_pos : 0 < 1 + rho * Ib := by nlinarith
    have hden_ne : 1 + rho * Ib ≠ 0 := ne_of_gt hden_pos
    have h1 : th * Ib / (1 + rho * Ib) - th * Ib = -(th * rho * Ib ^ 2) / (1 + rho * Ib) := by
      field_simp [hden_ne]; ring
    refine ⟨h1, ?_, ?_⟩
    · rw [h1]
      have hnum : 0 < th * rho * Ib ^ 2 := mul_pos (mul_pos hth hrho) (sq_pos_of_pos hIb)
      exact div_neg_of_neg_of_pos (by linarith) hden_pos
    · field_simp [hden_ne]; ring
  · intro B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 S N Ia Ib T R A
      hB hk1 hk2 hk3 hk4 hk5 hal hth hom hsig hxi heta ht1 ht2 ht3 ht4 hS hN hSN hIa hIb hT hR hA
    have hk1' : k1 ≠ 0 := ne_of_gt hk1
    have hk2' : k2p ≠ 0 := ne_of_gt hk2
    have hk3' : k3 ≠ 0 := ne_of_gt hk3
    have hk4' : k4 ≠ 0 := ne_of_gt hk4
    have hk5' : k5 ≠ 0 := ne_of_gt hk5
    have hc5 : 0 < cStarA k5 t4 := div_pos ht4 hk5
    have hc4 : 0 < cStarR k4 k5 eta t3 t4 :=
      div_pos (by nlinarith [mul_nonneg heta (le_of_lt hc5)]) hk4
    have hc3 : 0 < cStarT k3 k4 k5 om eta t2 t3 t4 :=
      div_pos (by nlinarith [mul_nonneg hom (le_of_lt hc4)]) hk3
    have hc2 : 0 < cStarIb k2p k3 k4 k5 th om xi eta t1 t2 t3 t4 :=
      div_pos (by nlinarith [mul_nonneg hth (le_of_lt hc3), mul_nonneg hxi (le_of_lt hc5)]) hk2
    have hc1 : 0 < cStarIa k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 :=
      div_pos (by nlinarith [mul_nonneg hal (le_of_lt hc2), mul_nonneg hsig (le_of_lt hc5)]) hk1
    refine ⟨hc1, hc2, hc3, hc4, hc5, ?_⟩
    set W := Ia + t1 * Ib + t2 * T + t3 * R + t4 * A
    have hW_nn : 0 ≤ W := by
      have : 0 ≤ t1 * Ib := mul_nonneg (le_of_lt ht1) hIb
      have : 0 ≤ t2 * T := mul_nonneg (le_of_lt ht2) hT
      have : 0 ≤ t3 * R := mul_nonneg (le_of_lt ht3) hR
      have : 0 ≤ t4 * A := mul_nonneg (le_of_lt ht4) hA
      linarith
    have hSN_le : S / N ≤ 1 := (div_le_one hN).mpr hSN
    have hBW_nn : 0 ≤ B * W := mul_nonneg (le_of_lt hB) hW_nn
    have hphi_le : B * W * S / N ≤ B * W := by
      rw [mul_div_assoc]
      nlinarith
    have hid :
        cStarIa k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 * (B * W - k1 * Ia) +
        cStarIb k2p k3 k4 k5 th om xi eta t1 t2 t3 t4 * (al * Ia - k2p * Ib) +
        cStarT k3 k4 k5 om eta t2 t3 t4 * (th * Ib - k3 * T) +
        cStarR k4 k5 eta t3 t4 * (om * T - k4 * R) +
        cStarA k5 t4 * (sig * Ia + xi * Ib + eta * R - k5 * A) =
        (R0Pub B k1 k2p k3 k4 k5 al th om sig xi eta t1 t2 t3 t4 - 1) * W := by
      unfold R0Pub cStarIa cStarIb cStarT cStarR cStarA
      field_simp [hk1', hk2', hk3', hk4', hk5']
      ring
    nlinarith [hid, mul_le_mul_of_nonneg_left hphi_le (le_of_lt hc1)]

theorem solution_pontryagin_adjoint_audit_and_controls :
    TargetPontryaginAdjointAuditAndControls := by
  refine ⟨?_, ?_⟩
  · intro kappa q B mu lamS lamIa lamIb W Iinf rest S hN
    have hN_ne : S + Iinf ≠ 0 := ne_of_gt hN
    constructor
    · have hfun : hamOfS kappa q B mu lamS lamIa lamIb W Iinf rest = fun x =>
          lamS * (kappa * (1 - q * (Iinf / (x + Iinf))) - B * W * x / (x + Iinf) - mu * x) +
          lamIa * (B * W * x / (x + Iinf)) +
          lamIb * (q * kappa * (Iinf / (x + Iinf))) + rest := by
        funext x; unfold hamOfS; ring
      rw [hfun]
      have hden : HasDerivAt (fun x : ℝ => x + Iinf) 1 S := (hasDerivAt_id S).add_const Iinf
      have hphiS : HasDerivAt (fun x : ℝ => B * W * x / (x + Iinf))
          ((B * W * 1 * (S + Iinf) - B * W * S * 1) / (S + Iinf) ^ 2) S :=
        ((hasDerivAt_id S).const_mul (B * W)).div hden hN_ne
      have hfrac : HasDerivAt (fun x : ℝ => Iinf / (x + Iinf))
          ((0 * (S + Iinf) - Iinf * 1) / (S + Iinf) ^ 2) S :=
        (hasDerivAt_const S Iinf).div hden hN_ne
      have hterm1 : HasDerivAt (fun x : ℝ =>
            lamS * (kappa * (1 - q * (Iinf / (x + Iinf))) - B * W * x / (x + Iinf) - mu * x))
          (lamS * (kappa * (0 - q * ((0 * (S + Iinf) - Iinf * 1) / (S + Iinf) ^ 2)) -
            (B * W * 1 * (S + Iinf) - B * W * S * 1) / (S + Iinf) ^ 2 - mu * 1)) S := by
        have hq := hfrac.const_mul q
        have hk := ((hasDerivAt_const S (1 : ℝ)).sub hq).const_mul kappa
        have hmu := (hasDerivAt_id S).const_mul mu
        exact ((hk.sub hphiS).sub hmu).const_mul lamS
      have hterm2 := hphiS.const_mul lamIa
      have hterm3 := (hfrac.const_mul (q * kappa)).const_mul lamIb
      have htot := ((hterm1.add hterm2).add hterm3).add_const rest
      have hder :
          lamS * (kappa * (0 - q * ((0 * (S + Iinf) - Iinf * 1) / (S + Iinf) ^ 2)) -
            (B * W * 1 * (S + Iinf) - B * W * S * 1) / (S + Iinf) ^ 2 - mu * 1) +
          lamIa * ((B * W * 1 * (S + Iinf) - B * W * S * 1) / (S + Iinf) ^ 2) +
          lamIb * (q * kappa * ((0 * (S + Iinf) - Iinf * 1) / (S + Iinf) ^ 2)) =
          -(lamS * mu - (lamIa - lamS) * (B * W * Iinf / (S + Iinf) ^ 2) -
            (lamIb - lamS) * kappa * q * -(Iinf / (S + Iinf) ^ 2)) := by
        ring
      rwa [hder] at htot
    · ring
  · intro B c umax u hB humax hu0 huumax
    set uStar := max 0 (min umax (c / B))
    have huStar0 : 0 ≤ uStar := le_max_left _ _
    have huStarMax : uStar ≤ umax := max_le humax (min_le_left _ _)
    refine ⟨huStar0, huStarMax, ?_⟩
    -- Complete the square: `(B/2) u^2 - c u - ((B/2) u*^2 - c u*) = (B/2)(u - u*)^2 + (B u* - c)(u - u*)`
    have hdiff : (B / 2) * u ^ 2 - c * u - ((B / 2) * uStar ^ 2 - c * uStar) =
        (B / 2) * (u - uStar) ^ 2 + (B * uStar - c) * (u - uStar) := by ring
    have hsq : 0 ≤ (B / 2) * (u - uStar) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have hlin : 0 ≤ (B * uStar - c) * (u - uStar) := by
      by_cases h1 : c / B ≤ 0
      · have hmin : min umax (c / B) = c / B := min_eq_right (le_trans h1 humax)
        have huS : uStar = 0 := by
          dsimp only [uStar]; rw [hmin]; exact max_eq_left h1
        rw [huS]
        have hc : c ≤ 0 := by
          have := (div_le_iff₀ hB).mp h1
          linarith
        nlinarith
      · push Not at h1
        by_cases h2 : umax ≤ c / B
        · have hmin : min umax (c / B) = umax := min_eq_left h2
          have huS : uStar = umax := by
            dsimp only [uStar]; rw [hmin]; exact max_eq_right humax
          rw [huS]
          have hc : B * umax ≤ c := by
            have := (le_div_iff₀ hB).mp h2
            linarith
          nlinarith
        · push Not at h2
          have hmin : min umax (c / B) = c / B := min_eq_right (le_of_lt h2)
          have huS : uStar = c / B := by
            dsimp only [uStar]; rw [hmin]; exact max_eq_right (le_of_lt h1)
          rw [huS, mul_div_cancel₀ c (ne_of_gt hB), sub_self, zero_mul]
    linarith

end BioProblems.Proofs.HIVDrugResistanceOptimalControlAudit
