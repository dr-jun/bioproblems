import BioProblems.Statements.AtopicDermatitisKLK5Feedback

/-!
# Verified Proofs for Skin Barrier Homeostasis in Atopic Dermatitis (KLK5–LEKTI–PAR2)

Machine-checked Lean 4 proofs for Tanaka RJ, Ono M & Harrington HA (2011), *PLoS ONE* 6(5):e19895
(`PMC3102059`):
1. Published Eq. 6 minus-sign erratum refutation, corrected positive-orthant invariance, and exact
   total PAR2/LEKTI/KLK5 stoichiometric balances (`solution_printed_par2_sign_erratum_and_corrected_invariance`).
2. Unique non-inflammatory steady state `E_0`, exact 6×6 Jacobian characteristic polynomial
   factorization, and Routh–Hurwitz stability equivalence
   (`solution_non_inflammatory_equilibrium_and_jacobian_factorization`).
3. Closed-form inflammation outbreak threshold `S^+` and strict AD-LEKTI / AD-pH lowering theorems
   (`solution_analytical_inflammation_threshold_and_ad_shift`).
-/

namespace BioProblems.Proofs.AtopicDermatitisKLK5Feedback

open BioProblems.Statements.AtopicDermatitisKLK5Feedback

theorem solution_printed_par2_sign_erratum_and_corrected_invariance :
    TargetPrintedPAR2SignErratumAndCorrectedInvariance := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp Ks P Ps hKs hP
    rcases hp with ⟨_, _, _, hkP, _, _, _, _, _, hδPs, _, _, hCP, _, _, _, _, _, _, _, _⟩
    have hden : 0 < Ks + p.CP := by linarith
    constructor
    · intro hPs
      unfold printedPAR2StarRHS
      have hterm1 : 0 ≤ p.kP * (Ks * P / (Ks + p.CP)) :=
        mul_nonneg (le_of_lt hkP) (div_nonneg (mul_nonneg hKs hP) (le_of_lt hden))
      have hterm2 : 0 < p.δPs * Ps := mul_pos hδPs hPs
      linarith
    · intro hKs_pos hP_pos
      unfold printedPAR2StarRHS
      have hterm1 : 0 < p.kP * (Ks * P / (Ks + p.CP)) :=
        mul_pos hkP (div_pos (mul_pos hKs_pos hP_pos) hden)
      linarith
  · intro p hp S FLval x hS hFL hx i hxi
    rcases hp with ⟨hka, hkd, hk, hkP, hδL, hδK, hδLK, hδKs, hδP, hδPs,
      htL, hCK, hCP, _, hmP, _, hmK, hfKS, _, hfK, _⟩
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    have h3 := hx 3; have h4 := hx 4; have h5 := hx 5
    fin_cases i
    · change 0 ≤ p.ka * x 2 * x 1 - p.kd * x 0 - p.δLK * x 0
      have hx0 : x 0 = 0 := hxi
      rw [hx0]; ring_nf
      exact mul_nonneg (mul_nonneg (le_of_lt hka) h2) h1
    · change 0 ≤ -p.ka * x 2 * x 1 + p.kd * x 0 - p.δL * x 1 + p.tL * FLval
      have hx1 : x 1 = 0 := hxi
      rw [hx1]
      have hterm1 : 0 ≤ p.kd * x 0 := mul_nonneg (le_of_lt hkd) h0
      have hterm2 : 0 ≤ p.tL * FLval := mul_nonneg (le_of_lt htL) hFL
      linarith
    · change 0 ≤ -p.ka * x 2 * x 1 + p.kd * x 0 + p.k * (x 2 * x 3 / (x 2 + p.CK)) - p.δKs * x 2
      have hx2 : x 2 = 0 := hxi
      rw [hx2]; simp only [mul_zero, zero_mul, zero_div, zero_add, add_zero, sub_zero]
      exact mul_nonneg (le_of_lt hkd) h0
    · change 0 ≤ -p.k * (x 2 * x 3 / (x 2 + p.CK)) - p.δK * x 3 + inputFK p S (x 5)
      have hx3 : x 3 = 0 := hxi
      rw [hx3]; unfold inputFK
      have hterm1 : 0 ≤ p.fKS * S := mul_nonneg (le_of_lt hfKS) hS
      have hterm2 : 0 ≤ p.fK * x 5 := mul_nonneg hfK h5
      simp only [mul_zero, zero_div, sub_zero, zero_add]
      linarith
    · change 0 ≤ -p.kP * (x 2 * x 4 / (x 2 + p.CP)) - p.δP * x 4 + p.mP
      have hx4 : x 4 = 0 := hxi
      rw [hx4]; simp only [mul_zero, zero_div, sub_zero, zero_add]
      exact le_of_lt hmP
    · change 0 ≤ p.kP * (x 2 * x 4 / (x 2 + p.CP)) - p.δPs * x 5
      have hx5 : x 5 = 0 := hxi
      rw [hx5]; simp only [mul_zero, sub_zero]
      have hden : 0 < x 2 + p.CP := by linarith
      exact mul_nonneg (le_of_lt hkP) (div_nonneg (mul_nonneg h2 h4) (le_of_lt hden))
  · intro p S FLval x
    refine ⟨?_, ?_, ?_⟩
    · simp only [correctedRHS, Matrix.cons_val]; ring
    · simp only [correctedRHS, Matrix.cons_val]; ring
    · simp only [correctedRHS, Matrix.cons_val]; ring

private lemma det_jac_E0 (p : KLK5Params) (L0 K0 P0 dFL0 lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jacAtE0 p L0 K0 P0 dFL0) =
      (lam + p.δL) * (lam + p.δK) * (lam + p.δP) * (lam + p.δPs) *
        (lam ^ 2 + rhA1 p L0 K0 * lam + rhA0 p L0 K0) := by
  let M : Matrix (Fin 6) (Fin 6) ℝ :=
    lam • (1 : Matrix (Fin 6) (Fin 6) ℝ) - jacAtE0 p L0 K0 P0 dFL0
  change Matrix.det M = _
  -- Expand along column 1 (only (1,1) nonzero), then column 3, column 4, column 5, leaving 2x2 block
  rw [Matrix.det_succ_column M (1 : Fin 6)]
  have hcol1 : ∀ i : Fin 6, i ≠ 1 → M i 1 = 0 := by
    intro i hi
    fin_cases i <;> simp_all [M, jacAtE0]
  rw [Finset.sum_eq_single (1 : Fin 6)
    (fun i _ hi => by rw [hcol1 i hi]; ring)
    (fun h => absurd (Finset.mem_univ _) h)]
  -- Now M.submatrix (Fin.succAbove 1) (Fin.succAbove 1) is 5x5; expand along column 2 (= orig col 3)
  let M5 : Matrix (Fin 5) (Fin 5) ℝ := M.submatrix (Fin.succAbove 1) (Fin.succAbove 1)
  change (-1 : ℝ) ^ ((1 : Fin 6).val + (1 : Fin 6).val) * M 1 1 * Matrix.det M5 = _
  rw [Matrix.det_succ_column M5 (2 : Fin 5)]
  have hcol2 : ∀ i : Fin 5, i ≠ 2 → M5 i 2 = 0 := by
    intro i hi
    fin_cases i <;> simp_all [M5, M, jacAtE0, Fin.succAbove]
  rw [Finset.sum_eq_single (2 : Fin 5)
    (fun i _ hi => by rw [hcol2 i hi]; ring)
    (fun h => absurd (Finset.mem_univ _) h)]
  -- Now 4x4 submatrix; expand along column 2 (= orig col 4)
  let M4 : Matrix (Fin 4) (Fin 4) ℝ := M5.submatrix (Fin.succAbove 2) (Fin.succAbove 2)
  change (-1 : ℝ) ^ (1 + 1) * M 1 1 *
    ((-1 : ℝ) ^ ((2 : Fin 5).val + (2 : Fin 5).val) * M5 2 2 * Matrix.det M4) = _
  rw [Matrix.det_succ_column M4 (2 : Fin 4)]
  have hcol3 : ∀ i : Fin 4, i ≠ 2 → M4 i 2 = 0 := by
    intro i hi
    fin_cases i <;> simp_all [M4, M5, M, jacAtE0, Fin.succAbove]
  rw [Finset.sum_eq_single (2 : Fin 4)
    (fun i _ hi => by rw [hcol3 i hi]; ring)
    (fun h => absurd (Finset.mem_univ _) h)]
  -- Now 3x3 submatrix on orig indices {0, 2, 5}; expand along column 2 (= orig col 5)
  let M3 : Matrix (Fin 3) (Fin 3) ℝ := M4.submatrix (Fin.succAbove 2) (Fin.succAbove 2)
  change (-1 : ℝ) ^ (2 : ℕ) * M 1 1 *
    ((-1 : ℝ) ^ (4 : ℕ) * M5 2 2 *
      ((-1 : ℝ) ^ (4 : ℕ) * M4 2 2 * Matrix.det M3)) = _
  have hM11 : M 1 1 = lam + p.δL := by simp [M, jacAtE0]
  have hM522 : M5 2 2 = lam + p.δK := by
    change M 3 3 = lam + p.δK
    simp [M, jacAtE0]
  have hM422 : M4 2 2 = lam + p.δP := by
    change M 4 4 = lam + p.δP
    simp [M, jacAtE0]
  have hM3_00 : M3 0 0 = lam + p.kd + p.δLK := by
    change M 0 0 = _; simp [M, jacAtE0]; ring
  have hM3_01 : M3 0 1 = -(p.ka * L0) := by
    change M 0 2 = _; simp [M, jacAtE0]
  have hM3_02 : M3 0 2 = 0 := by
    change M 0 5 = _; simp [M, jacAtE0]
  have hM3_10 : M3 1 0 = -p.kd := by
    change M 2 0 = _; simp [M, jacAtE0]
  have hM3_11 : M3 1 1 = lam + p.ka * L0 - p.k * K0 / p.CK + p.δKs := by
    change M 2 2 = _; simp [M, jacAtE0]; ring
  have hM3_12 : M3 1 2 = 0 := by
    change M 2 5 = _; simp [M, jacAtE0]
  have hM3_22 : M3 2 2 = lam + p.δPs := by
    change M 5 5 = _; simp [M, jacAtE0]
  rw [Matrix.det_fin_three, hM11, hM522, hM422, hM3_00, hM3_01, hM3_02, hM3_10, hM3_11, hM3_12, hM3_22]
  simp only [mul_zero, zero_mul, add_zero, sub_zero]
  unfold rhA1 rhA0
  ring

theorem solution_non_inflammatory_equilibrium_and_jacobian_factorization :
    TargetNonInflammatoryEquilibriumAndJacobianFactorization := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp S FL0
    rcases hp with ⟨_, hkd, _, _, hδL, hδK, hδLK, _, hδP, hδPs, _, _, _, _, _, _, _, _, _, _, _⟩
    have hδL_ne : p.δL ≠ 0 := ne_of_gt hδL
    have hδK_ne : p.δK ≠ 0 := ne_of_gt hδK
    have hδP_ne : p.δP ≠ 0 := ne_of_gt hδP
    constructor
    · funext i
      fin_cases i
      · simp [correctedRHS, nonInflamEq]
      · simp only [correctedRHS, nonInflamEq, Pi.zero_apply]
        change -p.ka * 0 * (p.tL * FL0 / p.δL) + p.kd * 0 - p.δL * (p.tL * FL0 / p.δL) + p.tL * FL0 = 0
        field_simp [hδL_ne]; ring
      · simp [correctedRHS, nonInflamEq]
      · simp only [correctedRHS, nonInflamEq, Pi.zero_apply]
        change -p.k * (0 * ((p.mK + p.fKS * S) / p.δK) / (0 + p.CK)) -
          p.δK * ((p.mK + p.fKS * S) / p.δK) + inputFK p S 0 = 0
        unfold inputFK; field_simp [hδK_ne]; ring
      · simp only [correctedRHS, nonInflamEq, Pi.zero_apply]
        change -p.kP * (0 * (p.mP / p.δP) / (0 + p.CP)) - p.δP * (p.mP / p.δP) + p.mP = 0
        field_simp [hδP_ne]; ring
      · simp [correctedRHS, nonInflamEq]
    · intro x hx2 hzero
      have h0 : p.ka * x 2 * x 1 - p.kd * x 0 - p.δLK * x 0 = 0 := congr_fun hzero 0
      have h1 : -p.ka * x 2 * x 1 + p.kd * x 0 - p.δL * x 1 + p.tL * FL0 = 0 := congr_fun hzero 1
      have h3 : -p.k * (x 2 * x 3 / (x 2 + p.CK)) - p.δK * x 3 + inputFK p S (x 5) = 0 :=
        congr_fun hzero 3
      have h4 : -p.kP * (x 2 * x 4 / (x 2 + p.CP)) - p.δP * x 4 + p.mP = 0 := congr_fun hzero 4
      have h5 : p.kP * (x 2 * x 4 / (x 2 + p.CP)) - p.δPs * x 5 = 0 := congr_fun hzero 5
      rw [hx2] at h0 h1 h3 h4 h5
      simp only [mul_zero, zero_mul, zero_div, zero_sub, zero_add] at h0 h1 h3 h4 h5
      have hx0 : x 0 = 0 := by nlinarith
      have hx5 : x 5 = 0 := by nlinarith
      rw [hx0] at h1
      rw [hx5] at h3
      unfold inputFK at h3
      have hx1 : x 1 = p.tL * FL0 / p.δL := by
        rw [eq_div_iff hδL_ne]; linarith
      have hx3 : x 3 = (p.mK + p.fKS * S) / p.δK := by
        rw [eq_div_iff hδK_ne]; linarith
      have hx4 : x 4 = p.mP / p.δP := by
        rw [eq_div_iff hδP_ne]; linarith
      funext i
      fin_cases i <;> simp [nonInflamEq, hx0, hx1, hx2, hx3, hx4, hx5]
  · intro p L0 K0 P0 dFL0 lam
    exact det_jac_E0 p L0 K0 P0 dFL0 lam
  · intro p hp L0 K0 hL0 _
    rcases hp with ⟨hka, hkd, _, _, _, _, hδLK, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hkdL : 0 < p.kd + p.δLK := by linarith
    have hkdL_ne : p.kd + p.δLK ≠ 0 := ne_of_gt hkdL
    have ha0_iff : 0 < rhA0 p L0 K0 ↔
        p.k * K0 / p.CK < p.δKs + p.δLK * p.ka * L0 / (p.kd + p.δLK) := by
      unfold rhA0
      have hrew : p.δKs + p.δLK * p.ka * L0 / (p.kd + p.δLK) - p.k * K0 / p.CK =
          (p.δLK * p.ka * L0 + (p.kd + p.δLK) * (p.δKs - p.k * K0 / p.CK)) / (p.kd + p.δLK) := by
        field_simp [hkdL_ne]; ring
      constructor
      · intro h
        have hpos : 0 < (p.δLK * p.ka * L0 + (p.kd + p.δLK) * (p.δKs - p.k * K0 / p.CK)) /
            (p.kd + p.δLK) := div_pos h hkdL
        linarith
      · intro h
        have hpos : 0 < (p.δLK * p.ka * L0 + (p.kd + p.δLK) * (p.δKs - p.k * K0 / p.CK)) /
            (p.kd + p.δLK) := by linarith
        rwa [div_pos_iff_of_pos_right hkdL] at hpos
    constructor
    · intro h
      exact ha0_iff.mp h.2
    · intro hlt
      have ha0 : 0 < rhA0 p L0 K0 := ha0_iff.mpr hlt
      refine ⟨?_, ha0⟩
      unfold rhA1
      have hratio : p.δLK * p.ka * L0 / (p.kd + p.δLK) ≤ p.ka * L0 := by
        rw [div_le_iff₀ hkdL]
        have : 0 ≤ p.ka * L0 := mul_nonneg (le_of_lt hka) hL0
        nlinarith
      linarith

private lemma rhA0_linear_in_S (p : KLK5Params) (hp : p.IsValid) (hmK : p.mK = 0) (S : ℝ) :
    let L0 := p.tL * inputFL1 p S 0 / p.δL
    let K0 := (p.mK + p.fKS * S) / p.δK
    rhA0 p L0 K0 =
      ((p.kd + p.δLK) * p.δKs + p.δLK * p.ka * p.tL * p.mL / p.δL) -
      ((p.k * p.fKS * (p.kd + p.δLK) - p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL) /
        (p.δK * p.CK)) * S := by
  rcases hp with ⟨_, _, _, _, hδL, hδK, _, _, _, _, _, hCK, _, _, _, _, _, _, _, _, _⟩
  have hδL_ne : p.δL ≠ 0 := ne_of_gt hδL
  have hδK_ne : p.δK ≠ 0 := ne_of_gt hδK
  have hCK_ne : p.CK ≠ 0 := ne_of_gt hCK
  dsimp only
  unfold rhA0 inputFL1
  rw [hmK]
  field_simp [hδL_ne, hδK_ne, hCK_ne]
  ring

theorem solution_analytical_inflammation_threshold_and_ad_shift :
    TargetAnalyticalInflammationThresholdAndADShift := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp hmK hden
    have hlin := rhA0_linear_in_S p hp hmK
    rcases hp with ⟨hka, hkd, _, _, hδL, hδK, hδLK, hδKs, _, _, htL, hCK, _, _, _, hmL, _, _, _, _, _⟩
    have hnum_pos : 0 < p.δK * p.CK * ((p.kd + p.δLK) * p.δKs + p.δLK * p.ka * p.tL * p.mL / p.δL) := by
      have ha : 0 < p.δK * p.CK := mul_pos hδK hCK
      have hb : 0 < (p.kd + p.δLK) * p.δKs := mul_pos (by linarith) hδKs
      have hc : 0 < p.δLK * p.ka * p.tL * p.mL / p.δL :=
        div_pos (mul_pos (mul_pos (mul_pos hδLK hka) htL) hmL) hδL
      exact mul_pos ha (by linarith)
    have hSpos : 0 < thresholdSPlusM1 p := div_pos hnum_pos hden
    refine ⟨hSpos, ?_⟩
    intro S
    dsimp only
    rw [hlin S]
    have hα_pos : 0 < (p.k * p.fKS * (p.kd + p.δLK) -
        p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL) / (p.δK * p.CK) :=
      div_pos hden (mul_pos hδK hCK)
    have hfac :
        ((p.kd + p.δLK) * p.δKs + p.δLK * p.ka * p.tL * p.mL / p.δL) -
          ((p.k * p.fKS * (p.kd + p.δLK) - p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL) /
            (p.δK * p.CK)) * S =
        ((p.k * p.fKS * (p.kd + p.δLK) - p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL) /
            (p.δK * p.CK)) * (thresholdSPlusM1 p - S) := by
      unfold thresholdSPlusM1
      have hden_ne : p.k * p.fKS * (p.kd + p.δLK) -
          p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL ≠ 0 := ne_of_gt hden
      have hKC_ne : p.δK * p.CK ≠ 0 := ne_of_gt (mul_pos hδK hCK)
      have hδL_ne : p.δL ≠ 0 := ne_of_gt hδL
      have hden_scaled_ne :
          (p.kd + p.δLK) * p.δL * p.k * p.fKS - p.δLK * p.ka * p.tL * p.δK * p.CK * p.fLS ≠ 0 := by
        intro hz
        apply hden_ne
        have : p.k * p.fKS * (p.kd + p.δLK) -
            p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL =
            ((p.kd + p.δLK) * p.δL * p.k * p.fKS - p.δLK * p.ka * p.tL * p.δK * p.CK * p.fLS) / p.δL := by
          field_simp [hδL_ne]
        rw [this, hz, zero_div]
      field_simp [hden_ne, hKC_ne, hδL_ne, hden_scaled_ne]
    rw [hfac]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_pos_iff_of_pos_left hα_pos]; constructor <;> intro h <;> linarith
    · rw [mul_eq_zero]; constructor
      · rintro (h | h)
        · linarith
        · linarith
      · intro h; exact Or.inr (by linarith)
    · rw [mul_neg_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
      · intro h; exact Or.inl ⟨hα_pos, by linarith⟩
  · intro p tL1 tL2 hp ht1 ht12
    dsimp only
    intro hden2
    rcases hp with ⟨hka, hkd, _, _, hδL, hδK, hδLK, hδKs, _, _, _, hCK, _, _, _, hmL, _, _, hfLS, _, _⟩
    have hden_le :
        p.k * p.fKS * (p.kd + p.δLK) - p.δK * p.CK * p.δLK * p.ka * tL2 * p.fLS / p.δL ≤
        p.k * p.fKS * (p.kd + p.δLK) - p.δK * p.CK * p.δLK * p.ka * tL1 * p.fLS / p.δL := by
      have hdiff :
          (p.δK * p.CK * p.δLK * p.ka * tL2 * p.fLS / p.δL) -
          (p.δK * p.CK * p.δLK * p.ka * tL1 * p.fLS / p.δL) =
          (p.δK * p.CK * p.δLK * p.ka * p.fLS / p.δL) * (tL2 - tL1) := by ring
      have hc : 0 ≤ p.δK * p.CK * p.δLK * p.ka * p.fLS / p.δL :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hδK) (le_of_lt hCK))
          (le_of_lt hδLK)) (le_of_lt hka)) hfLS) (le_of_lt hδL)
      nlinarith
    have hden1 : 0 < p.k * p.fKS * (p.kd + p.δLK) -
        p.δK * p.CK * p.δLK * p.ka * tL1 * p.fLS / p.δL := by linarith
    have hnum1_pos : 0 < p.δK * p.CK * ((p.kd + p.δLK) * p.δKs + p.δLK * p.ka * tL1 * p.mL / p.δL) := by
      have ha : 0 < p.δK * p.CK := mul_pos hδK hCK
      have hb : 0 < (p.kd + p.δLK) * p.δKs := mul_pos (by linarith) hδKs
      have hc : 0 < p.δLK * p.ka * tL1 * p.mL / p.δL :=
        div_pos (mul_pos (mul_pos (mul_pos hδLK hka) ht1) hmL) hδL
      exact mul_pos ha (by linarith)
    have hnum_lt :
        p.δK * p.CK * ((p.kd + p.δLK) * p.δKs + p.δLK * p.ka * tL1 * p.mL / p.δL) <
        p.δK * p.CK * ((p.kd + p.δLK) * p.δKs + p.δLK * p.ka * tL2 * p.mL / p.δL) := by
      have hc : 0 < p.δK * p.CK * (p.δLK * p.ka * p.mL / p.δL) :=
        mul_pos (mul_pos hδK hCK) (div_pos (mul_pos (mul_pos hδLK hka) hmL) hδL)
      have hdiff :
          p.δK * p.CK * ((p.kd + p.δLK) * p.δKs + p.δLK * p.ka * tL2 * p.mL / p.δL) -
          p.δK * p.CK * ((p.kd + p.δLK) * p.δKs + p.δLK * p.ka * tL1 * p.mL / p.δL) =
          (p.δK * p.CK * (p.δLK * p.ka * p.mL / p.δL)) * (tL2 - tL1) := by ring
      nlinarith
    unfold thresholdSPlusM1
    dsimp only
    rw [div_lt_div_iff₀ hden1 hden2]
    nlinarith
  · intro p k1 k2 hp _ hk12
    dsimp only
    intro hden1
    rcases hp with ⟨hka, hkd, _, _, hδL, hδK, hδLK, hδKs, _, _, htL, hCK, _, _, _, hmL, _, hfKS, _, _, _⟩
    have hden_lt' :
        k1 * p.fKS * (p.kd + p.δLK) - p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL <
        k2 * p.fKS * (p.kd + p.δLK) - p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL := by
      have hc : 0 < p.fKS * (p.kd + p.δLK) := mul_pos hfKS (by linarith)
      nlinarith
    have hden2 : 0 < k2 * p.fKS * (p.kd + p.δLK) -
        p.δK * p.CK * p.δLK * p.ka * p.tL * p.fLS / p.δL := by linarith
    have hnum_pos : 0 < p.δK * p.CK * ((p.kd + p.δLK) * p.δKs + p.δLK * p.ka * p.tL * p.mL / p.δL) := by
      have ha : 0 < p.δK * p.CK := mul_pos hδK hCK
      have hb : 0 < (p.kd + p.δLK) * p.δKs := mul_pos (by linarith) hδKs
      have hc : 0 < p.δLK * p.ka * p.tL * p.mL / p.δL :=
        div_pos (mul_pos (mul_pos (mul_pos hδLK hka) htL) hmL) hδL
      exact mul_pos ha (by linarith)
    unfold thresholdSPlusM1
    dsimp only
    rw [div_lt_div_iff₀ hden2 hden1]
    nlinarith

end BioProblems.Proofs.AtopicDermatitisKLK5Feedback
