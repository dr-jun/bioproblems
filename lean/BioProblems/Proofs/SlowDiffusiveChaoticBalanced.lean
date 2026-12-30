import BioProblems.Statements.SlowDiffusiveChaoticBalanced

/-!
# Proofs for Slow Diffusive Dynamics in a Chaotic Balanced Neural Network

Complete machine-checked Lean 4 proofs for Nimrod Shaham and Yoram Burak (2017),
*PLoS Computational Biology* 13(5): e1005505
(DOI:10.1371/journal.pcbi.1005505, PMC5432195, PMID:28459813).
-/

namespace BioProblems.SlowDiffusiveChaoticBalanced

/-! ## Helper: Explicit `4 x 4` determinant expansion -/

private lemma det_fin_four (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * M 2 2 * M 3 3 - M 1 1 * M 2 3 * M 3 2 -
               M 1 2 * M 2 1 * M 3 3 + M 1 2 * M 2 3 * M 3 1 +
               M 1 3 * M 2 1 * M 3 2 - M 1 3 * M 2 2 * M 3 1) -
      M 0 1 * (M 1 0 * M 2 2 * M 3 3 - M 1 0 * M 2 3 * M 3 2 -
               M 1 2 * M 2 0 * M 3 3 + M 1 2 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 2 - M 1 3 * M 2 2 * M 3 0) +
      M 0 2 * (M 1 0 * M 2 1 * M 3 3 - M 1 0 * M 2 3 * M 3 1 -
               M 1 1 * M 2 0 * M 3 3 + M 1 1 * M 2 3 * M 3 0 +
               M 1 3 * M 2 0 * M 3 1 - M 1 3 * M 2 1 * M 3 0) -
      M 0 3 * (M 1 0 * M 2 1 * M 3 2 - M 1 0 * M 2 2 * M 3 1 -
               M 1 1 * M 2 0 * M 3 2 + M 1 1 * M 2 2 * M 3 0 +
               M 1 2 * M 2 0 * M 3 1 - M 1 2 * M 2 1 * M 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    one_mul, neg_one_mul]
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32, hs2]
  norm_num
  ring

/-! ## Theorem 1: Linear mutual inhibition, 4-population balanced continuum, & Eq. `(9)`/`(15)` -/

theorem solution_linear_reciprocal_and_balanced_continuum :
    StatementLinearReciprocalAndBalancedContinuum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J tau E0 _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [linearInhibJac, mat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · ext i; fin_cases i <;>
        simp [linearInhibJac, mat2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · simp only [linearInhibW, mat2, Matrix.det_fin_two, Matrix.add_apply, Matrix.neg_apply,
        Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num; ring
    · intro hne1 hnem1 r
      have h1p : 1 + J ≠ 0 := by intro h; apply hnem1; linarith
      have h1m : 1 - J ≠ 0 := by intro h; apply hne1; linarith
      constructor
      · intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [linearInhibW, mat2, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        norm_num at h0 h1
        have hsub : (1 - J) * (r 0 - r 1) = 0 := by linarith
        have heq : r 0 = r 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h1m)
        have hr0 : r 0 = E0 / (1 + J) := by
          rw [eq_div_iff h1p]; linarith
        ext i; fin_cases i
        · simpa using hr0
        · simpa [heq] using hr0
      · intro hr
        rw [hr]
        ext i; fin_cases i <;>
          simp [linearInhibW, mat2] <;>
          field_simp [h1p] <;> ring
    · intro r
      constructor
      · intro h
        have h0 := congrFun h 0
        simp only [linearInhibW, mat2, Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
        norm_num at h0
        linarith
      · intro hsum
        ext i; fin_cases i <;>
          simp [linearInhibW, mat2] <;> linarith
  · intro JE JI Jtilde E0
    refine ⟨?_, ?_, ?_⟩
    · rw [det_fin_four]
      simp only [balancedLinMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    · intro hne1 hne2 m
      have hsum_ne : JE - JI + Jtilde ≠ 0 := by intro h; apply hne2; linarith
      have hdiff_ne : JE - JI - Jtilde ≠ 0 := by intro h; apply hne1; linarith
      constructor
      · intro hm
        have h0 := congrFun hm 0
        have h1 := congrFun hm 1
        have h2 := congrFun hm 2
        have h3 := congrFun hm 3
        simp only [balancedLinMat, balancedRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
        have hm1 : m 0 = JI * m 1 := by linarith
        have hm3 : m 2 = JI * m 3 := by linarith
        have hsub : (JE - JI - Jtilde) * (m 1 - m 3) = 0 := by
          have e1 : (JI - JE) * m 1 - Jtilde * m 3 = -E0 := by linarith
          have e2 : -Jtilde * m 1 + (JI - JE) * m 3 = -E0 := by linarith
          linarith
        have hm13 : m 1 = m 3 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hdiff_ne)
        have hm1_val : m 1 = E0 / (JE - JI + Jtilde) := by
          rw [eq_div_iff hsum_ne]
          rw [hm1, ← hm13] at h0
          linarith
        have hm0_val : m 0 = JI * E0 / (JE - JI + Jtilde) := by
          rw [hm1, hm1_val]; ring
        ext i; fin_cases i
        · simpa [balancedSymFP] using hm0_val
        · simpa [balancedSymFP] using hm1_val
        · simpa [balancedSymFP, hm3, hm13.symm, hm1.symm] using hm0_val
        · simpa [balancedSymFP, hm13.symm] using hm1_val
      · intro hm
        rw [hm]
        ext i; fin_cases i <;>
          simp [balancedLinMat, balancedSymFP, balancedRHS, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four] <;> field_simp [hsum_ne] <;> ring
    · intro hne hJI m
      have hdiff : JE - JI ≠ 0 := sub_ne_zero.mpr hne
      constructor
      · intro hm
        have h0 := congrFun hm 0
        have h1 := congrFun hm 1
        have h2 := congrFun hm 2
        have h3 := congrFun hm 3
        simp only [balancedLinMat, balancedRHS, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
        have hm1_eq : m 1 = m 0 / JI := by rw [eq_div_iff hJI]; linarith
        have hm3_eq : m 3 = -m 0 / JI + E0 / (JE - JI) := by
          have hlin : (JE - JI) * m 3 = E0 - (JE - JI) * (m 0 / JI) := by
            rw [← hm1_eq]; linarith
          have hdiv : m 3 = (E0 - (JE - JI) * (m 0 / JI)) / (JE - JI) := by
            rw [eq_div_iff hdiff]; linarith
          rw [hdiv]; field_simp [hdiff, hJI]; ring
        have hm2_eq : m 2 = -m 0 + JI * E0 / (JE - JI) := by
          have : m 2 = JI * m 3 := by linarith
          rw [this, hm3_eq]; field_simp [hdiff, hJI]
        ext i; fin_cases i
        · simp [balancedLine]
        · simpa [balancedLine] using hm1_eq
        · simpa [balancedLine] using hm2_eq
        · simpa [balancedLine] using hm3_eq
      · intro hm
        rw [hm]
        ext i; fin_cases i <;>
          simp [balancedLinMat, balancedLine, balancedRHS, Matrix.mulVec, dotProduct,
            Fin.sum_univ_four] <;> field_simp [hdiff, hJI] <;> ring
  · intro JE JI E0 x hJEI hJI1 _ hRatioLt1 hxPos hxLt
    have hJIpos : 0 < JI := by linarith
    have hm0_pos : 0 < balancedLine JE JI E0 x 0 := by simp [balancedLine]; exact hxPos
    have hm0_lt1 : balancedLine JE JI E0 x 0 < 1 := by simp [balancedLine]; linarith
    have hm1_pos : 0 < balancedLine JE JI E0 x 1 := by
      simp [balancedLine]; exact div_pos hxPos hJIpos
    have hm1_lt1 : balancedLine JE JI E0 x 1 < 1 := by
      simp [balancedLine]; rw [div_lt_one hJIpos]; linarith
    have hm2_pos : 0 < balancedLine JE JI E0 x 2 := by simp [balancedLine]; linarith
    have hm2_lt1 : balancedLine JE JI E0 x 2 < 1 := by simp [balancedLine]; linarith
    have hm3_eq : balancedLine JE JI E0 x 3 = balancedLine JE JI E0 x 2 / JI := by
      simp only [balancedLine, Matrix.cons_val]
      field_simp [ne_of_gt hJIpos, ne_of_gt hJEI]
    have hm3_pos : 0 < balancedLine JE JI E0 x 3 := by
      rw [hm3_eq]; exact div_pos hm2_pos hJIpos
    have hm3_lt1 : balancedLine JE JI E0 x 3 < 1 := by
      rw [hm3_eq, div_lt_one hJIpos]; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hm0_pos, hm0_lt1⟩
      · exact ⟨hm1_pos, hm1_lt1⟩
      · exact ⟨hm2_pos, hm2_lt1⟩
      · exact ⟨hm3_pos, hm3_lt1⟩
    · intro i; fin_cases i
      · change 0 < balancedLine JE JI E0 x 0 + JE ^ 2 * balancedLine JE JI E0 x 1 ∧
          0 < balancedLine JE JI E0 x 0 + JE ^ 2 * balancedLine JE JI E0 x 1 +
            (JE - JI) ^ 2 * balancedLine JE JI E0 x 3
        exact ⟨by positivity, by positivity⟩
      · change 0 < balancedLine JE JI E0 x 0 + JI ^ 2 * balancedLine JE JI E0 x 1 ∧
          0 < balancedLine JE JI E0 x 0 + JI ^ 2 * balancedLine JE JI E0 x 1
        exact ⟨by positivity, by positivity⟩
      · change 0 < balancedLine JE JI E0 x 2 + JE ^ 2 * balancedLine JE JI E0 x 3 ∧
          0 < balancedLine JE JI E0 x 2 + JE ^ 2 * balancedLine JE JI E0 x 3 +
            (JE - JI) ^ 2 * balancedLine JE JI E0 x 1
        exact ⟨by positivity, by positivity⟩
      · change 0 < balancedLine JE JI E0 x 2 + JI ^ 2 * balancedLine JE JI E0 x 3 ∧
          0 < balancedLine JE JI E0 x 2 + JI ^ 2 * balancedLine JE JI E0 x 3
        exact ⟨by positivity, by positivity⟩
    · simp only [varAllToAll, varSparseRandom, Matrix.cons_val_zero]; ring
    · intro m4 hm4
      simp only [varAllToAll, varSparseRandom, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      refine ⟨by ring, ?_⟩
      have hsq : 0 < (JE - JI) ^ 2 := sq_pos_of_pos hJEI
      nlinarith
  · refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [balancedSymFP] <;> norm_num
    · simp [varAllToAll]; norm_num
    · simp [varSparseRandom]; norm_num
  · intro K E0 hK hE0
    have hsqK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
    have hpr : ∀ i : Fin 4, extDrivePrintedEq9 K E0 i = 2 * Real.sqrt K * E0 := fun _ => by
      simp [extDrivePrintedEq9, extDriveExact, Fin.sum_univ_four]; ring
    refine ⟨hpr, ?_, ?_⟩
    · intro i hi
      rw [hpr i]
      have hex : extDriveExact K E0 i = Real.sqrt K * E0 := by
        simp [extDriveExact, hi]
      have hins : extDriveInsideSumI K E0 i = 4 * Real.sqrt K * E0 := by
        simp [extDriveInsideSumI, hex]; ring
      rw [hex, hins]
      exact ⟨by ring, by nlinarith, rfl⟩
    · intro i hi
      rw [hpr i]
      have hex : extDriveExact K E0 i = 0 := by
        rcases hi with rfl | rfl <;> simp [extDriveExact]
      rw [hex]
      exact ⟨by ring, by nlinarith⟩
  · refine ⟨?_, ⟨by norm_num, by norm_num⟩, ?_⟩
    · intro H m u alpha hsym hzero
      unfold meanFieldDriftExact at hzero
      unfold meanFieldDriftPrintedEq15
      have hneg : -u / Real.sqrt alpha = -(u / Real.sqrt alpha) := neg_div _ _
      rw [hneg, hsym] at hzero
      have hval : -m + H (u / Real.sqrt alpha) = 1 - 2 * m := by linarith
      refine ⟨hval, ?_⟩
      rw [hval]
      constructor <;> intro h <;> linarith
    · intro f11 f22 tau htau
      dsimp only
      unfold jacBlockTrace
      have htau0 : tau ≠ 0 := ne_of_gt htau
      have heq : (-f11 - 1) + (-f22 - 1) / tau =
          -((f11 - 1) + (f22 - 1) / tau) - 2 * (1 + 1 / tau) := by
        field_simp [htau0]; ring
      refine ⟨heq, ?_⟩
      intro hlt; linarith

/-! ## Theorem 2: Symmetric-fixed-point Jacobian, nullcline slope, & `lambda_-^-` erratum -/

private lemma quad_root_zero (a d bc D s : ℝ)
    (hD : (a - d) ^ 2 + 4 * bc = D) (hnn : 0 ≤ D) (hs : s ^ 2 = 1) :
    (a - ((1 / 2 : ℝ) * (a + d) + s * (1 / 2 : ℝ) * Real.sqrt D)) *
      (d - ((1 / 2 : ℝ) * (a + d) + s * (1 / 2 : ℝ) * Real.sqrt D)) - bc = 0 := by
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hnn
  have hcalc :
      (a - ((1 / 2 : ℝ) * (a + d) + s * (1 / 2 : ℝ) * Real.sqrt D)) *
        (d - ((1 / 2 : ℝ) * (a + d) + s * (1 / 2 : ℝ) * Real.sqrt D)) - bc =
      (1 / 4 : ℝ) * (s ^ 2 * Real.sqrt D ^ 2 - ((a - d) ^ 2 + 4 * bc)) := by ring
  rw [hcalc, hs, one_mul, hsq, hD, sub_self, mul_zero]

theorem solution_symmetric_jacobian_nullcline_and_lambda_erratum :
    StatementSymmetricJacobianNullclineAndLambdaErratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f11 f12 f14 f21 f22 tau lam htau
    have hchar : ∀ l : ℝ,
        (symJacobian f11 f12 f14 f21 f22 tau - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
        (jacBlockSym f11 f12 f14 f21 f22 tau - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det *
        (jacBlockAnti f11 f12 f14 f21 f22 tau - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det := fun l => by
      rw [det_fin_four]
      simp [symJacobian, jacBlockSym, jacBlockAnti, mat2, Matrix.det_fin_two]
      field_simp [htau]
      ring
    refine ⟨hchar lam, ?_⟩
    simpa using hchar 0
  · intro f11 f12 f14 f21 f22 tau htau
    refine ⟨?_, ?_⟩
    · intro hdisc
      have hD : ((f11 - 1) - (f22 - 1) / tau) ^ 2 + 4 * ((f12 + f14) * (f21 / tau)) =
          jacDisc f11 f12 f14 f21 f22 tau 1 := by
        unfold jacDisc; field_simp [htau]; ring
      constructor
      · simp only [jacBlockSym, jacEigEq39, jacBlockTrace, mat2, Matrix.det_fin_two,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        simpa [one_div] using quad_root_zero (f11 - 1) ((f22 - 1) / tau)
          ((f12 + f14) * (f21 / tau)) (jacDisc f11 f12 f14 f21 f22 tau 1) 1 hD hdisc (by norm_num)
      · simp only [jacBlockSym, jacEigEq39, jacBlockTrace, mat2, Matrix.det_fin_two,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        simpa [one_div] using quad_root_zero (f11 - 1) ((f22 - 1) / tau)
          ((f12 + f14) * (f21 / tau)) (jacDisc f11 f12 f14 f21 f22 tau 1) (-1) hD hdisc (by norm_num)
    · intro hdisc
      have hD : ((f11 - 1) - (f22 - 1) / tau) ^ 2 + 4 * ((f12 - f14) * (f21 / tau)) =
          jacDisc f11 f12 f14 f21 f22 tau (-1) := by
        unfold jacDisc; field_simp [htau]; ring
      constructor
      · simp only [jacBlockAnti, jacEigEq39, jacBlockTrace, mat2, Matrix.det_fin_two,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        simpa [one_div] using quad_root_zero (f11 - 1) ((f22 - 1) / tau)
          ((f12 - f14) * (f21 / tau)) (jacDisc f11 f12 f14 f21 f22 tau (-1)) 1 hD hdisc (by norm_num)
      · simp only [jacBlockAnti, jacEigEq39, jacBlockTrace, mat2, Matrix.det_fin_two,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
        simpa [one_div] using quad_root_zero (f11 - 1) ((f22 - 1) / tau)
          ((f12 - f14) * (f21 / tau)) (jacDisc f11 f12 f14 f21 f22 tau (-1)) (-1) hD hdisc (by norm_num)
  · intro f11 f12 f14 f21 f22 tau htau hf22 hf21 hdenom
    have h1mf22 : 1 - f22 ≠ 0 := by intro h; apply hf22; linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro dm1 dm2 dm3 dm4 heq1 heq2 heq4
      have hdm2 : dm2 = f21 / (1 - f22) * dm1 := by
        have : (1 - f22) * dm2 = f21 * dm1 := by linarith
        rw [div_mul_eq_mul_div, eq_div_iff h1mf22]; linarith
      have hdm4 : dm4 = f21 / (1 - f22) * dm3 := by
        have : (1 - f22) * dm4 = f21 * dm3 := by linarith
        rw [div_mul_eq_mul_div, eq_div_iff h1mf22]; linarith
      refine ⟨hdm2, hdm4, ?_⟩
      unfold nullclineSlopeEq42
      have hlin : (f11 * f22 - f12 * f21 + 1 - (f11 + f22)) * dm1 = (f14 * f21) * dm3 := by
        have hsub : (1 - f22) * ((1 - f11) * dm1 - f12 * dm2 - f14 * dm4) = 0 := by
          rw [show (1 - f11) * dm1 - f12 * dm2 - f14 * dm4 = 0 by linarith, mul_zero]
        have h1 : (1 - f22) * dm2 = f21 * dm1 := by linarith
        have h2 : (1 - f22) * dm4 = f21 * dm3 := by linarith
        linear_combination hsub + f12 * h1 + f14 * h2
      rw [div_mul_eq_mul_div, eq_div_iff hdenom]
      linarith
    · unfold nullclineSlopeEq42 critF14Eq43
      rw [div_eq_iff hdenom, eq_div_iff hf21]
      constructor <;> intro h <;> linarith
    · unfold critF14Eq43 jacBlockAnti mat2
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [eq_div_iff hf21]
      have hdet_eq : (f11 - 1) * ((f22 - 1) / tau) - (f12 - f14) * (f21 / tau) =
          (f14 * f21 - (f12 * f21 - 1 + f11 + f22 - f11 * f22)) / tau := by
        field_simp [htau]; ring
      rw [hdet_eq, div_eq_zero_iff]
      simp only [htau, or_false, sub_eq_zero]
    · unfold nullclineSlopeEq42 jacBlockSym mat2
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [div_eq_one_iff_eq hdenom]
      have hdet_eq : (f11 - 1) * ((f22 - 1) / tau) - (f12 + f14) * (f21 / tau) =
          ((f11 * f22 - f12 * f21 + 1 - (f11 + f22)) - f14 * f21) / tau := by
        field_simp [htau]; ring
      rw [hdet_eq, div_eq_zero_iff]
      simp only [htau, or_false, sub_eq_zero]
      constructor <;> intro h <;> linarith
  · intro f11 f12 f21 f22 tau htau hf22 hf21 hT
    dsimp only
    have h1mf22 : 1 - f22 ≠ 0 := by intro h; apply hf22; linarith
    have hTne : (f11 - 1) + (f22 - 1) / tau ≠ 0 := hT
    have hTtau : (f11 - 1) * tau + (f22 - 1) ≠ 0 := by
      intro h; apply hTne; field_simp [htau]; linarith
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [symJacobian, exactSlowRightVec, critF14Eq43, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four] <;>
        field_simp [htau, h1mf22, hf21] <;> ring
    · ext i; fin_cases i <;>
        simp [symJacobian, exactSlowLeftVec, critF14Eq43, jacBlockTrace, Matrix.mulVec,
          dotProduct, Fin.sum_univ_four] <;>
        field_simp [htau, hf21, hTne, hTtau] <;> ring
    · simp only [exactSlowLeftVec, exactSlowRightVec, critF14Eq43, jacBlockTrace, dotProduct,
        Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [htau, h1mf22, hf21, hTne, hTtau]
      ring
  · intro f11 f12 f21 f22 tau htau hf21
    dsimp only
    set T := jacBlockTrace f11 f22 tau
    have hdisc : jacDisc f11 f12 (critF14Eq43 f11 f12 f21 f22) f21 f22 tau (-1) = T ^ 2 := by
      unfold jacDisc critF14Eq43 T jacBlockTrace
      field_simp [htau, hf21]
      ring
    have heigP : jacEigEq39 f11 f12 (critF14Eq43 f11 f12 f21 f22) f21 f22 tau 1 (-1) =
        (T + |T|) / 2 := by
      unfold jacEigEq39
      rw [hdisc, Real.sqrt_sq_eq_abs]
      change (1 / 2 : ℝ) * T + 1 * (1 / 2 : ℝ) * |T| = (T + |T|) / 2
      ring
    have heigM : jacEigEq39 f11 f12 (critF14Eq43 f11 f12 f21 f22) f21 f22 tau (-1) (-1) =
        (T - |T|) / 2 := by
      unfold jacEigEq39
      rw [hdisc, Real.sqrt_sq_eq_abs]
      change (1 / 2 : ℝ) * T + (-1) * (1 / 2 : ℝ) * |T| = (T - |T|) / 2
      ring
    refine ⟨hdisc, heigP, heigM, ?_, ?_, ?_⟩
    · intro hTneg
      rw [heigP, heigM, abs_of_neg hTneg]
      exact ⟨by ring, by ring, by linarith⟩
    · rw [heigM]
      constructor
      · intro h0
        have habs : |T| = T := by linarith
        have := abs_nonneg T
        linarith
      · intro hTge
        rw [abs_of_nonneg hTge]; ring
    · intro hTpos
      rw [heigP, heigM, abs_of_pos hTpos]
      exact ⟨by ring, by linarith⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold critF14Eq43; norm_num
    · unfold jacBlockTrace; norm_num
    · unfold jacEigEq39 jacBlockTrace jacDisc
      have hsq : Real.sqrt (2601 / 16 : ℝ) = 51 / 4 := by
        rw [show (2601 / 16 : ℝ) = (51 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [hsq]
    · unfold jacEigEq39 jacBlockTrace jacDisc
      have hsq : Real.sqrt (2601 / 16 : ℝ) = 51 / 4 := by
        rw [show (2601 / 16 : ℝ) = (51 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num [hsq]
    · simp [jacBlockSym, mat2, Matrix.det_fin_two]; norm_num
    · unfold jacDisc; norm_num

/-! ## Theorem 3: Short-time diffusion `1/N` scaling & cross-covariance estimator errata -/

private lemma card_off_diag (n : ℕ) :
    ((Finset.univ.product Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card =
      n * (n - 1) := by
  set U := (Finset.univ : Finset (Fin n)).product (Finset.univ : Finset (Fin n))
  have hpart : (U.filter (fun p : Fin n × Fin n => p.1 = p.2)).card +
      (U.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).card = U.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
  have hU : U.card = n * n := by
    simp [U, Fintype.card_fin]
  have hdiag : (U.filter (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
    have heq : U.filter (fun p : Fin n × Fin n => p.1 = p.2) =
        (Finset.univ : Finset (Fin n)).image (fun i => (i, i)) := by
      ext ⟨a, b⟩
      simp [U, eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  rw [hdiag, hU] at hpart
  have hsub : n * (n - 1) = n * n - n := by
    cases n with
    | zero => simp
    | succ k => simp [Nat.mul_succ, Nat.succ_mul]
  omega

private lemma sum_ne_card_real (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (1 : ℝ) else 0) = (n : ℝ) * ((n : ℝ) - 1) := by
  have hinner : ∀ i : Fin n, (∑ j : Fin n, if i ≠ j then (1 : ℝ) else 0) = (n : ℝ) - 1 := fun i => by
    have hrew : (∑ j : Fin n, if i ≠ j then (1 : ℝ) else 0) =
        (∑ _j : Fin n, (1 : ℝ)) - (∑ j : Fin n, if i = j then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h]
    rw [hrew]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem solution_short_time_diffusion_and_estimator_errata :
    StatementShortTimeDiffusionAndEstimatorErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s1 s2 hs1 hs2
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> ring
  · intro N v0 q0 qdt hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    unfold shortTimeMSDDiag
    have hinner : ∀ i : Fin 4,
        (∑ k : Fin N, (v0 i) ^ 2 * (q0 i k + q0 i k - 2 * qdt i k)) =
          2 * (v0 i) ^ 2 * ((∑ k : Fin N, q0 i k) - (∑ k : Fin N, qdt i k)) := fun i => by
      rw [← Finset.mul_sum]
      have hsub : (∑ k : Fin N, (q0 i k + q0 i k - 2 * qdt i k)) =
          2 * ((∑ k : Fin N, q0 i k) - (∑ k : Fin N, qdt i k)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [hsub]; ring
    simp_rw [hinner]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [hN0]
  · intro a b tau hb htau
    have htau0 : tau ≠ 0 := ne_of_gt htau
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hpos : HasDerivAt (fun t => a + b * Real.exp (-t / tau)) (-(b / tau)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => -t / tau) (-1 / tau) 0 :=
          (hasDerivAt_id (0 : ℝ)).neg.div_const tau
        have h3 := (h1.exp.const_mul b).const_add a
        have hval : b * (Real.exp (-0 / tau) * (-1 / tau)) = -(b / tau) := by
          rw [neg_zero, zero_div, Real.exp_zero, one_mul]; field_simp [htau0]
        rwa [hval] at h3
      refine hpos.hasDerivWithinAt.congr (fun t ht => ?_) ?_
      · unfold expAutocorr
        rw [abs_of_pos ht]
      · unfold expAutocorr
        simp
    · have hneg : HasDerivAt (fun t => a + b * Real.exp (t / tau)) (b / tau) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => t / tau) (1 / tau) 0 :=
          (hasDerivAt_id (0 : ℝ)).div_const tau
        have h3 := (h1.exp.const_mul b).const_add a
        have hval : b * (Real.exp (0 / tau) * (1 / tau)) = b / tau := by
          rw [zero_div, Real.exp_zero, one_mul]; field_simp [htau0]
        rwa [hval] at h3
      refine hneg.hasDerivWithinAt.congr (fun t ht => ?_) ?_
      · unfold expAutocorr
        rw [abs_of_neg ht, neg_neg]
      · unfold expAutocorr
        simp
    · rw [neg_neg]; exact div_pos hb htau
    · exact neg_lt_zero.mpr (div_pos hb htau)
  · intro N v0 qDerivPos hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
    unfold shortTimeSlopeEq28
    field_simp [hN0]
  · intro N C hN2
    have hN0 : (N : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hNm1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    unfold pairCovAvgExact
    have hsplit : (∑ k : Fin N, ∑ l : Fin N, C k l) =
        (∑ k : Fin N, C k k) + (∑ k : Fin N, ∑ l : Fin N, if k ≠ l then C k l else 0) := by
      have hrow : ∀ k : Fin N, (∑ l : Fin N, C k l) =
          C k k + (∑ l : Fin N, if k ≠ l then C k l else 0) := fun k => by
        have hadd : (∑ l : Fin N, if k = l then C k l else 0) +
            (∑ l : Fin N, if k ≠ l then C k l else 0) = ∑ l : Fin N, C k l := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => by by_cases h : k = l <;> simp [h]
        have hdiag : (∑ l : Fin N, if k = l then C k l else 0) = C k k := by simp
        linarith
      simp_rw [hrow, Finset.sum_add_distrib]
    rw [hsplit]
    field_simp [hN0, hNm1]
  · intro n C hn2
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hnm1 : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have hdouble : pairCovAvgPrintedEq20 C = 2 * pairCovAvgExact C := by
      unfold pairCovAvgPrintedEq20 pairCovAvgExact
      field_simp [hn0, hnm1]
    refine ⟨hdouble, ?_, ?_⟩
    · intro hsym
      have hsum2 : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then C i j else 0) =
          2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then C i j else 0) := by
        have hpart : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then C i j else 0) =
            (∑ i : Fin n, ∑ j : Fin n, if i < j then C i j else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if j < i then C i j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rcases lt_trichotomy i j with hlt | heq | hgt
          · simp [ne_of_lt hlt, hlt, not_lt.mpr (le_of_lt hlt)]
          · simp [heq]
          · simp [ne_of_gt hgt, hgt, not_lt.mpr (le_of_lt hgt)]
        have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then C i j else 0) =
            (∑ i : Fin n, ∑ j : Fin n, if i < j then C i j else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hsym j i]
        linarith
      have hunord : pairCovAvgUnordered C = pairCovAvgExact C := by
        unfold pairCovAvgUnordered pairCovAvgExact
        rw [hsum2]
        field_simp [hn0, hnm1]
      exact ⟨hunord, by rw [hdouble, hunord]⟩
    · intro c
      have hconst : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then c else 0) =
          c * ((n : ℝ) * ((n : ℝ) - 1)) := by
        have hrew : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then c else 0) =
            c * (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hrew, sum_ne_card_real]
      have hex : pairCovAvgExact (fun (_ _ : Fin n) => c) = c := by
        unfold pairCovAvgExact
        rw [hconst]
        field_simp [hn0, hnm1]
      have hpr : pairCovAvgPrintedEq20 (fun (_ _ : Fin n) => c) = 2 * c := by
        unfold pairCovAvgPrintedEq20
        rw [hconst]
        field_simp [hn0, hnm1]
      refine ⟨hex, hpr, ?_⟩
      intro hc
      rw [hpr]
      intro h; apply hc; linarith
  · refine ⟨?_, by norm_num, by norm_num⟩
    rw [card_off_diag 50]
  · intro M m _ hgt hneg
    have habs : |m| = -m := abs_of_neg hneg
    refine ⟨by linarith, ?_, ?_⟩
    · intro a ha1 ha2
      rw [habs] at ha1
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [Int.card_Icc]
      omega
  · refine ⟨?_, ?_⟩
    · intro dt tau1 tau2 hdt htau1 htau2
      have hratio1 : 0 < dt / tau1 := div_pos hdt htau1
      have hratio2 : 0 < dt / tau2 := div_pos hdt htau2
      have hlt1 : Real.exp (-dt / tau1) < 1 := by
        rw [neg_div, Real.exp_lt_one_iff]; linarith
      have hpos1 : 0 < poissonUpdateProb dt tau1 := by
        unfold poissonUpdateProb; linarith
      have hlt_lin1 : poissonUpdateProb dt tau1 < dt / tau1 := by
        unfold poissonUpdateProb
        have hne : -dt / tau1 ≠ 0 := by rw [neg_div]; exact neg_ne_zero.mpr (ne_of_gt hratio1)
        have h := Real.add_one_lt_exp hne
        rw [neg_div] at h ⊢
        linarith
      have hlt_lin2 : poissonUpdateProb dt tau2 < dt / tau2 := by
        unfold poissonUpdateProb
        have hne : -dt / tau2 ≠ 0 := by rw [neg_div]; exact neg_ne_zero.mpr (ne_of_gt hratio2)
        have h := Real.add_one_lt_exp hne
        rw [neg_div] at h ⊢
        linarith
      have hpos2 : 0 < poissonUpdateProb dt tau2 := by
        unfold poissonUpdateProb
        have : Real.exp (-dt / tau2) < 1 := by rw [neg_div, Real.exp_lt_one_iff]; linarith
        linarith
      refine ⟨hpos1, hlt_lin1, ?_, ?_⟩
      · calc poissonUpdateProb dt tau1 * poissonUpdateProb dt tau2
            < (dt / tau1) * (dt / tau2) := mul_lt_mul'' hlt_lin1 hlt_lin2 (le_of_lt hpos1) (le_of_lt hpos2)
          _ = dt ^ 2 / (tau1 * tau2) := by ring
      · have h1 : HasDerivAt (fun t : ℝ => -t / tau1) (-1 / tau1) 0 :=
          (hasDerivAt_id (0 : ℝ)).neg.div_const tau1
        have h3 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
        have hval : 0 - Real.exp (-0 / tau1) * (-1 / tau1) = 1 / tau1 := by
          rw [neg_zero, zero_div, Real.exp_zero, one_mul]; ring
        rw [hval] at h3
        exact h3
    · intro dt hdt
      have hdt0 : dt ≠ 0 := ne_of_gt hdt
      exact ⟨by ring, by field_simp [hdt0]; norm_num⟩

/-! ## Theorem 4: Noise-covariance inversion & Eq. `(31)` commutator sign erratum -/

theorem solution_noise_covariance_inversion_and_eq31_sign_erratum :
    StatementNoiseCovarianceInversionAndEq31SignErratum := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n B1 C C' C''
    unfold noiseCovPrintedEq31Op noiseCovExactOp
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · intro B1 C C' C''
    unfold noiseCovPrintedEq31Op noiseCovExactOp
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_one]
    ring
  · intro n w B1 SRe SIm
    refine ⟨?_, ?_⟩
    · simp [psdExactRe, sub_mul, smul_smul, ← sq, smul_sub]
      abel
    · simp [psdExactIm, sub_mul, smul_smul, ← sq, smul_sub]
      abel
  · intro n B1 C
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold noiseCovExactOp
      rw [Matrix.mul_assoc B1 C B1.transpose]
      abel
    · unfold noiseCovExactOp
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_neg,
        Matrix.neg_mul, Matrix.zero_apply, Matrix.mul_assoc]
      ring
    · unfold noiseCovPrintedEq31Op
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_assoc]
      ring
    · unfold noiseCovPrintedEq31Op
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        Matrix.mul_neg, Matrix.neg_mul, smul_eq_mul, Matrix.mul_assoc]
      ring
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [eiCounterexampleB1, mat2, Matrix.trace_fin_two]; norm_num
    · simp [eiCounterexampleB1, mat2, Matrix.det_fin_two]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [eiCounterexampleSig, mat2]
    · simp [eiCounterexampleSig, mat2]
    · simp [eiCounterexampleSig, mat2, Matrix.det_fin_two]; norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [eiCounterexampleB1, eiCounterexampleSig, mat2, Matrix.add_apply,
          Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one];
         norm_num)
    · unfold noiseCovExactOp
      rw [Matrix.mul_assoc]
      abel
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [noiseCovPrintedEq31Op, eiCounterexampleB1, eiCounterexampleSig, mat2,
          Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one];
         norm_num)
    · simp [mat2, Matrix.trace_fin_two]; norm_num
    · intro v hv
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hv
        ext i; fin_cases i <;> [exact hall.1; exact hall.2]
      have hq : dotProduct v ((mat2 8 (-2) 10 4).mulVec v) =
          4 * (v 0 + v 1) ^ 2 + 4 * (v 0) ^ 2 := by
        simp only [mat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hq]
      rcases hne with h0 | h1
      · have hpos : 0 < 4 * (v 0) ^ 2 := by positivity
        have hnn : 0 ≤ 4 * (v 0 + v 1) ^ 2 := by positivity
        linarith
      · by_cases h0 : v 0 = 0
        · rw [h0]
          have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
          nlinarith
        · have hpos : 0 < 4 * (v 0) ^ 2 := by positivity
          have hnn : 0 ≤ 4 * (v 0 + v 1) ^ 2 := by positivity
          linarith

/-! ## Theorem 5: Wiener-Khinchin Bochner integral, OU MSD bridge, & `1/N` SNR scaling -/

private lemma integral_Iic_exp_mul (c a : ℝ) (ha : 0 < a) :
    ∫ s in Set.Iic (0 : ℝ), c * Real.exp (a * s) = c / a := by
  have hF : ∀ x ∈ Set.Iio (0 : ℝ),
      HasDerivAt (fun s => (c / a) * Real.exp (a * s)) (c * Real.exp (a * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun s : ℝ => a * s) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun s : ℝ => (c / a) * Real.exp (a * s))
        ((c / a) * (Real.exp (a * x) * a)) x := h1.exp.const_mul (c / a)
    convert h2 using 1
    field_simp [ne_of_gt ha]
  have hcont : ContinuousWithinAt (fun s => (c / a) * Real.exp (a * s)) (Set.Iic 0) 0 :=
    (Continuous.const_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)) _).continuousWithinAt
  have hint : MeasureTheory.IntegrableOn (fun s => c * Real.exp (a * s)) (Set.Iic 0) MeasureTheory.volume :=
    (integrableOn_exp_mul_Iic ha 0).const_mul c
  have htend : Filter.Tendsto (fun s => (c / a) * Real.exp (a * s)) Filter.atBot (nhds 0) := by
    have hmul : Filter.Tendsto (fun s : ℝ => a * s) Filter.atBot Filter.atBot :=
      Filter.Tendsto.const_mul_atBot ha Filter.tendsto_id
    have hexp : Filter.Tendsto (fun s : ℝ => Real.exp (a * s)) Filter.atBot (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa [mul_zero] using hexp.const_mul (c / a)
  have hval := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto hcont hF hint htend
  simpa [mul_zero, Real.exp_zero, mul_one, sub_zero] using hval

private lemma integral_Ioi_exp_neg_mul (c a t : ℝ) (ha : 0 < a) :
    ∫ s in Set.Ioi t, c * Real.exp (-a * s) = (c / a) * Real.exp (-a * t) := by
  have hF : ∀ x ∈ Set.Ioi t,
      HasDerivAt (fun s => -(c / a) * Real.exp (-a * s)) (c * Real.exp (-a * x)) x := fun x _ => by
    have h1 : HasDerivAt (fun s : ℝ => -a * s) (-a) x := by
      simpa using (hasDerivAt_id x).const_mul (-a)
    have h2 : HasDerivAt (fun s : ℝ => -(c / a) * Real.exp (-a * s))
        (-(c / a) * (Real.exp (-a * x) * (-a))) x := h1.exp.const_mul (-(c / a))
    convert h2 using 1
    field_simp [ne_of_gt ha]
  have hcont : ContinuousWithinAt (fun s => -(c / a) * Real.exp (-a * s)) (Set.Ici t) t :=
    (Continuous.const_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)) _).continuousWithinAt
  have hint : MeasureTheory.IntegrableOn (fun s => c * Real.exp (-a * s)) (Set.Ioi t) MeasureTheory.volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) t).const_mul c
  have htend : Filter.Tendsto (fun s => -(c / a) * Real.exp (-a * s)) Filter.atTop (nhds 0) := by
    have hmul : Filter.Tendsto (fun s : ℝ => -a * s) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) Filter.tendsto_id
    have hexp : Filter.Tendsto (fun s : ℝ => Real.exp (-a * s)) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hmul
    simpa [mul_zero] using hexp.const_mul (-(c / a))
  have hval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hF hint htend
  simpa [zero_sub, neg_mul, neg_neg] using hval

private lemma wienerKhinchin_split (mu gamma A0 t : ℝ) (hmu : 0 < mu) (hgamma : 0 < gamma)
    (ht : 0 ≤ t) :
    ∫ s : ℝ, Real.exp (-mu * |s|) * (A0 * Real.exp (-gamma * |t - s|)) =
      (A0 * Real.exp (-gamma * t)) / (mu + gamma) +
      (∫ s in (0 : ℝ)..t, (A0 * Real.exp (-gamma * t)) * Real.exp ((gamma - mu) * s)) +
      (A0 * Real.exp (-mu * t)) / (mu + gamma) := by
  set f : ℝ → ℝ := fun s => Real.exp (-mu * |s|) * (A0 * Real.exp (-gamma * |t - s|))
  set g1 : ℝ → ℝ := fun s => (A0 * Real.exp (-gamma * t)) * Real.exp ((mu + gamma) * s)
  set g2 : ℝ → ℝ := fun s => (A0 * Real.exp (-gamma * t)) * Real.exp ((gamma - mu) * s)
  set g3 : ℝ → ℝ := fun s => (A0 * Real.exp (gamma * t)) * Real.exp (-(mu + gamma) * s)
  have h1_eq : Set.EqOn f g1 (Set.Iic 0) := fun s hs => by
    have hs0 : s ≤ 0 := hs
    have hts : 0 ≤ t - s := by linarith
    simp only [f, g1, abs_of_nonpos hs0, abs_of_nonneg hts]
    rw [show A0 * Real.exp (-gamma * t) * Real.exp ((mu + gamma) * s) =
        A0 * (Real.exp (-gamma * t) * Real.exp ((mu + gamma) * s)) by ring,
        ← Real.exp_add,
        show Real.exp (-mu * -s) * (A0 * Real.exp (-gamma * (t - s))) =
        A0 * (Real.exp (-mu * -s) * Real.exp (-gamma * (t - s))) by ring,
        ← Real.exp_add]
    congr 2; ring
  have h2_eq : Set.EqOn f g2 (Set.Ioc 0 t) := fun s hs => by
    have hs0 : 0 ≤ s := le_of_lt hs.1
    have hts : 0 ≤ t - s := by linarith [hs.2]
    simp only [f, g2, abs_of_nonneg hs0, abs_of_nonneg hts]
    rw [show A0 * Real.exp (-gamma * t) * Real.exp ((gamma - mu) * s) =
        A0 * (Real.exp (-gamma * t) * Real.exp ((gamma - mu) * s)) by ring,
        ← Real.exp_add,
        show Real.exp (-mu * s) * (A0 * Real.exp (-gamma * (t - s))) =
        A0 * (Real.exp (-mu * s) * Real.exp (-gamma * (t - s))) by ring,
        ← Real.exp_add]
    congr 2; ring
  have h3_eq : Set.EqOn f g3 (Set.Ioi t) := fun s hs => by
    have hst : t < s := hs
    have hs0 : 0 ≤ s := by linarith
    have hts : t - s ≤ 0 := by linarith
    simp only [f, g3, abs_of_nonneg hs0, abs_of_nonpos hts]
    rw [show A0 * Real.exp (gamma * t) * Real.exp (-(mu + gamma) * s) =
        A0 * (Real.exp (gamma * t) * Real.exp (-(mu + gamma) * s)) by ring,
        ← Real.exp_add,
        show Real.exp (-mu * s) * (A0 * Real.exp (-gamma * -(t - s))) =
        A0 * (Real.exp (-mu * s) * Real.exp (-gamma * -(t - s))) by ring,
        ← Real.exp_add]
    congr 2; ring
  have hint_g1 : MeasureTheory.IntegrableOn g1 (Set.Iic 0) MeasureTheory.volume :=
    (integrableOn_exp_mul_Iic (by linarith : 0 < mu + gamma) 0).const_mul _
  have hint_g2 : MeasureTheory.IntegrableOn g2 (Set.Ioc 0 t) MeasureTheory.volume :=
    (Continuous.const_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)) _).integrableOn_Ioc
  have hint_g3 : MeasureTheory.IntegrableOn g3 (Set.Ioi t) MeasureTheory.volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(mu + gamma) < 0) t).const_mul _
  have hint_f1 : MeasureTheory.IntegrableOn f (Set.Iic 0) MeasureTheory.volume :=
    hint_g1.congr_fun h1_eq.symm measurableSet_Iic
  have hint_f2 : MeasureTheory.IntegrableOn f (Set.Ioc 0 t) MeasureTheory.volume :=
    hint_g2.congr_fun h2_eq.symm measurableSet_Ioc
  have hint_f3 : MeasureTheory.IntegrableOn f (Set.Ioi t) MeasureTheory.volume :=
    hint_g3.congr_fun h3_eq.symm measurableSet_Ioi
  have hunion : Set.Ioc 0 t ∪ Set.Ioi t = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi ht
  have hint_fpos : MeasureTheory.IntegrableOn f (Set.Ioi 0) MeasureTheory.volume := by
    rw [← hunion]; exact hint_f2.union hint_f3
  have hcompl : (Set.Iic (0 : ℝ))ᶜ = Set.Ioi 0 := Set.compl_Iic
  have hint_all : MeasureTheory.Integrable f MeasureTheory.volume := by
    rw [← MeasureTheory.integrableOn_univ, ← Set.union_compl_self (Set.Iic (0 : ℝ)), hcompl]
    exact hint_f1.union hint_fpos
  have hdisj : Disjoint (Set.Ioc 0 t) (Set.Ioi t) :=
    Set.disjoint_left.mpr fun s hs1 hs2 => not_lt.mpr hs1.2 hs2
  have hsplit1 := MeasureTheory.integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hint_all
  rw [hcompl] at hsplit1
  rw [← hsplit1, ← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_f2 hint_f3]
  have hI1 : ∫ s in Set.Iic (0 : ℝ), f s = (A0 * Real.exp (-gamma * t)) / (mu + gamma) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic h1_eq]
    exact integral_Iic_exp_mul (A0 * Real.exp (-gamma * t)) (mu + gamma) (by linarith)
  have hI2 : ∫ s in Set.Ioc (0 : ℝ) t, f s = ∫ s in (0 : ℝ)..t, g2 s := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h2_eq,
      intervalIntegral.integral_of_le ht]
  have hI3 : ∫ s in Set.Ioi t, f s = (A0 * Real.exp (-mu * t)) / (mu + gamma) := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi h3_eq,
      integral_Ioi_exp_neg_mul (A0 * Real.exp (gamma * t)) (mu + gamma) t (by linarith)]
    rw [div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hI1, hI2, hI3]
  ring

theorem solution_wiener_khinchin_ou_and_diffusivity_scaling :
    StatementWienerKhinchinOUAndDiffusivityScaling := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro mu gamma A0 t hmu hgamma hne ht
    unfold wienerKhinchinExpIntegral wienerKhinchinExpClosed
    rw [wienerKhinchin_split mu gamma A0 t hmu hgamma ht]
    have hgm : gamma - mu ≠ 0 := sub_ne_zero.mpr hne
    have hI2 : (∫ s in (0 : ℝ)..t, (A0 * Real.exp (-gamma * t)) * Real.exp ((gamma - mu) * s)) =
        (A0 * Real.exp (-gamma * t) / (gamma - mu)) * (Real.exp ((gamma - mu) * t) - 1) := by
      have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun s => (A0 * Real.exp (-gamma * t) / (gamma - mu)) *
              Real.exp ((gamma - mu) * s))
            ((A0 * Real.exp (-gamma * t)) * Real.exp ((gamma - mu) * x)) x := fun x _ => by
        have h1 : HasDerivAt (fun s : ℝ => (gamma - mu) * s) (gamma - mu) x := by
          simpa using (hasDerivAt_id x).const_mul (gamma - mu)
        have h2 := h1.exp.const_mul (A0 * Real.exp (-gamma * t) / (gamma - mu))
        have hval : A0 * Real.exp (-gamma * t) / (gamma - mu) *
            (Real.exp ((gamma - mu) * x) * (gamma - mu)) =
            A0 * Real.exp (-gamma * t) * Real.exp ((gamma - mu) * x) := by
          rw [mul_comm (Real.exp ((gamma - mu) * x)), ← mul_assoc, div_mul_cancel₀ _ hgm]
        rwa [hval] at h2
      have hint : IntervalIntegrable
          (fun s => (A0 * Real.exp (-gamma * t)) * Real.exp ((gamma - mu) * s))
          MeasureTheory.volume 0 t :=
        (Continuous.const_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)) _).intervalIntegrable 0 t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp only [mul_zero, Real.exp_zero, mul_one]
      ring
    rw [hI2, abs_of_nonneg ht]
    have hexp_prod : Real.exp (-gamma * t) * Real.exp ((gamma - mu) * t) = Real.exp (-mu * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsum_ne : mu + gamma ≠ 0 := by linarith
    have hdiff2_ne : gamma ^ 2 - mu ^ 2 ≠ 0 := by
      rw [show gamma ^ 2 - mu ^ 2 = (gamma - mu) * (gamma + mu) by ring]
      exact mul_ne_zero hgm (by linarith)
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hrew : (A0 * Real.exp (-gamma * t) / (gamma - mu)) * (Real.exp ((gamma - mu) * t) - 1) =
        A0 * (Real.exp (-mu * t) - Real.exp (-gamma * t)) / (gamma - mu) := by
      calc (A0 * Real.exp (-gamma * t) / (gamma - mu)) * (Real.exp ((gamma - mu) * t) - 1)
          = (A0 * (Real.exp (-gamma * t) * Real.exp ((gamma - mu) * t)) -
              A0 * Real.exp (-gamma * t)) / (gamma - mu) := by ring
        _ = _ := by rw [hexp_prod]; ring
    rw [hrew]
    field_simp [hmu0, hgm, hsum_ne, hdiff2_ne]
    ring
  · intro mu gamma A0 hmu hgamma hne
    unfold wienerKhinchinExpClosed
    simp only [abs_zero, mul_zero, Real.exp_zero, mul_one]
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hgm : gamma - mu ≠ 0 := sub_ne_zero.mpr hne
    have hsum_ne : gamma + mu ≠ 0 := by linarith
    have hdiff2_ne : gamma ^ 2 - mu ^ 2 ≠ 0 := by
      rw [show gamma ^ 2 - mu ^ 2 = (gamma - mu) * (gamma + mu) by ring]
      exact mul_ne_zero hgm hsum_ne
    field_simp [hmu0, hsum_ne, hdiff2_ne]
    ring
  · intro mu A0 t hmu ht
    unfold wienerKhinchinExpIntegral wienerKhinchinExpResonant
    rw [wienerKhinchin_split mu mu A0 t hmu hmu ht]
    have hI2 : (∫ s in (0 : ℝ)..t, (A0 * Real.exp (-mu * t)) * Real.exp ((mu - mu) * s)) =
        t * (A0 * Real.exp (-mu * t)) := by
      simp [sub_self, zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hI2, abs_of_nonneg ht]
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    field_simp [hmu0]
    ring
  · intro mu D t hmu _ _
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hev : (fun gamma => wienerKhinchinExpClosed mu gamma (D * gamma) t) =ᶠ[Filter.atTop]
        (fun gamma => (D / mu) * Real.exp (-mu * |t|) * (1 / (1 - mu ^ 2 / gamma ^ 2)) -
          (D * (1 / gamma) / (1 - mu ^ 2 / gamma ^ 2)) * Real.exp (-gamma * |t|)) := by
      filter_upwards [Filter.eventually_gt_atTop mu] with gamma hgt
      have hgp : 0 < gamma := lt_trans hmu hgt
      have hg0 : gamma ≠ 0 := ne_of_gt hgp
      have hdiff : gamma ^ 2 - mu ^ 2 ≠ 0 := by
        have : mu ^ 2 < gamma ^ 2 := pow_lt_pow_left₀ hgt (le_of_lt hmu) (by norm_num)
        linarith
      have h1m : 1 - mu ^ 2 / gamma ^ 2 ≠ 0 := by
        rw [show 1 - mu ^ 2 / gamma ^ 2 = (gamma ^ 2 - mu ^ 2) / gamma ^ 2 by field_simp [hg0]]
        exact div_ne_zero hdiff (pow_ne_zero 2 hg0)
      unfold wienerKhinchinExpClosed
      field_simp [hmu0, hg0, hdiff, h1m]
    rw [Filter.tendsto_congr' hev]
    have hinv : Filter.Tendsto (fun gamma : ℝ => (1 : ℝ) / gamma) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hinv2 : Filter.Tendsto (fun gamma : ℝ => mu ^ 2 / gamma ^ 2) Filter.atTop (nhds 0) := by
      have hsq : Filter.Tendsto (fun gamma : ℝ => gamma ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop hsq
    have hden : Filter.Tendsto (fun gamma : ℝ => 1 - mu ^ 2 / gamma ^ 2) Filter.atTop (nhds 1) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv2
    have hterm1 : Filter.Tendsto
        (fun gamma : ℝ => (D / mu) * Real.exp (-mu * |t|) * (1 / (1 - mu ^ 2 / gamma ^ 2)))
        Filter.atTop (nhds (ouAutocov mu D t)) := by
      have h1 : Filter.Tendsto (fun gamma : ℝ => 1 / (1 - mu ^ 2 / gamma ^ 2))
          Filter.atTop (nhds (1 / 1)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
      simpa [ouAutocov, div_one, mul_one] using h1.const_mul ((D / mu) * Real.exp (-mu * |t|))
    have hcoef2 : Filter.Tendsto
        (fun gamma : ℝ => D * (1 / gamma) / (1 - mu ^ 2 / gamma ^ 2))
        Filter.atTop (nhds 0) := by
      have hnum : Filter.Tendsto (fun gamma : ℝ => D * (1 / gamma)) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using hinv.const_mul D
      have hdiv : Filter.Tendsto (fun gamma : ℝ => D * (1 / gamma) / (1 - mu ^ 2 / gamma ^ 2))
          Filter.atTop (nhds (0 / 1)) := hnum.div hden (by norm_num)
      rwa [zero_div] at hdiv
    have hterm2 : Filter.Tendsto
        (fun gamma : ℝ => (D * (1 / gamma) / (1 - mu ^ 2 / gamma ^ 2)) * Real.exp (-gamma * |t|))
        Filter.atTop (nhds 0) := by
      by_cases ht0 : t = 0
      · subst ht0
        simpa [abs_zero, mul_zero, Real.exp_zero, mul_one] using hcoef2
      · have htpos : 0 < |t| := abs_pos.mpr ht0
        have hexp : Filter.Tendsto (fun gamma : ℝ => Real.exp (-gamma * |t|)) Filter.atTop (nhds 0) := by
          have hmul : Filter.Tendsto (fun gamma : ℝ => -|t| * gamma) Filter.atTop Filter.atBot :=
            Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr htpos) Filter.tendsto_id
          have hexp' : Filter.Tendsto (fun gamma : ℝ => Real.exp (-|t| * gamma)) Filter.atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp hmul
          convert hexp' using 1
          ext gamma; congr 1; ring
        simpa [mul_zero] using hcoef2.mul hexp
    simpa [sub_zero] using hterm1.sub hterm2
  · intro mu D dt hmu _ hdt
    have huncond : ouUncondMSD mu D dt = (2 * D / mu) * (1 - Real.exp (-mu * dt)) := by
      unfold ouUncondMSD ouAutocov
      rw [abs_zero, abs_of_nonneg hdt, mul_zero, Real.exp_zero]
      ring
    refine ⟨huncond, ?_⟩
    rw [huncond]
    have h2e : Real.exp (-2 * mu * dt) = (Real.exp (-mu * dt)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [h2e]
    field_simp [ne_of_gt hmu]
    ring
  · intro mu D hmu _
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hd : HasDerivAt (fun dt => (2 * D / mu) * (1 - Real.exp (-mu * dt))) (2 * D) 0 := by
        have h1 : HasDerivAt (fun dt : ℝ => -mu * dt) (-mu) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-mu)
        have h2 : HasDerivAt (fun dt : ℝ => 1 - Real.exp (-mu * dt))
            (0 - (Real.exp (-mu * 0) * (-mu))) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
        have h3 := h2.const_mul (2 * D / mu)
        have hval : 2 * D / mu * (0 - Real.exp (-mu * 0) * -mu) = 2 * D := by
          rw [mul_zero, Real.exp_zero, one_mul, zero_sub, neg_neg, div_mul_cancel₀ _ hmu0]
        rwa [hval] at h3
      refine hd.hasDerivWithinAt.congr (fun dt hdt => ?_) ?_
      · unfold ouUncondMSD ouAutocov
        rw [abs_zero, abs_of_pos hdt, mul_zero, Real.exp_zero]; ring
      · unfold ouUncondMSD ouAutocov
        simp [abs_zero, mul_zero, Real.exp_zero]
    · have hd : HasDerivAt (ouCondMSD mu D 0) (2 * D) 0 := by
        have hrew : ouCondMSD mu D 0 = fun dt => (D / mu) * (1 - Real.exp (-2 * mu * dt)) := by
          ext dt; unfold ouCondMSD; ring
        rw [hrew]
        have h1 : HasDerivAt (fun dt : ℝ => -2 * mu * dt) (-2 * mu) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 * mu)
        have h2 : HasDerivAt (fun dt : ℝ => 1 - Real.exp (-2 * mu * dt))
            (0 - (Real.exp (-2 * mu * 0) * (-2 * mu))) 0 :=
          (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp
        have h3 := h2.const_mul (D / mu)
        have hval : D / mu * (0 - Real.exp (-2 * mu * 0) * (-2 * mu)) = 2 * D := by
          rw [mul_zero, Real.exp_zero, one_mul]
          field_simp [hmu0]
          ring
        rwa [hval] at h3
      exact hd.hasDerivWithinAt
    · have hev : ouUncondMSD mu D =ᶠ[Filter.atTop]
          fun dt => (2 * D / mu) * (1 - Real.exp (-mu * dt)) := by
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with dt hdt
        unfold ouUncondMSD ouAutocov
        rw [abs_zero, abs_of_nonneg hdt, mul_zero, Real.exp_zero]; ring
      rw [Filter.tendsto_congr' hev]
      have hexp : Filter.Tendsto (fun dt : ℝ => Real.exp (-mu * dt)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hmu) Filter.tendsto_id)
      simpa [sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (2 * D / mu)
    · have hrew : ouCondMSD mu D 0 = fun dt => (D / mu) * (1 - Real.exp (-2 * mu * dt)) := by
        ext dt; unfold ouCondMSD; ring
      rw [hrew]
      have hexp : Filter.Tendsto (fun dt : ℝ => Real.exp (-2 * mu * dt)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -2 * mu < 0) Filter.tendsto_id)
      simpa [sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (D / mu)
  · intro mu D dt hmu hD hdt
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hD0 : D ≠ 0 := ne_of_gt hD
    have hexp_pos : 0 < Real.exp (-mu * dt) := Real.exp_pos _
    have hexp_lt1 : Real.exp (-mu * dt) < 1 := by
      rw [Real.exp_lt_one_iff]; nlinarith
    have h1me_pos : 0 < 1 - Real.exp (-mu * dt) := by linarith
    have h1pe_pos : 0 < 1 + Real.exp (-mu * dt) := by linarith
    have h2e : Real.exp (-2 * mu * dt) = (Real.exp (-mu * dt)) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have huncond : ouUncondMSD mu D dt = (2 * D / mu) * (1 - Real.exp (-mu * dt)) := by
      unfold ouUncondMSD ouAutocov
      rw [abs_zero, abs_of_nonneg (le_of_lt hdt), mul_zero, Real.exp_zero]; ring
    have hcond : ouCondMSD mu D 0 dt = (D / mu) * ((1 - Real.exp (-mu * dt)) * (1 + Real.exp (-mu * dt))) := by
      unfold ouCondMSD; rw [h2e]; ring
    have hrat : ouUncondMSD mu D dt / ouCondMSD mu D 0 dt = 2 / (1 + Real.exp (-mu * dt)) := by
      rw [huncond, hcond]
      have h1me_ne : 1 - Real.exp (-mu * dt) ≠ 0 := ne_of_gt h1me_pos
      have h1pe_ne : 1 + Real.exp (-mu * dt) ≠ 0 := ne_of_gt h1pe_pos
      have h1me_ne' : 1 - Real.exp (-(mu * dt)) ≠ 0 := by rwa [← neg_mul]
      field_simp [hmu0, hD0, h1me_ne, h1me_ne', h1pe_ne]
    have hgt1 : 1 < 2 / (1 + Real.exp (-mu * dt)) := by
      rw [one_lt_div h1pe_pos]; linarith
    have hlt2 : 2 / (1 + Real.exp (-mu * dt)) < 2 := by
      rw [div_lt_iff₀ h1pe_pos]; linarith
    have hcond_pos : 0 < ouCondMSD mu D 0 dt := by
      rw [hcond]; positivity
    refine ⟨?_, hrat, hgt1, hlt2⟩
    have : 1 < ouUncondMSD mu D dt / ouCondMSD mu D 0 dt := by rw [hrat]; exact hgt1
    exact (one_lt_div hcond_pos).mp this
  · intro N C w hN
    dsimp only
    have hN0 : N ≠ 0 := ne_of_gt hN
    refine ⟨?_, ?_⟩
    · simp only [blockDiagCov, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [blockDiagCov, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_two,
        Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hN0]
      ring
  · intro mu D0 N dX dt hmu hD0 hN hdX hdt
    have hmu0 : mu ≠ 0 := ne_of_gt hmu
    have hD0ne : D0 ≠ 0 := ne_of_gt hD0
    have hN0 : N ≠ 0 := ne_of_gt hN
    have hexp2_gt1 : 1 < Real.exp (2 * mu * dt) := by
      rw [Real.one_lt_exp_iff]; positivity
    have hden_pos : 0 < Real.exp (2 * mu * dt) - 1 := by linarith
    have hexp_inv : Real.exp (-2 * mu * dt) = (Real.exp (2 * mu * dt))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hexp_sq : (Real.exp (-mu * dt)) ^ 2 = (Real.exp (2 * mu * dt))⁻¹ := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    have h1mi_ne : 1 - (Real.exp (2 * mu * dt))⁻¹ ≠ 0 := by
      have hlt : (Real.exp (2 * mu * dt))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hexp2_gt1
      linarith
    have hsnr_eq : (Real.exp (-mu * dt) * dX) ^ 2 / (((D0 / N) / mu) * (1 - Real.exp (-2 * mu * dt))) =
        memorySNRSq mu D0 N dX dt := by
      unfold memorySNRSq
      rw [mul_pow, hexp_sq, hexp_inv]
      have hexp_ne : Real.exp (2 * mu * dt) ≠ 0 := ne_of_gt (Real.exp_pos _)
      field_simp [hmu0, hD0ne, hN0, hexp_ne, h1mi_ne, ne_of_gt hden_pos]
    have hdX2 : 0 < dX ^ 2 := sq_pos_of_ne_zero hdX
    have hsnr_pos : 0 < memorySNRSq mu D0 N dX dt := by
      unfold memorySNRSq; positivity
    refine ⟨hsnr_eq, hsnr_pos, ?_, ?_, ?_⟩
    · intro N2 hNlt
      unfold memorySNRSq
      apply div_lt_div_of_pos_right _ (mul_pos hD0 hden_pos)
      have hcoef : 0 < mu * dX ^ 2 := mul_pos hmu hdX2
      nlinarith
    · intro dt2 hdtlt
      unfold memorySNRSq
      have hden2 : Real.exp (2 * mu * dt) - 1 < Real.exp (2 * mu * dt2) - 1 := by
        have := Real.exp_lt_exp.mpr (show 2 * mu * dt < 2 * mu * dt2 by nlinarith)
        linarith
      exact div_lt_div_of_pos_left (by positivity) (mul_pos hD0 hden_pos)
        (mul_lt_mul_of_pos_left hden2 hD0)
    · intro S _
      unfold memorySNRSq
      rw [lt_div_iff₀ (mul_pos hD0 hden_pos), div_lt_iff₀ (mul_pos hmu hdX2)]
      constructor <;> intro h <;> nlinarith

end BioProblems.SlowDiffusiveChaoticBalanced
