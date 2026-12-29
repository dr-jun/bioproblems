import BioProblems.Statements.MitochondrialCalciumEnergetics

/-!
# Proofs for Nonequilibrium Calcium Dynamics Optimizes the Energetic Efficiency of Mitochondrial Metabolism

Complete machine-checked Lean 4 proofs for Voorsluijs, Avanzini, Falasco, Esposito,
and Skupin (2023), arXiv:2303.08822.
-/

namespace BioProblems.MitochondrialCalciumEnergetics

theorem solution_18ode_moiety_and_calcium_conservation :
    Statement18ODEConservationLaws := by
  intro g f
  refine ⟨by ring, by ring, by ring, by ring, ?_, ?_⟩
  · field_simp [g.hfc, g.hfm, g.hfER, g.hgamma, g.halpha, g.hdelta]
    ring
  · field_simp [g.hfc, g.hfm, g.hfER, g.hgamma, g.halpha, g.hdelta]
    ring

private lemma sum_fin24_rat (f : Fin 24 → ℚ) :
    (∑ i : Fin 24, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
      f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  have huniv : (Finset.univ : Finset (Fin 24)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by
    decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma row_null_0 (j : Fin 11) : (consMat * stoichMat) 0 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_1 (j : Fin 11) : (consMat * stoichMat) 1 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_2 (j : Fin 11) : (consMat * stoichMat) 2 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_3 (j : Fin 11) : (consMat * stoichMat) 3 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_4 (j : Fin 11) : (consMat * stoichMat) 4 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_5 (j : Fin 11) : (consMat * stoichMat) 5 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_6 (j : Fin 11) : (consMat * stoichMat) 6 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_7 (j : Fin 11) : (consMat * stoichMat) 7 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_8 (j : Fin 11) : (consMat * stoichMat) 8 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_9 (j : Fin 11) : (consMat * stoichMat) 9 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_10 (j : Fin 11) : (consMat * stoichMat) 10 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_11 (j : Fin 11) : (consMat * stoichMat) 11 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

private lemma row_null_12 (j : Fin 11) : (consMat * stoichMat) 12 j = 0 := by
  simp only [Matrix.mul_apply]; rw [sum_fin24_rat]; norm_num [consMat, consList]
  fin_cases j <;> norm_num [stoichMat, stoichList]

theorem solution_conservation_matrix_left_nullspace :
    StatementConservationMatrixNullspace := by
  unfold StatementConservationMatrixNullspace
  ext i j
  simp only [Matrix.zero_apply]
  fin_cases i
  · exact row_null_0 j
  · exact row_null_1 j
  · exact row_null_2 j
  · exact row_null_3 j
  · exact row_null_4 j
  · exact row_null_5 j
  · exact row_null_6 j
  · exact row_null_7 j
  · exact row_null_8 j
  · exact row_null_9 j
  · exact row_null_10 j
  · exact row_null_11 j
  · exact row_null_12 j

private lemma sum_fin24 (f : Fin 24 → ℝ) :
    (∑ i : Fin 24, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 +
      f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  have huniv : (Finset.univ : Finset (Fin 24)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23} := by
    decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma rxnDeltaG_eval (mu : Fin 24 → ℝ) :
    rxnDeltaG mu 0 = -mu 0 + mu 1 - mu 12 + mu 22 ∧
    rxnDeltaG mu 1 = mu 0 - mu 1 - mu 13 + 3 * mu 14 + mu 16 - 3 * mu 23 ∧
    rxnDeltaG mu 2 = -mu 2 + mu 3 - 10 * mu 14 - (1 / 2) * mu 15 + mu 16 + 10 * mu 23 ∧
    rxnDeltaG mu 3 = -mu 4 + mu 5 - mu 16 - mu 17 + mu 18 ∧
    rxnDeltaG mu 4 = -mu 5 + mu 6 ∧
    rxnDeltaG mu 5 = mu 2 - mu 3 - mu 6 + mu 7 + mu 19 ∧
    rxnDeltaG mu 6 = mu 2 - mu 3 - mu 7 + mu 8 - mu 18 + mu 19 ∧
    rxnDeltaG mu 7 = mu 0 - mu 1 - mu 8 + mu 9 - mu 13 + mu 18 ∧
    rxnDeltaG mu 8 = -mu 9 + mu 10 + mu 20 - mu 21 ∧
    rxnDeltaG mu 9 = -mu 10 + mu 11 - mu 16 ∧
    rxnDeltaG mu 10 = mu 2 - mu 3 + mu 4 - mu 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold rxnDeltaG
    rw [sum_fin24]
    norm_num [stoichMat, stoichList]
    try ring

theorem solution_nonconservative_forces_exact_decomposition :
    StatementNonconservativeForceDecompositions := by
  intro mu
  rcases rxnDeltaG_eval mu with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  unfold forceATPc forceHc
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  constructor <;> ring

theorem solution_second_law_and_efficiency_bound :
    StatementSecondLawEfficiencyBound := by
  intro wIn wOut wDriv Tsigma hT hT0 hwOut hden
  refine ⟨?_, ?_, ?_⟩
  · exact div_nonneg (by linarith) (le_of_lt hden)
  · rw [div_le_one hden]; linarith
  · rw [div_eq_one_iff_eq (ne_of_gt hden)]
    constructor <;> intro h <;> linarith

theorem solution_electrochemical_affinity_and_periodic_driving :
    StatementEntropyProductionAndDrivingWork := by
  refine ⟨?_, ?_, ?_⟩
  · intro J dG T hT hle
    exact div_nonneg (by linarith) (le_of_lt hT)
  · intro Tsigma wNc wDriv h
    linarith
  · intro mu
    rcases rxnDeltaG_eval mu with ⟨_, _, _, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rw [h3, h4, h5, h6, h7, h8, h9, h10]
    ring

end BioProblems.MitochondrialCalciumEnergetics
