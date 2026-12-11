import BioProblems.Statements.AlzheimerCellularCommunities

/-!
# Verified Proofs for Alzheimer's Disease Glial Cellular Communities (BEYOND)

Machine-checked Lean 4 proofs for Green et al. (2024), *Nature* 633:803–813 (`PMC11877878`):
1. Subpopulation proportion simplex, square-root variance stabilization, and `FD1` erratum
   (`solution_subpop_simplex_and_sqrt_stabilization`).
2. snRNA + bulk meta-analysis `z`-statistic convex bounds, IVW optimality, Stouffer calibration,
   and `FD2` erratum (`solution_meta_analysis_z_and_variance`).
3. BEYOND adaptive RBF dynamics kernel and Markov affinity transition stochasticity
   (`solution_adaptive_rbf_and_markov_stochasticity`).
-/

namespace BioProblems.Proofs.AlzheimerCellularCommunities

open BioProblems.Statements.AlzheimerCellularCommunities

theorem solution_subpop_simplex_and_sqrt_stabilization :
    TargetSubpopSimplexAndSqrtStabilization := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n hn hsum_pos
    have hsum_ne : ∑ k : Fin m, n k ≠ 0 := ne_of_gt hsum_pos
    have hprop_nonneg : ∀ s : Fin m, 0 ≤ subpopProportion n s := fun s =>
      div_nonneg (hn s) (le_of_lt hsum_pos)
    have hprop_le_one : ∀ s : Fin m, subpopProportion n s ≤ 1 := fun s =>
      (div_le_one hsum_pos).mpr (Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ s))
    have hprop_sum : ∑ s : Fin m, subpopProportion n s = 1 := by
      unfold subpopProportion
      rw [← Finset.sum_div, div_self hsum_ne]
    refine ⟨fun s => ⟨hprop_nonneg s, hprop_le_one s⟩, hprop_sum, ?_, ?_, ?_, ?_⟩
    · intro c hc s
      unfold subpopProportion
      rw [← Finset.mul_sum, mul_div_mul_left _ _ (ne_of_gt hc)]
    · intro s
      refine ⟨Real.sqrt_nonneg _, ?_⟩
      unfold sqrtProportion
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (hprop_le_one s)
    · intro s
      unfold sqrtProportion
      have h0 : 0 ≤ subpopProportion n s := hprop_nonneg s
      have h1 : subpopProportion n s ≤ 1 := hprop_le_one s
      calc subpopProportion n s
          = Real.sqrt (subpopProportion n s ^ 2) := (Real.sqrt_sq h0).symm
        _ ≤ Real.sqrt (subpopProportion n s) := Real.sqrt_le_sqrt (by nlinarith)
    · have hsq : ∀ s : Fin m, (sqrtProportion n s) ^ 2 = subpopProportion n s := fun s =>
        Real.sq_sqrt (hprop_nonneg s)
      rw [Finset.sum_congr rfl (fun s _ => hsq s), hprop_sum]
  · intro N p hN hp hp1
    have hderiv : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt p)) p := by
      simpa [one_div] using Real.hasDerivAt_sqrt (ne_of_gt hp)
    have hvar : sqrtDeltaVar N p = (1 - p) / (4 * N) := by
      unfold sqrtDeltaVar binomialVar
      have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt (le_of_lt hp)
      have hpne : p ≠ 0 := ne_of_gt hp
      have hNne : N ≠ 0 := ne_of_gt hN
      rw [div_pow, one_pow, mul_pow, hsq]
      field_simp [hpne, hNne]
      ring
    refine ⟨hderiv, hvar, ?_, ?_⟩
    · rw [hvar]
      exact div_nonneg (by linarith) (by linarith)
    · rw [hvar]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · intro m n s hm hns
    unfold printedFD1Proportion
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
    have hns_ne : n s ≠ 0 := ne_of_gt hns
    field_simp [hm_ne, hns_ne]
  · refine ⟨witnessMicCounts, ?_, ?_, nonvacuous.1, nonvacuous.2.2.1, ?_⟩
    · intro k
      unfold witnessMicCounts
      split_ifs <;> norm_num
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 16))]
      have h0 : witnessMicCounts 0 = 50 := by simp [witnessMicCounts]
      have hrest : ∑ k ∈ Finset.univ.erase (0 : Fin 16), witnessMicCounts k = 150 := by
        have hEq : ∀ k ∈ Finset.univ.erase (0 : Fin 16), witnessMicCounts k = 10 := by
          intro k hk
          have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
          have hv : k.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [witnessMicCounts, hv]
        rw [Finset.sum_congr rfl hEq, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        norm_num
      linarith
    · rw [nonvacuous.1, nonvacuous.2.2.1]
      norm_num

private lemma ratio_sq_sum_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / 2 ≤ (a / (a + b)) ^ 2 + (b / (a + b)) ^ 2 ∧
    (a / (a + b)) ^ 2 + (b / (a + b)) ^ 2 < 1 ∧
    ((a / (a + b)) ^ 2 + (b / (a + b)) ^ 2 = 1 / 2 ↔ a = b) := by
  have hab : 0 < a + b := by linarith
  have hab_ne : a + b ≠ 0 := ne_of_gt hab
  have hdiff_half :
      (a / (a + b)) ^ 2 + (b / (a + b)) ^ 2 - 1 / 2 =
        (a - b) ^ 2 / (2 * (a + b) ^ 2) := by
    field_simp [hab_ne]
    ring
  have hdiff_one :
      1 - ((a / (a + b)) ^ 2 + (b / (a + b)) ^ 2) =
        2 * a * b / (a + b) ^ 2 := by
    field_simp [hab_ne]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have hnn : 0 ≤ (a - b) ^ 2 / (2 * (a + b) ^ 2) := by positivity
    linarith
  · have hpos : 0 < 2 * a * b / (a + b) ^ 2 := by positivity
    linarith
  · constructor
    · intro heq
      have hzero : (a - b) ^ 2 / (2 * (a + b) ^ 2) = 0 := by linarith
      have hden : 2 * (a + b) ^ 2 ≠ 0 := by positivity
      have hsq : (a - b) ^ 2 = 0 := (div_eq_zero_iff.mp hzero).resolve_right hden
      have hsub : a - b = 0 := pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp hsq
      linarith
    · intro heq
      subst heq
      have hzero : (a - a) ^ 2 / (2 * (a + a) ^ 2) = 0 := by simp
      linarith

theorem solution_meta_analysis_z_and_variance :
    TargetMetaAnalysisZAndVariance := by
  have hlin_block : ∀ (nSn nBulk : ℝ), 0 < nSn → 0 < nBulk →
      (∀ tSn tBulk : ℝ,
        min tSn tBulk ≤ metaZLinear nSn nBulk tSn tBulk ∧
        metaZLinear nSn nBulk tSn tBulk ≤ max tSn tBulk) ∧
      (∀ t : ℝ, metaZLinear nSn nBulk t t = t) ∧
      (1 / 2 ≤ linearNullVar nSn nBulk ∧ linearNullVar nSn nBulk < 1) ∧
      (linearNullVar nSn nBulk = 1 / 2 ↔ nSn = nBulk) ∧
      (∀ (c w : ℝ), 0 < c →
        c / (nSn + nBulk) ≤ ivwEffectVar c nSn nBulk w ∧
        ivwEffectVar c nSn nBulk (nSn / (nSn + nBulk)) = c / (nSn + nBulk)) := by
    intro nSn nBulk hn1 hn2
    have hsum : 0 < nSn + nBulk := by linarith
    have hsum_ne : nSn + nBulk ≠ 0 := ne_of_gt hsum
    have hrb := ratio_sq_sum_bounds hn1 hn2
    refine ⟨?_, ?_, ⟨hrb.1, hrb.2.1⟩, hrb.2.2, ?_⟩
    · intro tSn tBulk
      unfold metaZLinear
      constructor
      · rw [le_div_iff₀ hsum]
        have h1 : nSn * min tSn tBulk ≤ nSn * tSn :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (le_of_lt hn1)
        have h2 : nBulk * min tSn tBulk ≤ nBulk * tBulk :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hn2)
        linarith
      · rw [div_le_iff₀ hsum]
        have h1 : nSn * tSn ≤ nSn * max tSn tBulk :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (le_of_lt hn1)
        have h2 : nBulk * tBulk ≤ nBulk * max tSn tBulk :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hn2)
        linarith
    · intro t
      unfold metaZLinear
      field_simp [hsum_ne]
    · intro c w hc
      have hn1_ne : nSn ≠ 0 := ne_of_gt hn1
      have hn2_ne : nBulk ≠ 0 := ne_of_gt hn2
      have hid :
          ivwEffectVar c nSn nBulk w - c / (nSn + nBulk) =
            (c * (nSn + nBulk) / (nSn * nBulk)) * (w - nSn / (nSn + nBulk)) ^ 2 := by
        unfold ivwEffectVar
        field_simp [hn1_ne, hn2_ne, hsum_ne]
        ring
      constructor
      · have hnn : 0 ≤ (c * (nSn + nBulk) / (nSn * nBulk)) * (w - nSn / (nSn + nBulk)) ^ 2 := by
          positivity
        linarith
      · unfold ivwEffectVar
        field_simp [hn1_ne, hn2_ne, hsum_ne]
        ring
  have hstouffer_block : ∀ (nSn nBulk : ℝ), 0 < nSn → 0 < nBulk →
      stoufferNullVar nSn nBulk = 1 ∧
      (∀ t : ℝ, 0 < t → t < metaZStouffer nSn nBulk t t) ∧
      (∀ tSn tBulk : ℝ,
        |metaZStouffer nSn nBulk tSn tBulk| ≤ Real.sqrt (tSn ^ 2 + tBulk ^ 2)) ∧
      (∀ w1 w2 : ℝ, w1 ^ 2 + w2 ^ 2 = 1 →
        w1 * Real.sqrt nSn + w2 * Real.sqrt nBulk ≤ Real.sqrt (nSn + nBulk)) := by
    intro nSn nBulk hn1 hn2
    have hsum : 0 < nSn + nBulk := by linarith
    have hs1 : 0 < Real.sqrt nSn := Real.sqrt_pos.mpr hn1
    have hs2 : 0 < Real.sqrt nBulk := Real.sqrt_pos.mpr hn2
    have hss : 0 < Real.sqrt (nSn + nBulk) := Real.sqrt_pos.mpr hsum
    have hsq1 : Real.sqrt nSn ^ 2 = nSn := Real.sq_sqrt (le_of_lt hn1)
    have hsq2 : Real.sqrt nBulk ^ 2 = nBulk := Real.sq_sqrt (le_of_lt hn2)
    have hsqs : Real.sqrt (nSn + nBulk) ^ 2 = nSn + nBulk := Real.sq_sqrt (le_of_lt hsum)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold stoufferNullVar
      rw [div_pow, div_pow, hsq1, hsq2, hsqs]
      have hne : nSn + nBulk ≠ 0 := ne_of_gt hsum
      field_simp [hne]
    · intro t ht
      unfold metaZStouffer
      rw [lt_div_iff₀ hss]
      have hsqrt_lt : Real.sqrt (nSn + nBulk) < Real.sqrt nSn + Real.sqrt nBulk := by
        have hsq_lt : Real.sqrt (nSn + nBulk) ^ 2 < (Real.sqrt nSn + Real.sqrt nBulk) ^ 2 := by
          have hcross : 0 < 2 * Real.sqrt nSn * Real.sqrt nBulk := by positivity
          nlinarith [hsq1, hsq2, hsqs]
        nlinarith [Real.sqrt_nonneg (nSn + nBulk), hs1, hs2]
      nlinarith
    · intro tSn tBulk
      have hcs :
          (Real.sqrt nSn * tSn + Real.sqrt nBulk * tBulk) ^ 2 ≤
            (nSn + nBulk) * (tSn ^ 2 + tBulk ^ 2) := by
        have hlag :
            (nSn + nBulk) * (tSn ^ 2 + tBulk ^ 2) -
              (Real.sqrt nSn * tSn + Real.sqrt nBulk * tBulk) ^ 2 =
              (Real.sqrt nSn * tBulk - Real.sqrt nBulk * tSn) ^ 2 := by
          nlinarith [hsq1, hsq2]
        nlinarith [sq_nonneg (Real.sqrt nSn * tBulk - Real.sqrt nBulk * tSn)]
      have hsq_le : (metaZStouffer nSn nBulk tSn tBulk) ^ 2 ≤ tSn ^ 2 + tBulk ^ 2 := by
        unfold metaZStouffer
        rw [div_pow, hsqs, div_le_iff₀ hsum]
        linarith
      calc |metaZStouffer nSn nBulk tSn tBulk|
          = Real.sqrt ((metaZStouffer nSn nBulk tSn tBulk) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (tSn ^ 2 + tBulk ^ 2) := Real.sqrt_le_sqrt hsq_le
    · intro w1 w2 hw
      by_cases hle : w1 * Real.sqrt nSn + w2 * Real.sqrt nBulk ≤ 0
      · exact le_trans hle (le_of_lt hss)
      · have hgt : 0 < w1 * Real.sqrt nSn + w2 * Real.sqrt nBulk := lt_of_not_ge hle
        have hsq_le : (w1 * Real.sqrt nSn + w2 * Real.sqrt nBulk) ^ 2 ≤ nSn + nBulk := by
          have hlag :
              (w1 ^ 2 + w2 ^ 2) * (nSn + nBulk) -
                (w1 * Real.sqrt nSn + w2 * Real.sqrt nBulk) ^ 2 =
                (w1 * Real.sqrt nBulk - w2 * Real.sqrt nSn) ^ 2 := by
            nlinarith [hsq1, hsq2]
          rw [hw, one_mul] at hlag
          nlinarith [sq_nonneg (w1 * Real.sqrt nBulk - w2 * Real.sqrt nSn)]
        calc w1 * Real.sqrt nSn + w2 * Real.sqrt nBulk
            = Real.sqrt ((w1 * Real.sqrt nSn + w2 * Real.sqrt nBulk) ^ 2) :=
              (Real.sqrt_sq (le_of_lt hgt)).symm
          _ ≤ Real.sqrt (nSn + nBulk) := Real.sqrt_le_sqrt hsq_le
  have hsplit_block : ∀ (nSn nBulk : ℝ), 0 < nSn → 0 < nBulk →
      (∀ tSn tBulk : ℝ,
        metaZSplitRadical nSn nBulk tSn tBulk =
          (Real.sqrt (nSn + nBulk) / (Real.sqrt nSn + Real.sqrt nBulk)) *
            metaZStouffer nSn nBulk tSn tBulk) ∧
      (1 / 2 ≤ splitRadicalNullVar nSn nBulk ∧ splitRadicalNullVar nSn nBulk < 1) := by
    intro nSn nBulk hn1 hn2
    have hs1 : 0 < Real.sqrt nSn := Real.sqrt_pos.mpr hn1
    have hs2 : 0 < Real.sqrt nBulk := Real.sqrt_pos.mpr hn2
    have hss : 0 < Real.sqrt (nSn + nBulk) := Real.sqrt_pos.mpr (by linarith)
    have hrb := ratio_sq_sum_bounds hs1 hs2
    refine ⟨?_, ⟨hrb.1, hrb.2.1⟩⟩
    intro tSn tBulk
    unfold metaZSplitRadical metaZStouffer
    have hne1 : Real.sqrt (nSn + nBulk) ≠ 0 := ne_of_gt hss
    have hne2 : Real.sqrt nSn + Real.sqrt nBulk ≠ 0 := by linarith
    field_simp [hne1, hne2]
  refine ⟨hlin_block, hstouffer_block, hsplit_block, ?_⟩
  refine ⟨nonvacuous.2.2.2.2.1, nonvacuous.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · exact (hlin_block 437 673 (by norm_num) (by norm_num)).2.1 3
  · unfold metaZSplitRadical
    have hne : Real.sqrt 437 + Real.sqrt 673 ≠ 0 := by
      have h1 : 0 < Real.sqrt 437 := Real.sqrt_pos.mpr (by norm_num)
      have h2 : 0 < Real.sqrt 673 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    field_simp [hne]
  · exact (hstouffer_block 437 673 (by norm_num) (by norm_num)).2.1 3 (by norm_num)

theorem solution_adaptive_rbf_and_markov_stochasticity :
    TargetAdaptiveRBFAndMarkovStochasticity := by
  refine ⟨?_, ?_, ?_⟩
  · intro t1 t2 ht1 ht2
    have ht1_ne : (t1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ht1)
    have ht2_ne : (t2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ht2)
    have hw_sum : ∑ j : Fin (t1 + t2), trajDiagWeight t1 t2 j = 2 := by
      rw [Fin.sum_univ_add]
      have h1 : ∑ i : Fin t1, trajDiagWeight t1 t2 (Fin.castAdd t2 i) = 1 := by
        have hEq : ∀ i : Fin t1, trajDiagWeight t1 t2 (Fin.castAdd t2 i) = 1 / (t1 : ℝ) := by
          intro i
          unfold trajDiagWeight
          have hi : (Fin.castAdd t2 i).val < t1 := i.isLt
          rw [if_pos hi]
        rw [Finset.sum_congr rfl (fun i _ => hEq i), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        field_simp [ht1_ne]
      have h2 : ∑ i : Fin t2, trajDiagWeight t1 t2 (Fin.natAdd t1 i) = 1 := by
        have hEq : ∀ i : Fin t2, trajDiagWeight t1 t2 (Fin.natAdd t1 i) = 1 / (t2 : ℝ) := by
          intro i
          unfold trajDiagWeight
          have hi : ¬ (Fin.natAdd t1 i).val < t1 := by
            change ¬ (t1 + i.val < t1)
            omega
          rw [if_neg hi]
        rw [Finset.sum_congr rfl (fun i _ => hEq i), Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        field_simp [ht2_ne]
      linarith
    refine ⟨hw_sum, ?_⟩
    intro m x
    refine ⟨?_, ?_, ?_⟩
    · intro s k
      unfold weightedTrajDistSq
      refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (sq_nonneg _)
      unfold trajDiagWeight
      split_ifs <;> positivity
    · intro s k
      unfold weightedTrajDistSq
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · intro s
      unfold weightedTrajDistSq
      simp
  · intro m M sig hM0 hMsym hMdiag hsig
    have hK_bounds : ∀ s k, 0 < adaptiveRBFKernel M sig s k ∧ adaptiveRBFKernel M sig s k ≤ 1 := by
      intro s k
      unfold adaptiveRBFKernel
      simp only [Matrix.of_apply]
      refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
      have hdiv : 0 ≤ M s k / (sig s * sig k) :=
        div_nonneg (hM0 s k) (le_of_lt (mul_pos (hsig s) (hsig k)))
      linarith
    have hK_sym : ∀ s k, adaptiveRBFKernel M sig s k = adaptiveRBFKernel M sig k s := by
      intro s k
      unfold adaptiveRBFKernel
      simp only [Matrix.of_apply]
      rw [hMsym s k, mul_comm (sig s) (sig k)]
    have hK_diag : ∀ s, adaptiveRBFKernel M sig s s = 1 := by
      intro s
      unfold adaptiveRBFKernel
      simp only [Matrix.of_apply]
      rw [hMdiag s]
      simp
    refine ⟨hK_bounds, hK_sym, hK_diag, ?_, ?_, ?_⟩
    · intro s k
      unfold adaptiveRBFKernel
      simp only [Matrix.of_apply, Real.exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff]
      have hden : sig s * sig k ≠ 0 := ne_of_gt (mul_pos (hsig s) (hsig k))
      simp [hden]
    · intro c hc
      ext s k
      unfold adaptiveRBFKernel
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt (le_of_lt hc)
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have hsig_ne : sig s * sig k ≠ 0 := ne_of_gt (mul_pos (hsig s) (hsig k))
      have hsc : Real.sqrt c * sig s * (Real.sqrt c * sig k) = c * (sig s * sig k) := by
        calc Real.sqrt c * sig s * (Real.sqrt c * sig k)
            = Real.sqrt c ^ 2 * (sig s * sig k) := by ring
          _ = c * (sig s * sig k) := by rw [hsq]
      rw [hsc, mul_div_mul_left _ _ hc_ne]
    · intro eps _heps0 heps1
      dsimp only
      have hA_bounds : ∀ s k, 0 ≤ clippedRBFAdjacency M sig eps s k ∧
          clippedRBFAdjacency M sig eps s k ≤ 1 := by
        intro s k
        unfold clippedRBFAdjacency
        simp only [Matrix.of_apply]
        split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨le_of_lt (hK_bounds s k).1, (hK_bounds s k).2⟩
      have hA_sym : ∀ s k, clippedRBFAdjacency M sig eps s k =
          clippedRBFAdjacency M sig eps k s := by
        intro s k
        unfold clippedRBFAdjacency
        simp only [Matrix.of_apply]
        rw [hK_sym s k]
      have hA_diag : ∀ s, clippedRBFAdjacency M sig eps s s = 1 := by
        intro s
        unfold clippedRBFAdjacency
        simp only [Matrix.of_apply]
        rw [hK_diag s]
        rw [if_neg (not_lt.mpr heps1)]
      refine ⟨hA_bounds, hA_sym, hA_diag, ?_⟩
      intro s
      unfold rowSum
      calc (1 : ℝ)
          = clippedRBFAdjacency M sig eps s s := (hA_diag s).symm
        _ ≤ ∑ k : Fin m, clippedRBFAdjacency M sig eps s k :=
            Finset.single_le_sum (fun k _ => (hA_bounds s k).1) (Finset.mem_univ s)
  · intro m A hm hA0 hAsym hrow
    dsimp only
    have hT_nonneg : ∀ s k, 0 ≤ markovTransition A s k := fun s k =>
      div_nonneg (hA0 s k) (le_of_lt (hrow s))
    have hT_row : ∀ s, ∑ k : Fin m, markovTransition A s k = 1 := by
      intro s
      unfold markovTransition
      simp only [Matrix.of_apply]
      rw [← Finset.sum_div]
      exact div_self (ne_of_gt (hrow s))
    have hpow : ∀ t : ℕ,
        (∀ s k, 0 ≤ (markovTransition A ^ t) s k) ∧
        (∀ s, ∑ k : Fin m, (markovTransition A ^ t) s k = 1) := by
      intro t
      induction t with
      | zero =>
        rw [pow_zero]
        refine ⟨?_, ?_⟩
        · intro s k
          simp only [Matrix.one_apply]
          split_ifs <;> norm_num
        · intro s
          simp [Matrix.one_apply]
      | succ n ih =>
        rw [pow_succ]
        refine ⟨?_, ?_⟩
        · intro s k
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun j _ => mul_nonneg (ih.1 s j) (hT_nonneg j k)
        · intro s
          simp_rw [Matrix.mul_apply]
          rw [Finset.sum_comm]
          have hinner : ∀ j : Fin m,
              ∑ k : Fin m, (markovTransition A ^ n) s j * markovTransition A j k =
                (markovTransition A ^ n) s j := by
            intro j
            rw [← Finset.mul_sum, hT_row j, mul_one]
          rw [Finset.sum_congr rfl (fun j _ => hinner j), ih.2 s]
    have hD_pos : 0 < ∑ j : Fin m, rowSum A j := by
      have s0 : Fin m := ⟨0, hm⟩
      exact lt_of_lt_of_le (hrow s0)
        (Finset.single_le_sum (fun j _ => le_of_lt (hrow j)) (Finset.mem_univ s0))
    have hD_ne : ∑ j : Fin m, rowSum A j ≠ 0 := ne_of_gt hD_pos
    have hpi_pos : ∀ s, 0 < stationaryDist A s := fun s =>
      div_pos (hrow s) hD_pos
    have hpi_sum : ∑ s : Fin m, stationaryDist A s = 1 := by
      unfold stationaryDist
      rw [← Finset.sum_div, div_self hD_ne]
    have hdb : ∀ s k, stationaryDist A s * markovTransition A s k =
        stationaryDist A k * markovTransition A k s := by
      intro s k
      unfold stationaryDist markovTransition
      simp only [Matrix.of_apply]
      have hrs : rowSum A s ≠ 0 := ne_of_gt (hrow s)
      have hrk : rowSum A k ≠ 0 := ne_of_gt (hrow k)
      rw [hAsym s k]
      field_simp [hrs, hrk, hD_ne]
    have hstat_one : ∀ k : Fin m,
        ∑ s : Fin m, stationaryDist A s * markovTransition A s k = stationaryDist A k := by
      intro k
      calc ∑ s : Fin m, stationaryDist A s * markovTransition A s k
          = ∑ s : Fin m, stationaryDist A k * markovTransition A k s :=
            Finset.sum_congr rfl (fun s _ => hdb s k)
        _ = stationaryDist A k * ∑ s : Fin m, markovTransition A k s :=
            (Finset.mul_sum _ _ _).symm
        _ = stationaryDist A k := by rw [hT_row k, mul_one]
    have hstat : ∀ (t : ℕ) (k : Fin m),
        ∑ s : Fin m, stationaryDist A s * (markovTransition A ^ t) s k = stationaryDist A k := by
      intro t
      induction t with
      | zero =>
        intro k
        rw [pow_zero]
        simp [Matrix.one_apply]
      | succ n ih =>
        intro k
        rw [pow_succ]
        simp_rw [Matrix.mul_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hstep : ∀ j : Fin m,
            ∑ s : Fin m, stationaryDist A s *
                ((markovTransition A ^ n) s j * markovTransition A j k) =
              stationaryDist A j * markovTransition A j k := by
          intro j
          have hrew : ∀ s : Fin m,
              stationaryDist A s * ((markovTransition A ^ n) s j * markovTransition A j k) =
                (stationaryDist A s * (markovTransition A ^ n) s j) * markovTransition A j k :=
            fun s => by ring
          rw [Finset.sum_congr rfl (fun s _ => hrew s), ← Finset.sum_mul, ih j]
        rw [Finset.sum_congr rfl (fun j _ => hstep j), hstat_one k]
    refine ⟨hpow, hpi_pos, hpi_sum, hdb, hstat, ?_⟩
    intro t y lo hi hy s
    have hnonneg := (hpow t).1 s
    have hsum1 := (hpow t).2 s
    change lo ≤ ∑ k : Fin m, (markovTransition A ^ t) s k * y k ∧
      ∑ k : Fin m, (markovTransition A ^ t) s k * y k ≤ hi
    constructor
    · calc lo
          = (∑ k : Fin m, (markovTransition A ^ t) s k) * lo := by rw [hsum1, one_mul]
        _ = ∑ k : Fin m, (markovTransition A ^ t) s k * lo := Finset.sum_mul _ _ _
        _ ≤ ∑ k : Fin m, (markovTransition A ^ t) s k * y k :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hy k).1 (hnonneg k)
    · calc ∑ k : Fin m, (markovTransition A ^ t) s k * y k
          ≤ ∑ k : Fin m, (markovTransition A ^ t) s k * hi :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hy k).2 (hnonneg k)
        _ = (∑ k : Fin m, (markovTransition A ^ t) s k) * hi := (Finset.sum_mul _ _ _).symm
        _ = hi := by rw [hsum1, one_mul]

end BioProblems.Proofs.AlzheimerCellularCommunities
