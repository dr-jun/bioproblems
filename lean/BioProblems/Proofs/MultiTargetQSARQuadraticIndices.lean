import BioProblems.Statements.MultiTargetQSARQuadraticIndices

/-!
# Formal Proofs for Multi-Target QSAR Quadratic Indices & Box-Jenkins Descriptors

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
Table 2 confusion-matrix audit for Kleandrova et al. (2021, *Frontiers in Chemistry* 9:634663,
`PMC7987820.xml`).
-/

namespace BioProblems.MultiTargetQSARQuadraticIndices

noncomputable section

open Finset

/-! ### Suite 1: Atom-Based Quadratic Index Homogeneity, Nonnegativity & Symmetrization (`Eqs. 1-2`) -/

theorem solution_quadratic_index_homogeneity_and_symmetrization :
    (∀ {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (alpha : ℝ),
      quadIndex M (fun i => alpha * x i) = alpha ^ 2 * quadIndex M x) ∧
    (∀ {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ),
      (∀ i j, 0 ≤ M i j) → (∀ i, 0 ≤ x i) → 0 ≤ quadIndex M x) ∧
    (∀ {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ),
      quadIndex M x = quadIndex (fun i j => (M i j + M j i) / 2) x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n M x alpha
    unfold quadIndex
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · intro n M x hM hx
    unfold quadIndex
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hM i j) (hx i)) (hx j)
  · intro n M x
    unfold quadIndex
    have htr : ∑ i : Fin n, ∑ j : Fin n, M j i * x i * x j =
        ∑ i : Fin n, ∑ j : Fin n, M i j * x i * x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, (M i j + M j i) / 2 * x i * x j =
        (∑ i : Fin n, ∑ j : Fin n, M i j * x i * x j) / 2 +
          (∑ i : Fin n, ∑ j : Fin n, M j i * x i * x j) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, htr]; ring

/-! ### Suite 2: Box-Jenkins Moving-Average Exact Zero-Mean Centering (`Eqs. 3-4`) -/

theorem solution_dqi_exact_zero_mean_centering :
    (∀ {m : ℕ} (qi : Fin m → ℝ) (qiMax qiMin p : ℝ), 0 < m →
      ∑ a : Fin m, dqi qi qiMax qiMin p a = 0) ∧
    (∀ {m : ℕ} (c qiMax qiMin p : ℝ) (a : Fin m), 0 < m →
      dqi (fun _ => c) qiMax qiMin p a = 0) := by
  refine ⟨?_, ?_⟩
  · intro m qi qiMax qiMin p hm
    unfold dqi avgQI
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
    have hnum : (∑ a : Fin m, qi a) - (m : ℝ) * (1 / (m : ℝ) * ∑ a : Fin m, qi a) = 0 := by
      field_simp [hm0]; ring
    rw [hnum, zero_div]
  · intro m c qiMax qiMin p a hm
    unfold dqi avgQI
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
    have h0 : c - 1 / (m : ℝ) * ((m : ℝ) * c) = 0 := by field_simp [hm0]; ring
    rw [h0, zero_div]

/-! ### Suite 3: Affine Shift & Positive Scale Invariance of `DQI_a(tg)` (`Eq. 4`) -/

theorem solution_dqi_affine_shift_and_scale_invariance :
    (∀ {m : ℕ} (qi : Fin m → ℝ) (qiMax qiMin p shift : ℝ) (a : Fin m), 0 < m →
      dqi (fun k => qi k + shift) (qiMax + shift) (qiMin + shift) p a =
        dqi qi qiMax qiMin p a) ∧
    (∀ {m : ℕ} (qi : Fin m → ℝ) (qiMax qiMin p scale : ℝ) (a : Fin m), 0 < m → scale ≠ 0 →
      dqi (fun k => scale * qi k) (scale * qiMax) (scale * qiMin) p a =
        dqi qi qiMax qiMin p a) := by
  refine ⟨?_, ?_⟩
  · intro m qi qiMax qiMin p shift a hm
    unfold dqi avgQI
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
    have hnum : qi a + shift - 1 / (m : ℝ) * ((∑ k : Fin m, qi k) + (m : ℝ) * shift) =
        qi a - 1 / (m : ℝ) * ∑ k : Fin m, qi k := by field_simp [hm0]; ring
    have hden : (qiMax + shift - (qiMin + shift)) * p = (qiMax - qiMin) * p := by ring
    rw [hnum, hden]
  · intro m qi qiMax qiMin p scale a hm hsc
    unfold dqi avgQI
    rw [← Finset.mul_sum]
    have hnum : scale * qi a - 1 / (m : ℝ) * (scale * ∑ k : Fin m, qi k) =
        scale * (qi a - 1 / (m : ℝ) * ∑ k : Fin m, qi k) := by ring
    have hden : (scale * qiMax - scale * qiMin) * p = scale * ((qiMax - qiMin) * p) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ hsc]

/-! ### Suite 4: Exact Range Enclosure `|DQI_a(tg)| <= 1 / p(tg)` (`Eq. 4`) -/

theorem solution_dqi_range_bound :
    ∀ {m : ℕ} (qi : Fin m → ℝ) (qiMax qiMin p : ℝ) (a : Fin m),
      0 < m → qiMin < qiMax → 0 < p →
      (∀ k : Fin m, qiMin ≤ qi k ∧ qi k ≤ qiMax) →
      |dqi qi qiMax qiMin p a| ≤ 1 / p := by
  intro m qi qiMax qiMin p a hm hrange hp hb
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have havg_lo : qiMin ≤ avgQI qi := by
    unfold avgQI
    have hsum : (m : ℝ) * qiMin ≤ ∑ k : Fin m, qi k := by
      calc (m : ℝ) * qiMin = ∑ _k : Fin m, qiMin := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ k : Fin m, qi k := Finset.sum_le_sum fun k _ => (hb k).1
    have h1 : 1 / (m : ℝ) * ((m : ℝ) * qiMin) ≤ 1 / (m : ℝ) * ∑ k : Fin m, qi k :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : 1 / (m : ℝ) * ((m : ℝ) * qiMin) = qiMin := by
      field_simp [ne_of_gt hmpos]
    linarith
  have havg_hi : avgQI qi ≤ qiMax := by
    unfold avgQI
    have hsum : ∑ k : Fin m, qi k ≤ (m : ℝ) * qiMax := by
      calc ∑ k : Fin m, qi k ≤ ∑ _k : Fin m, qiMax := Finset.sum_le_sum fun k _ => (hb k).2
        _ = (m : ℝ) * qiMax := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 / (m : ℝ) * ∑ k : Fin m, qi k ≤ 1 / (m : ℝ) * ((m : ℝ) * qiMax) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : 1 / (m : ℝ) * ((m : ℝ) * qiMax) = qiMax := by
      field_simp [ne_of_gt hmpos]
    linarith
  have hgap : |qi a - avgQI qi| ≤ qiMax - qiMin := abs_le.mpr ⟨by linarith [(hb a).1], by linarith [(hb a).2]⟩
  have hden : 0 < (qiMax - qiMin) * p := mul_pos (sub_pos.mpr hrange) hp
  unfold dqi
  rw [abs_div, abs_of_pos hden, div_le_div_iff₀ hden hp]
  nlinarith

/-! ### Suite 5: Complete Table 2 Confusion-Matrix & MCC Quantitative Audit (`PMC7987820.xml`) -/

theorem solution_table2_confusion_matrix_and_mcc_audit :
    -- Exact Training & Test Sn (%) and Sp (%) match Table 2 within 0.005% (2-decimal rounding)
    (|sensitivityPct table2Train - table2Train.snPrinted| < 5 / 1000 ∧
      |specificityPct table2Train - table2Train.spPrinted| < 5 / 1000 ∧
      |sensitivityPct table2Test - table2Test.snPrinted| < 5 / 1000 ∧
      |specificityPct table2Test - table2Test.spPrinted| < 5 / 1000) ∧
    -- Exact Training & Test MCC match Table 2 within 0.0005 (3-decimal rounding, proved via exact squared intervals)
    ((6935 / 10000 : ℝ) ^ 2 < mccSq table2Train ∧ mccSq table2Train < (6945 / 10000 : ℝ) ^ 2 ∧
      (5905 / 10000 : ℝ) ^ 2 < mccSq table2Test ∧ mccSq table2Test < (5915 / 10000 : ℝ) ^ 2) ∧
    -- Exact dataset totals: Training = 1691 (788 active + 903 inactive), Test = 558 (259 active + 299 inactive)
    (table2Train.nActive + table2Train.nInactive = 1691 ∧
      table2Test.nActive + table2Test.nInactive = 558) := by
  unfold sensitivityPct specificityPct mccSq table2Train table2Test
  norm_num

end

end BioProblems.MultiTargetQSARQuadraticIndices
