import BioProblems.Statements.InterpretableDrugSynergyGNN

/-!
# Formal Proofs for Interpretable Drug Synergy Prediction with Graph Neural Networks (IDSP)

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites
covering attention edge-weight normalization & neighborhood convex-hull bounds, `S_N` permutation
equivariance & exact `L`-hop locality (with 3-hop path counterexample), symmetric bilinear decoder
symmetry & PSD self-pair obstruction, Tables 1-2 & FWER multiple-testing audit, and verbatim
published errata audited directly against `arXiv:2105.07082` for Dong et al. (2021).
-/

namespace BioProblems.InterpretableDrugSynergyGNN

noncomputable section

open Finset

/-! ### Auxiliary: Exact `L`-Hop Graph Locality Predicate -/

private def agreeWithin {N : ℕ} (adj : Fin N → Fin N → Prop) :
    ℕ → Fin N → (Fin N → ℝ) → (Fin N → ℝ) → Prop
  | 0, j, x, y => x j = y j
  | k + 1, j, x, y =>
      agreeWithin adj k j x y ∧ ∀ i : Fin N, adj i j → agreeWithin adj k i x y

private lemma gnnLayer_iterate_locality {N : ℕ} (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (f : ℝ → ℝ → ℝ) :
    ∀ (k : ℕ) (j : Fin N) (x y : Fin N → ℝ),
      agreeWithin adj k j x y →
      (gnnLayer adj f)^[k] x j = (gnnLayer adj f)^[k] y j
  | 0, _, _, _, h => h
  | k + 1, j, x, y, ⟨hj, hnbr⟩ => by
      simp only [Function.iterate_succ_apply']
      have hself : (gnnLayer adj f)^[k] x j = (gnnLayer adj f)^[k] y j :=
        gnnLayer_iterate_locality adj f k j x y hj
      have hsum :
          ∑ i ∈ Finset.univ.filter (fun u => adj u j), (gnnLayer adj f)^[k] x i =
          ∑ i ∈ Finset.univ.filter (fun u => adj u j), (gnnLayer adj f)^[k] y i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hadj : adj i j := (Finset.mem_filter.mp hi).2
        exact gnnLayer_iterate_locality adj f k i x y (hnbr i hadj)
      change f ((gnnLayer adj f)^[k] x j)
          (∑ i ∈ Finset.univ.filter (fun u => adj u j), (gnnLayer adj f)^[k] x i) =
        f ((gnnLayer adj f)^[k] y j)
          (∑ i ∈ Finset.univ.filter (fun u => adj u j), (gnnLayer adj f)^[k] y i)
      rw [hself, hsum]

/-- Undirected 4-node path `0 - 1 - 2 - 3` (`Fin 4`) proving exact 3-hop dependence at `L = 3`. -/
private def path4Adj (u v : Fin 4) : Prop :=
  (u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)

private instance : DecidableRel path4Adj := fun u v => by
  unfold path4Adj; infer_instance

/-! ### Suite 1: Attention Edge-Weight Machine, Max-Normalization & Aggregation Bounds (`Eqs. 1-2`) -/

theorem solution_attention_weight_machine_and_normalization :
    (∀ x c : ℝ, 0 ≤ relu x ∧ (0 ≤ c → relu (c * x) = c * relu x)) ∧
    (∀ e m c : ℝ, 0 ≤ e → e ≤ m → 0 < m → 0 < c →
      0 ≤ maxNormWeight e m ∧ maxNormWeight e m ≤ 1 ∧
      maxNormWeight m m = 1 ∧ maxNormWeight (c * e) (c * m) = maxNormWeight e m) ∧
    (∀ {N : ℕ} (nbrs : Finset (Fin N)) (w h : Fin N → ℝ) (M : ℝ),
      nbrs.Nonempty → 0 ≤ M →
      (∀ i ∈ nbrs, 0 ≤ w i ∧ w i ≤ 1) →
      (∀ i ∈ nbrs, |h i| ≤ M) →
      |weightedNbrAgg nbrs w h| ≤ M) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x c
    unfold relu
    refine ⟨le_max_right x 0, fun hc => ?_⟩
    rcases le_total x 0 with hx | hx
    · rw [max_eq_right hx, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hx), mul_zero]
    · rw [max_eq_left hx, max_eq_left (mul_nonneg hc hx)]
  · intro e m c he hem hm hc
    unfold maxNormWeight
    refine ⟨div_nonneg he (le_of_lt hm), (div_le_one hm).mpr hem,
      div_self (ne_of_gt hm), ?_⟩
    field_simp [ne_of_gt hc, ne_of_gt hm]
  · intro N nbrs w h M hne hM hw hh
    have hcard_pos : (0 : ℝ) < (nbrs.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    unfold weightedNbrAgg
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (nbrs.card : ℝ))]
    have hsum : |∑ i ∈ nbrs, w i * h i| ≤ (nbrs.card : ℝ) * M := by
      calc |∑ i ∈ nbrs, w i * h i|
          ≤ ∑ i ∈ nbrs, |w i * h i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ nbrs, w i * |h i| := Finset.sum_congr rfl fun i hi => by
              rw [abs_mul, abs_of_nonneg (hw i hi).1]
        _ ≤ ∑ _i ∈ nbrs, M := Finset.sum_le_sum fun i hi => by
              calc w i * |h i| ≤ 1 * M := mul_le_mul (hw i hi).2 (hh i hi) (abs_nonneg _) zero_le_one
                _ = M := one_mul M
        _ = (nbrs.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    have hne0 : (nbrs.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    calc (1 / (nbrs.card : ℝ)) * |∑ i ∈ nbrs, w i * h i|
        ≤ (1 / (nbrs.card : ℝ)) * ((nbrs.card : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = M := by field_simp [hne0]

/-! ### Suite 2: `S_N` Permutation Equivariance & Exact `L`-Hop Locality (`Sec. 3.2, 4.4`) -/

theorem solution_gnn_permutation_equivariance_and_3hop_locality :
    (∀ {N : ℕ} (adj adj' : Fin N → Fin N → Prop) [DecidableRel adj] [DecidableRel adj']
      (σ : Equiv.Perm (Fin N)) (f : ℝ → ℝ → ℝ) (x : Fin N → ℝ) (j : Fin N),
      (∀ u v, adj' (σ u) (σ v) ↔ adj u v) →
      gnnLayer adj' f (fun v => x (σ.symm v)) (σ j) = gnnLayer adj f x j) ∧
    (∀ {N : ℕ} (adj : Fin N → Fin N → Prop) [DecidableRel adj] (f : ℝ → ℝ → ℝ)
      (k : ℕ) (j : Fin N) (x y : Fin N → ℝ),
      agreeWithin adj k j x y →
      (gnnLayer adj f)^[k] x j = (gnnLayer adj f)^[k] y j) ∧
    ((gnnLayer path4Adj (fun a b => a + b))^[3] ![0, 0, 0, 1] 0 = 1 ∧
      (gnnLayer path4Adj (fun a b => a + b))^[3] ![0, 0, 0, 0] 0 = 0) := by
  refine ⟨?_, gnnLayer_iterate_locality, ?_⟩
  · intro N adj adj' _ _ σ f x j hiff
    unfold gnnLayer
    simp only [Equiv.symm_apply_apply]
    congr 1
    refine Finset.sum_bij (fun i _ => σ.symm i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have h := (hiff (σ.symm i) j).mp
      rw [Equiv.apply_symm_apply] at h
      exact h hi
    · intro a _ b _ hab; exact σ.symm.injective hab
    · intro b hb
      refine ⟨σ b, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact (hiff b j).mpr hb
    · intro _ _; rfl
  · constructor
    · simp [Function.iterate_succ_apply', gnnLayer, path4Adj, Finset.sum_filter, Fin.sum_univ_four]
    · simp [Function.iterate_succ_apply', gnnLayer, path4Adj, Finset.sum_filter, Fin.sum_univ_four]

/-! ### Suite 3: Symmetric Bilinear Decoder, PSD Self-Pair Obstruction & Cauchy-Schwarz (`Eq. 5`) -/

theorem solution_symmetric_bilinear_decoder_and_psd_obstruction :
    (∀ {d k : ℕ} (D : Matrix (Fin k) (Fin d) ℝ) (xA xB : Fin d → ℝ),
      synergyDecoderMat D xA xB = synergyDecoder D xA xB ∧
      synergyDecoder D xA xB = synergyDecoder D xB xA ∧
      0 ≤ synergyDecoder D xA xA ∧
      (synergyDecoder D xA xB) ^ 2 ≤ synergyDecoder D xA xA * synergyDecoder D xB xB) := by
  intro d k D xA xB
  have hmat : synergyDecoderMat D xA xB = synergyDecoder D xA xB := by
    unfold synergyDecoderMat synergyDecoder
    calc dotProduct xA ((D.transpose * D).mulVec xB)
        = dotProduct xA (D.transpose.mulVec (D.mulVec xB)) := by rw [← Matrix.mulVec_mulVec]
      _ = dotProduct (Matrix.vecMul xA D.transpose) (D.mulVec xB) := Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct (D.mulVec xA) (D.mulVec xB) := by rw [Matrix.vecMul_transpose]
  have hsym : synergyDecoder D xA xB = synergyDecoder D xB xA := by
    unfold synergyDecoder
    exact dotProduct_comm _ _
  have hpsd : ∀ v : Fin d → ℝ, 0 ≤ synergyDecoder D v v := fun v => by
    unfold synergyDecoder dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hcs : (synergyDecoder D xA xB) ^ 2 ≤ synergyDecoder D xA xA * synergyDecoder D xB xB := by
    set u := D.mulVec xA
    set v := D.mulVec xB
    change (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v
    have hq : ∀ t : ℝ, 0 ≤ dotProduct u u + 2 * t * dotProduct u v + t ^ 2 * dotProduct v v :=
      fun t => by
        have hnn : 0 ≤ dotProduct (u + t • v) (u + t • v) :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have hexp : dotProduct (u + t • v) (u + t • v) =
            dotProduct u u + 2 * t * dotProduct u v + t ^ 2 * dotProduct v v := by
          rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
            smul_dotProduct, dotProduct_smul, dotProduct_comm v u]
          simp only [smul_eq_mul]; ring
        linarith
    by_cases hv : dotProduct v v = 0
    · have huv : dotProduct u v = 0 := by
        by_contra hne
        have hbad := hq (-(dotProduct u u + 1) / (2 * dotProduct u v))
        rw [hv] at hbad
        have h2 : 2 * dotProduct u v ≠ 0 := mul_ne_zero (by norm_num) hne
        have hs : dotProduct u u + 2 * (-(dotProduct u u + 1) / (2 * dotProduct u v)) * dotProduct u v +
            (-(dotProduct u u + 1) / (2 * dotProduct u v)) ^ 2 * 0 = -1 := by
          field_simp [h2]; ring
        linarith
      rw [huv, hv]; norm_num
    · have hv_pos : 0 < dotProduct v v := lt_of_le_of_ne (hpsd xB) (Ne.symm hv)
      have hmin := hq (-(dotProduct u v) / dotProduct v v)
      have hid : dotProduct u u + 2 * (-(dotProduct u v) / dotProduct v v) * dotProduct u v +
          (-(dotProduct u v) / dotProduct v v) ^ 2 * dotProduct v v =
          (dotProduct u u * dotProduct v v - (dotProduct u v) ^ 2) / dotProduct v v := by
        field_simp [hv]; ring
      rw [hid, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  exact ⟨hmat, hsym, hpsd xA, hcs⟩

/-! ### Suite 4: Benchmark Tables 1-2 & Multiple-Testing FWER Audit (`Sec. 4.1-4.3`) -/

theorem solution_benchmark_tables_and_fwer_audit :
    (table1Pearson .mlp < table1Pearson .elasticNet ∧
      table1Pearson .elasticNet < table1Pearson .randomForest ∧
      table1Pearson .randomForest < table1Pearson .treeCombo ∧
      table1Pearson .treeCombo < table1Pearson .deepSignalingSynergy ∧
      table1Pearson .deepSignalingSynergy < table1Pearson .idsp ∧
      table1Pearson .idsp < table1Pearson .deepSynergy) ∧
    ((witnessDong2021.mseInductive - witnessDong2021.mseTransductive) /
        witnessDong2021.mseTransductive = 471 / 4085 ∧
      (639 / 100 : ℝ) ^ 2 < witnessDong2021.mseTransductive ∧
      witnessDong2021.mseTransductive < (640 / 100 : ℝ) ^ 2 ∧
      (674 / 100 : ℝ) ^ 2 < witnessDong2021.mseInductive ∧
      witnessDong2021.mseInductive < (675 / 100 : ℝ) ^ 2) ∧
    ((77 / 100 : ℝ) < fwerIndependent (1 / 20) witnessDong2021.nTargetGenes1Hop ∧
      (999999999 / 1000000000 : ℝ) < fwerIndependent (1 / 20) witnessDong2021.nNonTarget2Hop) := by
  refine ⟨by unfold table1Pearson; norm_num, by unfold witnessDong2021; norm_num, ?_⟩
  unfold fwerIndependent witnessDong2021
  have h29 : ((1 - 1 / 20 : ℝ)) ^ 29 < 23 / 100 := by norm_num
  refine ⟨by linarith, ?_⟩
  have h546 : ((1 - 1 / 20 : ℝ)) ^ 546 ≤ (((1 - 1 / 20 : ℝ)) ^ 29) ^ 18 := by
    have hle : (1 - 1 / 20 : ℝ) ≤ 1 := by norm_num
    have hnn : (0 : ℝ) ≤ 1 - 1 / 20 := by norm_num
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hnn hle (by norm_num : 29 * 18 ≤ 546)
  have hpow18 : (((1 - 1 / 20 : ℝ)) ^ 29) ^ 18 < (23 / 100 : ℝ) ^ 18 :=
    pow_lt_pow_left₀ h29 (by positivity) (by norm_num)
  have hnum : (23 / 100 : ℝ) ^ 18 < 1 / 1000000000 := by norm_num
  have h546_lt : ((1 - 1 / 20 : ℝ)) ^ 546 < 1 / 1000000000 :=
    lt_of_le_of_lt h546 (lt_trans hpow18 hnum)
  have hsub : (999999999 / 1000000000 : ℝ) = 1 - 1 / 1000000000 := by norm_num
  change (999999999 / 1000000000 : ℝ) < 1 - ((1 - 1 / 20 : ℝ)) ^ 546
  rw [hsub]
  exact sub_lt_sub_left h546_lt 1

/-! ### Suite 5: Verbatim Published Errata Audit (`arXiv:2105.07082`) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Sec. 3.1, Eq. 1): Self-concatenation g(h_i, h_i) ignores destination node h_j
    (∀ {α β : Type*} (g : α → α → β) (hi hj1 hj2 : α),
      (fun _ : α => g hi hi) hj1 = (fun _ : α => g hi hi) hj2) ∧
    -- Erratum 2 (Sec. 4.3 vs Table 1): Exact Pearson gain over ElasticNet (0.20) & MLP (0.21) != 0.17
    (table1Pearson .idsp - table1Pearson .elasticNet = 20 / 100 ∧
      table1Pearson .idsp - table1Pearson .mlp = 21 / 100 ∧
      (17 / 100 : ℝ) < 20 / 100 ∧ (17 / 100 : ℝ) < 21 / 100) ∧
    -- Erratum 3 (Sec. 4.4): Distance = 3 violates strict `< 3` yet changes L = 3 GNN output
    (¬((3 : ℕ) < 3) ∧
      (gnnLayer path4Adj (fun a b => a + b))^[3] ![0, 0, 0, 1] 0 ≠
        (gnnLayer path4Adj (fun a b => a + b))^[3] ![0, 0, 0, 0] 0) ∧
    -- Erratum 4 (Sec. 4.4): Duplicate HRAS in 7-item T-47D list (6 unique != 7, 4/6 != 4/7)
    ((6 : ℕ) ≠ 7 ∧ (4 / 6 : ℝ) ≠ 4 / 7) := by
  refine ⟨fun _ _ _ _ => rfl, by unfold table1Pearson; norm_num, ⟨by norm_num, ?_⟩, by norm_num⟩
  have h := solution_gnn_permutation_equivariance_and_3hop_locality.2.2
  rw [h.1, h.2]
  norm_num

end

end BioProblems.InterpretableDrugSynergyGNN
