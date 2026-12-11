import BioProblems.Statements.StemCellCriticalTransition

/-!
# Verified Proofs for Stem-Cell Critical Transition Index `I_C` & Subsampling Invariance

Machine-checked Lean 4 proofs for Bargaje, Trachana, Shelton, McGinnis, Zhou, Chadick, Cook,
Cavanaugh, Huang & Hood (2017), *PNAS* 114(9):2271–2276 (`PMC5338498`):
1. Pearson correlation & spherical consensus distance (`solution_pearson_and_consensus_distance`).
2. `I_C` monotonicity & symmetric two-branch collapse (`solution_critical_transition_index_divergence`).
3. Exact `C(n, k)` subsampling unbiasedness (`solution_subsampling_unbiasedness`).
-/

namespace BioProblems.Proofs.StemCellCriticalTransition

open BioProblems.Statements.StemCellCriticalTransition

theorem solution_pearson_and_consensus_distance : TargetPearsonAndConsensusDistance := by
  refine ⟨?_, ?_, ?_⟩
  · intro n x y hx hy
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hprod_pos : 0 < ‖x‖ * ‖y‖ := mul_pos hnx hny
    have habs : |pearsonCorr x y| ≤ 1 := by
      unfold pearsonCorr
      rw [abs_div, abs_of_pos hprod_pos, div_le_one hprod_pos]
      exact abs_real_inner_le_norm x y
    have hlo : -1 ≤ pearsonCorr x y := (abs_le.mp habs).1
    have hhi : pearsonCorr x y ≤ 1 := (abs_le.mp habs).2
    have hchord : consensusDist x y = ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖ ^ 2 / 2 := by
      have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ (ne_of_gt hnx)]
      have hv : ‖‖y‖⁻¹ • y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ (ne_of_gt hny)]
      have hsub := norm_sub_sq_real (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)
      rw [hu, hv, one_pow, real_inner_smul_left, real_inner_smul_right] at hsub
      unfold consensusDist pearsonCorr
      have hinner_eq : ‖x‖⁻¹ * (‖y‖⁻¹ * @inner ℝ (EuclideanSpace ℝ (Fin n)) _ x y) =
          @inner ℝ (EuclideanSpace ℝ (Fin n)) _ x y / (‖x‖ * ‖y‖) := by
        field_simp [ne_of_gt hnx, ne_of_gt hny]
      linarith
    exact ⟨habs, by unfold consensusDist; linarith, by unfold consensusDist; linarith, hchord⟩
  · intro n x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsq_ne : ‖x‖ * ‖x‖ ≠ 0 := ne_of_gt (mul_pos hnx hnx)
    constructor
    · unfold pearsonCorr
      rw [real_inner_self_eq_norm_mul_norm, div_self hsq_ne]
    · unfold pearsonCorr
      rw [inner_neg_right, norm_neg, real_inner_self_eq_norm_mul_norm, neg_div, div_self hsq_ne]
  · intro n x y a b hx hy ha hb
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    unfold pearsonCorr
    rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hnx, ne_of_gt hny]

theorem solution_critical_transition_index_divergence : TargetCriticalTransitionIndexDivergence := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rG rC hrG0 hrG1 hrC
    unfold criticalTransitionIndex
    exact ⟨div_nonneg hrG0 (le_of_lt hrC), div_le_div_of_nonneg_right hrG1 (le_of_lt hrC)⟩
  · intro rG1 rG2 rC hlt hrC
    unfold criticalTransitionIndex
    exact div_lt_div_of_pos_right hlt hrC
  · intro rG rC1 rC2 hrG hrC1 hlt
    unfold criticalTransitionIndex
    exact div_lt_div_of_pos_left hrG hrC1 hlt
  · intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hcast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
    have heq : twoBranchCellCorr k = -(1 : ℝ) / (2 * (k : ℝ) - 1) := by
      unfold twoBranchCellCorr
      rw [hcast]
      field_simp [ne_of_gt hk_pos, ne_of_gt h2k_pos]
      ring
    exact ⟨heq, by rw [heq]; exact div_neg_of_neg_of_pos (by norm_num) h2k_pos⟩

private lemma count_subsets_containing_pair {n k : ℕ} (p : Finset (Fin n))
    (hp : p.card = 2) (hk : 2 ≤ k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => p ⊆ s)).card =
      Nat.choose (n - 2) (k - 2) := by
  have hbij :
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => p ⊆ s)).card =
      ((Finset.univ \ p).powersetCard (k - 2)).card := by
    refine Finset.card_bij (fun s _ => s \ p) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hs
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ s) (Finset.Subset.refl p), ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs.2, hs.1.2, hp]
    · intro s1 hs1 s2 hs2 heq
      rw [Finset.mem_filter] at hs1 hs2
      have h1 : s1 \ p ∪ p = s1 := Finset.sdiff_union_of_subset hs1.2
      have h2 : s2 \ p ∪ p = s2 := Finset.sdiff_union_of_subset hs2.2
      rw [← h1, ← h2, heq]
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t ∪ p, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hdisj : Disjoint t p :=
          Finset.disjoint_of_subset_left ht.1 Finset.sdiff_disjoint
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, ht.2, hp]
        omega
      · have hdisj : Disjoint t p :=
          Finset.disjoint_of_subset_left ht.1 Finset.sdiff_disjoint
        exact Finset.union_sdiff_cancel_right hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ p), Finset.card_univ, Fintype.card_fin, hp]

private lemma choose_sub_two_identity (n k : ℕ) (hk : 2 ≤ k) (_hkn : k ≤ n) :
    Nat.choose (n - 2) (k - 2) * Nat.choose n 2 = Nat.choose n k * Nat.choose k 2 := by
  have h1 : Nat.choose n k * Nat.choose k 2 = Nat.choose n 2 * Nat.choose (n - 2) (k - 2) :=
    @Nat.choose_mul n k 2 hk
  linarith

theorem solution_subsampling_unbiasedness : TargetSubsamplingUnbiasedness := by
  intro n k w hk hkn
  have hn2 : 2 ≤ n := le_trans hk hkn
  have hck2_pos : (0 : ℝ) < (Nat.choose k 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hk
  have hcn2_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn2
  have hcnk_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  -- Double counting over subsets s of size k and pairs p ⊆ s of size 2
  have hdouble :
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ p ∈ s.powersetCard 2, w p) =
      (Nat.choose (n - 2) (k - 2) : ℝ) *
        (∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, w p) := by
    have hstep1 :
        (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ p ∈ s.powersetCard 2, w p) =
        ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, if p ⊆ s then w p else 0 := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
      tauto
    rw [hstep1, Finset.sum_comm]
    have hstep2 :
        (∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, if p ⊆ s then w p else 0) =
        ∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
          (Nat.choose (n - 2) (k - 2) : ℝ) * w p := by
      refine Finset.sum_congr rfl (fun p hp => ?_)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
      rw [count_subsets_containing_pair p hp2 hk]
    rw [hstep2, ← Finset.mul_sum]
  have hsum_means :
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, subsetPairMean w s) =
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ p ∈ s.powersetCard 2, w p) /
        (Nat.choose k 2 : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    unfold subsetPairMean
    rw [(Finset.mem_powersetCard.mp hs).2]
  have hid_real : (Nat.choose (n - 2) (k - 2) : ℝ) * (Nat.choose n 2 : ℝ) =
      (Nat.choose n k : ℝ) * (Nat.choose k 2 : ℝ) := by
    exact_mod_cast choose_sub_two_identity n k hk hkn
  have hlhs :
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, subsetPairMean w s) /
        (Nat.choose n k : ℝ) =
      ((Nat.choose (n - 2) (k - 2) : ℝ) *
        (∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, w p)) /
        ((Nat.choose k 2 : ℝ) * (Nat.choose n k : ℝ)) := by
    rw [hsum_means, hdouble, div_div]
  rw [hlhs]
  unfold subsetPairMean
  rw [Finset.card_univ, Fintype.card_fin]
  have hden1 : (Nat.choose k 2 : ℝ) * (Nat.choose n k : ℝ) ≠ 0 :=
    ne_of_gt (mul_pos hck2_pos hcnk_pos)
  rw [div_eq_div_iff hden1 (ne_of_gt hcn2_pos)]
  calc (Nat.choose (n - 2) (k - 2) : ℝ) *
        (∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, w p) * (Nat.choose n 2 : ℝ)
      = ((Nat.choose (n - 2) (k - 2) : ℝ) * (Nat.choose n 2 : ℝ)) *
          (∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, w p) := by ring
    _ = ((Nat.choose n k : ℝ) * (Nat.choose k 2 : ℝ)) *
          (∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, w p) := by rw [hid_real]
    _ = (∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, w p) *
          ((Nat.choose k 2 : ℝ) * (Nat.choose n k : ℝ)) := by ring

end BioProblems.Proofs.StemCellCriticalTransition
