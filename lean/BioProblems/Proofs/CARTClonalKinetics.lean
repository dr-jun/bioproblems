import BioProblems.Statements.CARTClonalKinetics

/-!
# Verified Proofs for CD19 CAR-T Clonal Kinetics and TCRB Repertoire Diversity

Machine-checked Lean 4.33.1 proofs for Sheih et al. (2020), *Nature Communications* 11:219
(`PMC6954177`, DOI `10.1038/s41467-019-13880-1`):
1. TCRB Shannon entropy bounds `[0, log M]` and uniform/monoclonal iff characterizations
   (`solution_shannon_entropy_bounds`).
2. Normalized clonality range `[0, 1]`, boundary characterizations, pairwise clonal-dominance
   strict monotonicity, and dominant-clone derivative & monotonicity
   (`solution_normalized_clonality`).
3. Two-clone differential exponential expansion ratio law, ODE, overtaking time `t*`, logistic
   relative-frequency ODE, and common growth-rate shift invariance
   (`solution_two_clone_expansion_ratio`).
-/

namespace BioProblems.Proofs.CARTClonalKinetics

open BioProblems.Statements.CARTClonalKinetics

private lemma prob_le_one {M : ℕ} {p : Fin M → ℝ} (hp : IsRepertoire p) (i : Fin M) :
    p i ≤ 1 := by
  calc p i
      ≤ ∑ j : Fin M, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
    _ = 1 := hp.2

private lemma neg_mul_log_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ -(x * Real.log x) := by
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp
  · have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
    have hmul : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx0 hlog
    linarith

private lemma shannonEntropy_nonneg {M : ℕ} {p : Fin M → ℝ} (hp : IsRepertoire p) :
    0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_nonneg (fun i _ => neg_mul_log_nonneg (hp.1 i) (prob_le_one hp i))

private lemma kl_term_nonneg {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx0 : 0 ≤ x) :
    0 ≤ ((1 : ℝ) / (M : ℝ) - x) - (-(x * Real.log x) - x * Real.log (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  rcases hx0.eq_or_lt with rfl | hxpos
  · simp only [zero_mul, neg_zero, sub_zero]
    positivity
  · have hMxpos : 0 < (M : ℝ) * x := mul_pos hMpos hxpos
    have hinvpos : 0 < 1 / ((M : ℝ) * x) := div_pos zero_lt_one hMxpos
    have hlogle : Real.log (1 / ((M : ℝ) * x)) ≤ 1 / ((M : ℝ) * x) - 1 :=
      Real.log_le_sub_one_of_pos hinvpos
    have hlogeq : Real.log (1 / ((M : ℝ) * x)) = -(Real.log (M : ℝ) + Real.log x) := by
      rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hMpos) (ne_of_gt hxpos)]
    have hmul : x * Real.log (1 / ((M : ℝ) * x)) ≤ x * (1 / ((M : ℝ) * x) - 1) :=
      mul_le_mul_of_nonneg_left hlogle hx0
    have hlhs : x * Real.log (1 / ((M : ℝ) * x)) = -(x * Real.log x) - x * Real.log (M : ℝ) := by
      rw [hlogeq]; ring
    have hrhs : x * (1 / ((M : ℝ) * x) - 1) = (1 : ℝ) / (M : ℝ) - x := by
      field_simp [ne_of_gt hMpos, ne_of_gt hxpos]
    linarith

private lemma kl_term_eq_zero_iff {M : ℕ} (hM : 1 ≤ M) {x : ℝ} (hx0 : 0 ≤ x) :
    ((1 : ℝ) / (M : ℝ) - x) - (-(x * Real.log x) - x * Real.log (M : ℝ)) = 0 ↔
      x = (1 : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  constructor
  · intro hzero
    rcases hx0.eq_or_lt with rfl | hxpos
    · simp only [zero_mul, neg_zero, sub_zero] at hzero
      have hpos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
      linarith
    · have hMxpos : 0 < (M : ℝ) * x := mul_pos hMpos hxpos
      have hinvpos : 0 < 1 / ((M : ℝ) * x) := div_pos zero_lt_one hMxpos
      have hlogeq : Real.log (1 / ((M : ℝ) * x)) = -(Real.log (M : ℝ) + Real.log x) := by
        rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hMpos) (ne_of_gt hxpos)]
      have hmul_eq : x * Real.log (1 / ((M : ℝ) * x)) = x * (1 / ((M : ℝ) * x) - 1) := by
        have hlhs : x * Real.log (1 / ((M : ℝ) * x)) = -(x * Real.log x) - x * Real.log (M : ℝ) := by
          rw [hlogeq]; ring
        have hrhs : x * (1 / ((M : ℝ) * x) - 1) = (1 : ℝ) / (M : ℝ) - x := by
          field_simp [ne_of_gt hMpos, ne_of_gt hxpos]
        linarith
      have hlog_eq : Real.log (1 / ((M : ℝ) * x)) = 1 / ((M : ℝ) * x) - 1 :=
        mul_left_cancel₀ (ne_of_gt hxpos) hmul_eq
      by_contra hne
      have hinv_ne : 1 / ((M : ℝ) * x) ≠ 1 := by
        intro h1
        apply hne
        have hMx1 : (M : ℝ) * x = 1 := by
          have := (div_eq_one_iff_eq (ne_of_gt hMxpos)).mp h1
          linarith
        field_simp [ne_of_gt hMpos]
        linarith
      have hlt : Real.log (1 / ((M : ℝ) * x)) < 1 / ((M : ℝ) * x) - 1 :=
        Real.log_lt_sub_one_of_pos hinvpos hinv_ne
      linarith
  · intro hx
    rw [hx, one_div, Real.log_inv]
    ring

private lemma log_sub_entropy_eq_kl_sum {M : ℕ} (hM : 1 ≤ M) {p : Fin M → ℝ} (hp : IsRepertoire p) :
    Real.log (M : ℝ) - shannonEntropy p =
      ∑ i : Fin M, (((1 : ℝ) / (M : ℝ) - p i) - (-(p i * Real.log (p i)) - p i * Real.log (M : ℝ))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  unfold shannonEntropy
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, hp.2, one_mul]
  field_simp [hMne]
  ring

private lemma uniformRepertoire_spec {M : ℕ} (hM : 1 ≤ M) :
    IsRepertoire (uniformRepertoire M) ∧
    shannonEntropy (uniformRepertoire M) = Real.log (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  constructor
  · constructor
    · intro _; unfold uniformRepertoire; positivity
    · unfold uniformRepertoire
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hMne]
  · unfold shannonEntropy uniformRepertoire
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div,
      Real.log_inv]
    field_simp [hMne]

theorem solution_shannon_entropy_bounds : TargetShannonEntropyBounds := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M p hM hp
    refine ⟨shannonEntropy_nonneg hp, ?_⟩
    have hdiff : 0 ≤ Real.log (M : ℝ) - shannonEntropy p := by
      rw [log_sub_entropy_eq_kl_sum hM hp]
      exact Finset.sum_nonneg (fun i _ => kl_term_nonneg hM (hp.1 i))
    linarith
  · intro M hM
    exact uniformRepertoire_spec hM
  · intro M p hM hp
    constructor
    · intro heq
      have hsum0 :
          ∑ i : Fin M, (((1 : ℝ) / (M : ℝ) - p i) - (-(p i * Real.log (p i)) - p i * Real.log (M : ℝ))) = 0 := by
        rw [← log_sub_entropy_eq_kl_sum hM hp, heq, sub_self]
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => kl_term_nonneg hM (hp.1 i))).mp hsum0
      funext i
      exact (kl_term_eq_zero_iff hM (hp.1 i)).mp (hall i (Finset.mem_univ i))
    · intro hp_eq
      rw [hp_eq]
      exact (uniformRepertoire_spec hM).2
  · intro M p hM hp
    constructor
    · intro hH0
      have hsum0 : ∑ i : Fin M, -(p i * Real.log (p i)) = 0 := by
        have hrew : shannonEntropy p = ∑ i : Fin M, -(p i * Real.log (p i)) := by
          unfold shannonEntropy
          rw [← Finset.sum_neg_distrib]
        linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => neg_mul_log_nonneg (hp.1 i) (prob_le_one hp i))).mp hsum0
      have h01 : ∀ i : Fin M, p i = 0 ∨ p i = 1 := by
        intro i
        have hi0 : p i * Real.log (p i) = 0 := by
          have := hall i (Finset.mem_univ i)
          linarith
        rcases mul_eq_zero.mp hi0 with hpi | hlog
        · exact Or.inl hpi
        · rcases (hp.1 i).eq_or_lt with h0 | hpos
          · exact Or.inl h0.symm
          · rcases Real.log_eq_zero.mp hlog with h0 | h1 | hm1
            · linarith
            · exact Or.inr h1
            · linarith
      have hex : ∃ k : Fin M, p k ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have h0 : ∑ i : Fin M, p i = 0 := Finset.sum_eq_zero (fun i _ => hnone i)
        linarith [hp.2]
      rcases hex with ⟨k, hk_ne⟩
      have hk1 : p k = 1 := (h01 k).resolve_left hk_ne
      refine ⟨k, ?_⟩
      funext i
      unfold monoclonalRepertoire
      split_ifs with hik
      · rw [hik, hk1]
      · have herase : p k + ∑ j ∈ Finset.univ.erase k, p j = ∑ j : Fin M, p j :=
          Finset.add_sum_erase Finset.univ p (Finset.mem_univ k)
        have hsum_rest : ∑ j ∈ Finset.univ.erase k, p j = 0 := by linarith [hp.2]
        have hrest0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp.1 j)).mp hsum_rest
        exact hrest0 i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
    · rintro ⟨k, rfl⟩
      unfold shannonEntropy monoclonalRepertoire
      have h0 : ∑ i : Fin M, (if i = k then (1 : ℝ) else 0) * Real.log (if i = k then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        split_ifs <;> simp
      linarith

private lemma log_nat_pos_of_two_le {M : ℕ} (hM : 2 ≤ M) : 0 < Real.log (M : ℝ) := by
  apply Real.log_pos
  have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  linarith

private lemma dominantCloneRepertoire_isRepertoire {M : ℕ} (hM : 2 ≤ M) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : IsRepertoire (dominantCloneRepertoire M q) := by
  have hMsub : (0 : ℝ) < (M : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hMsub_ne : (M : ℝ) - 1 ≠ 0 := ne_of_gt hMsub
  let z : Fin M := ⟨0, by omega⟩
  constructor
  · intro i
    unfold dominantCloneRepertoire
    split_ifs
    · exact hq0
    · exact div_nonneg (by linarith) (le_of_lt hMsub)
  · rw [← Finset.add_sum_erase Finset.univ (dominantCloneRepertoire M q) (Finset.mem_univ z)]
    have hz : dominantCloneRepertoire M q z = q := by
      unfold dominantCloneRepertoire
      simp [z]
    have hrest :
        ∑ i ∈ Finset.univ.erase z, dominantCloneRepertoire M q i =
          ∑ _i ∈ Finset.univ.erase z, ((1 - q) / ((M : ℝ) - 1)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ z := (Finset.mem_erase.mp hi).1
      have hval : i.val ≠ 0 := by
        intro h0
        apply hne
        exact Fin.ext h0
      unfold dominantCloneRepertoire
      simp [hval]
    rw [hz, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    field_simp [hMsub_ne]
    ring

private lemma shannonEntropy_dominantCloneRepertoire {M : ℕ} (hM : 2 ≤ M) (q : ℝ) :
    shannonEntropy (dominantCloneRepertoire M q) =
      -(q * Real.log q + (1 - q) * Real.log ((1 - q) / ((M : ℝ) - 1))) := by
  have hMsub : (0 : ℝ) < (M : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hMsub_ne : (M : ℝ) - 1 ≠ 0 := ne_of_gt hMsub
  let z : Fin M := ⟨0, by omega⟩
  unfold shannonEntropy
  rw [← Finset.add_sum_erase Finset.univ
    (fun i => dominantCloneRepertoire M q i * Real.log (dominantCloneRepertoire M q i))
    (Finset.mem_univ z)]
  have hz : dominantCloneRepertoire M q z * Real.log (dominantCloneRepertoire M q z) =
      q * Real.log q := by
    unfold dominantCloneRepertoire
    simp [z]
  have hrest :
      ∑ i ∈ Finset.univ.erase z,
        dominantCloneRepertoire M q i * Real.log (dominantCloneRepertoire M q i) =
      ∑ _i ∈ Finset.univ.erase z,
        (((1 - q) / ((M : ℝ) - 1)) * Real.log ((1 - q) / ((M : ℝ) - 1))) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ z := (Finset.mem_erase.mp hi).1
    have hval : i.val ≠ 0 := by
      intro h0
      apply hne
      exact Fin.ext h0
    unfold dominantCloneRepertoire
    simp [hval]
  rw [hz, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  have hmul : ((M : ℝ) - 1) * (((1 - q) / ((M : ℝ) - 1)) * Real.log ((1 - q) / ((M : ℝ) - 1))) =
      (1 - q) * Real.log ((1 - q) / ((M : ℝ) - 1)) := by
    field_simp [hMsub_ne]
  rw [hmul]

private lemma normalizedClonality_dominant_hasDerivAt {M : ℕ} (hM : 2 ≤ M) {q : ℝ}
    (hq1 : (1 : ℝ) / (M : ℝ) < q) (hq2 : q < 1) :
    HasDerivAt (fun u => normalizedClonality (dominantCloneRepertoire M u))
      (Real.log (((M : ℝ) - 1) * q / (1 - q)) / Real.log (M : ℝ)) q := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hMsub : (0 : ℝ) < (M : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos_of_two_le hM
  have hqpos : 0 < q := lt_trans (div_pos zero_lt_one hMpos) hq1
  have h1qpos : 0 < 1 - q := by linarith
  have hratpos : 0 < (1 - q) / ((M : ℝ) - 1) := div_pos h1qpos hMsub
  have heq : (fun u => normalizedClonality (dominantCloneRepertoire M u)) =
      (fun u => 1 + (u * Real.log u + (1 - u) * Real.log ((1 - u) / ((M : ℝ) - 1))) / Real.log (M : ℝ)) := by
    funext u
    unfold normalizedClonality
    rw [shannonEntropy_dominantCloneRepertoire hM u]
    ring
  rw [heq]
  have hd1 : HasDerivAt (fun u : ℝ => u * Real.log u) (Real.log q + 1) q := by
    have h : HasDerivAt (fun u : ℝ => u * Real.log u) (1 * Real.log q + q * q⁻¹) q :=
      (hasDerivAt_id q).mul (Real.hasDerivAt_log (ne_of_gt hqpos))
    have heq_d : 1 * Real.log q + q * q⁻¹ = Real.log q + 1 := by
      field_simp [ne_of_gt hqpos]
    rwa [heq_d] at h
  have hd_lin : HasDerivAt (fun u : ℝ => 1 - u) (-1) q := by
    have h : HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) q :=
      (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)
    rwa [zero_sub] at h
  have hd_div : HasDerivAt (fun u : ℝ => (1 - u) / ((M : ℝ) - 1)) ((-1) / ((M : ℝ) - 1)) q :=
    hd_lin.div_const ((M : ℝ) - 1)
  have hd_log : HasDerivAt (fun u : ℝ => Real.log ((1 - u) / ((M : ℝ) - 1)))
      (((-1) / ((M : ℝ) - 1)) / ((1 - q) / ((M : ℝ) - 1))) q :=
    hd_div.log (ne_of_gt hratpos)
  have hd2 : HasDerivAt (fun u : ℝ => (1 - u) * Real.log ((1 - u) / ((M : ℝ) - 1)))
      (-(Real.log ((1 - q) / ((M : ℝ) - 1)) + 1)) q := by
    have h : HasDerivAt (fun u : ℝ => (1 - u) * Real.log ((1 - u) / ((M : ℝ) - 1)))
        ((-1) * Real.log ((1 - q) / ((M : ℝ) - 1)) +
          (1 - q) * (((-1) / ((M : ℝ) - 1)) / ((1 - q) / ((M : ℝ) - 1)))) q :=
      hd_lin.mul hd_log
    have heq_d : (-1) * Real.log ((1 - q) / ((M : ℝ) - 1)) +
        (1 - q) * (((-1) / ((M : ℝ) - 1)) / ((1 - q) / ((M : ℝ) - 1))) =
        -(Real.log ((1 - q) / ((M : ℝ) - 1)) + 1) := by
      field_simp [ne_of_gt h1qpos, ne_of_gt hMsub]
      ring
    rwa [heq_d] at h
  have hd_sum : HasDerivAt
      (fun u : ℝ => (u * Real.log u + (1 - u) * Real.log ((1 - u) / ((M : ℝ) - 1))) / Real.log (M : ℝ))
      ((Real.log q + 1 + -(Real.log ((1 - q) / ((M : ℝ) - 1)) + 1)) / Real.log (M : ℝ)) q :=
    (hd1.add hd2).div_const (Real.log (M : ℝ))
  have hd_full : HasDerivAt
      (fun u : ℝ => 1 + (u * Real.log u + (1 - u) * Real.log ((1 - u) / ((M : ℝ) - 1))) / Real.log (M : ℝ))
      (0 + (Real.log q + 1 + -(Real.log ((1 - q) / ((M : ℝ) - 1)) + 1)) / Real.log (M : ℝ)) q :=
    (hasDerivAt_const q (1 : ℝ)).add hd_sum
  have hlog_combine :
      Real.log q - Real.log ((1 - q) / ((M : ℝ) - 1)) =
        Real.log (((M : ℝ) - 1) * q / (1 - q)) := by
    rw [← Real.log_div (ne_of_gt hqpos) (ne_of_gt hratpos)]
    congr 1
    field_simp [ne_of_gt h1qpos, ne_of_gt hMsub]
  have heq_d : 0 + (Real.log q + 1 + -(Real.log ((1 - q) / ((M : ℝ) - 1)) + 1)) / Real.log (M : ℝ) =
      Real.log (((M : ℝ) - 1) * q / (1 - q)) / Real.log (M : ℝ) := by
    rw [zero_add]
    congr 1
    linarith
  rwa [heq_d] at hd_full

theorem solution_normalized_clonality : TargetNormalizedClonality := by
  have hEnt := solution_shannon_entropy_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M p hM hp
    have hM1 : 1 ≤ M := by omega
    have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos_of_two_le hM
    have hlogM_ne : Real.log (M : ℝ) ≠ 0 := ne_of_gt hlogM
    have ⟨hH0, hHle⟩ := hEnt.1 M p hM1 hp
    unfold normalizedClonality
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hdiv : shannonEntropy p / Real.log (M : ℝ) ≤ 1 := (div_le_one hlogM).mpr hHle
      linarith
    · have hdiv : 0 ≤ shannonEntropy p / Real.log (M : ℝ) := div_nonneg hH0 (le_of_lt hlogM)
      linarith
    · constructor
      · intro hC0
        have hdiv : shannonEntropy p / Real.log (M : ℝ) = 1 := by linarith
        have hHeq : shannonEntropy p = Real.log (M : ℝ) :=
          (div_eq_one_iff_eq hlogM_ne).mp hdiv
        exact (hEnt.2.2.1 M p hM1 hp).mp hHeq
      · intro hpu
        have hHeq : shannonEntropy p = Real.log (M : ℝ) := (hEnt.2.2.1 M p hM1 hp).mpr hpu
        rw [hHeq, div_self hlogM_ne, sub_self]
    · constructor
      · intro hC1
        have hdiv : shannonEntropy p / Real.log (M : ℝ) = 0 := by linarith
        have hH0eq : shannonEntropy p = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hlogM_ne
        exact (hEnt.2.2.2 M p hM1 hp).mp hH0eq
      · intro hmono
        have hH0eq : shannonEntropy p = 0 := (hEnt.2.2.2 M p hM1 hp).mpr hmono
        rw [hH0eq, zero_div, sub_zero]
  · intro M p a b δ hM hp hab hba hδpos hδle
    have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos_of_two_le hM
    have hIsRep : IsRepertoire (clonalTransfer p a b δ) := by
      constructor
      · intro i
        unfold clonalTransfer
        split_ifs
        · linarith [hp.1 a]
        · linarith
        · exact hp.1 i
      · have hdiff : ∑ i : Fin M, (clonalTransfer p a b δ i - p i) = 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem]
          have ha_term : clonalTransfer p a b δ a - p a = δ := by
            unfold clonalTransfer; simp
          have hb_term : clonalTransfer p a b δ b - p b = -δ := by
            unfold clonalTransfer; simp [hab.symm]
          have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, (clonalTransfer p a b δ i - p i) = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have hib : i ≠ b := (Finset.mem_erase.mp hi).1
            have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            unfold clonalTransfer
            simp [hia, hib]
          rw [ha_term, hb_term, hrest]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith [hp.2]
    have hHlt : shannonEntropy (clonalTransfer p a b δ) < shannonEntropy p := by
      let g : ℝ → ℝ := fun t => -((p a + t) * Real.log (p a + t)) - ((p b - t) * Real.log (p b - t))
      have hdiff_H : shannonEntropy (clonalTransfer p a b δ) - shannonEntropy p = g δ - g 0 := by
        unfold shannonEntropy
        have hsub :
            (-∑ i : Fin M, clonalTransfer p a b δ i * Real.log (clonalTransfer p a b δ i)) -
            (-∑ i : Fin M, p i * Real.log (p i)) =
              ∑ i : Fin M, (-(clonalTransfer p a b δ i * Real.log (clonalTransfer p a b δ i)) +
                p i * Real.log (p i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
          ring
        rw [hsub]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase (Finset.univ.erase a) _ hb_mem]
        have hrest :
            ∑ i ∈ (Finset.univ.erase a).erase b,
              (-(clonalTransfer p a b δ i * Real.log (clonalTransfer p a b δ i)) +
                p i * Real.log (p i)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hib : i ≠ b := (Finset.mem_erase.mp hi).1
          have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          unfold clonalTransfer
          simp [hia, hib]
        rw [hrest, add_zero]
        unfold clonalTransfer
        simp only [↓reduceIte, hab.symm, g, add_zero, sub_zero]
        ring
      have hg_cont : Continuous g := by
        have h1 : Continuous (fun t : ℝ => (p a + t) * Real.log (p a + t)) :=
          Real.continuous_mul_log.comp (continuous_const.add continuous_id)
        have h2 : Continuous (fun t : ℝ => (p b - t) * Real.log (p b - t)) :=
          Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
        exact h1.neg.sub h2
      have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (p b),
          HasDerivAt g (Real.log (p b - t) - Real.log (p a + t)) t := by
        intro t ht
        have hpa_pos : 0 < p a + t := by linarith [ht.1]
        have hpb_pos : 0 < p b - t := by linarith [ht.2]
        have h1_lin : HasDerivAt (fun s : ℝ => p a + s) 1 t := by
          have h : HasDerivAt (fun s : ℝ => p a + s) (0 + 1) t :=
            (hasDerivAt_const t (p a)).add (hasDerivAt_id t)
          rwa [zero_add] at h
        have h1_log : HasDerivAt (fun s : ℝ => Real.log (p a + s)) (1 / (p a + t)) t :=
          h1_lin.log (ne_of_gt hpa_pos)
        have h1_mul : HasDerivAt (fun s : ℝ => (p a + s) * Real.log (p a + s))
            (Real.log (p a + t) + 1) t := by
          have h : HasDerivAt (fun s : ℝ => (p a + s) * Real.log (p a + s))
              (1 * Real.log (p a + t) + (p a + t) * (1 / (p a + t))) t :=
            h1_lin.mul h1_log
          have heq_d : 1 * Real.log (p a + t) + (p a + t) * (1 / (p a + t)) =
              Real.log (p a + t) + 1 := by
            field_simp [ne_of_gt hpa_pos]
          rwa [heq_d] at h
        have h2_lin : HasDerivAt (fun s : ℝ => p b - s) (-1) t := by
          have h : HasDerivAt (fun s : ℝ => p b - s) (0 - 1) t :=
            (hasDerivAt_const t (p b)).sub (hasDerivAt_id t)
          rwa [zero_sub] at h
        have h2_log : HasDerivAt (fun s : ℝ => Real.log (p b - s)) ((-1) / (p b - t)) t :=
          h2_lin.log (ne_of_gt hpb_pos)
        have h2_mul : HasDerivAt (fun s : ℝ => (p b - s) * Real.log (p b - s))
            (-(Real.log (p b - t) + 1)) t := by
          have h : HasDerivAt (fun s : ℝ => (p b - s) * Real.log (p b - s))
              ((-1) * Real.log (p b - t) + (p b - t) * ((-1) / (p b - t))) t :=
            h2_lin.mul h2_log
          have heq_d : (-1) * Real.log (p b - t) + (p b - t) * ((-1) / (p b - t)) =
              -(Real.log (p b - t) + 1) := by
            field_simp [ne_of_gt hpb_pos]
            ring
          rwa [heq_d] at h
        have hcomb : HasDerivAt g (-(Real.log (p a + t) + 1) - -(Real.log (p b - t) + 1)) t :=
          h1_mul.neg.sub h2_mul
        have heq_d : -(Real.log (p a + t) + 1) - -(Real.log (p b - t) + 1) =
            Real.log (p b - t) - Real.log (p a + t) := by ring
        rwa [heq_d] at hcomb
      have hanti : StrictAntiOn g (Set.Icc 0 (p b)) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc 0 (p b)) hg_cont.continuousOn
        intro t ht
        rw [interior_Icc] at ht
        rw [(hg_deriv t ht).deriv]
        have hpb_pos : 0 < p b - t := by linarith [ht.2]
        have hlt : p b - t < p a + t := by linarith [ht.1]
        have hloglt : Real.log (p b - t) < Real.log (p a + t) := Real.log_lt_log hpb_pos hlt
        linarith
      have hglt : g δ < g 0 :=
        hanti ⟨le_refl 0, by linarith⟩ ⟨le_of_lt hδpos, hδle⟩ hδpos
      linarith
    refine ⟨hIsRep, hHlt, ?_⟩
    unfold normalizedClonality
    have hdivlt : shannonEntropy (clonalTransfer p a b δ) / Real.log (M : ℝ) <
        shannonEntropy p / Real.log (M : ℝ) :=
      div_lt_div_of_pos_right hHlt hlogM
    linarith
  · intro M q1 q2 hM hq1_lo hq12 hq2_hi
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hMsub : (0 : ℝ) < (M : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hMsub_ne : (M : ℝ) - 1 ≠ 0 := ne_of_gt hMsub
    have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos_of_two_le hM
    have hq1_0 : 0 ≤ q1 := le_trans (by positivity) hq1_lo
    have hq2_0 : 0 ≤ q2 := le_trans hq1_0 (le_of_lt hq12)
    refine ⟨dominantCloneRepertoire_isRepertoire hM hq1_0 (le_trans (le_of_lt hq12) hq2_hi),
            dominantCloneRepertoire_isRepertoire hM hq2_0 hq2_hi, ?_⟩
    let f : ℝ → ℝ := fun u => normalizedClonality (dominantCloneRepertoire M u)
    have hf_cont : Continuous f := by
      have heq : f = fun u =>
          1 + (u * Real.log u +
            ((M : ℝ) - 1) * (((1 - u) / ((M : ℝ) - 1)) * Real.log ((1 - u) / ((M : ℝ) - 1)))) /
            Real.log (M : ℝ) := by
        funext u
        show normalizedClonality (dominantCloneRepertoire M u) = _
        unfold normalizedClonality
        rw [shannonEntropy_dominantCloneRepertoire hM u]
        have hmul : ((M : ℝ) - 1) * (((1 - u) / ((M : ℝ) - 1)) * Real.log ((1 - u) / ((M : ℝ) - 1))) =
            (1 - u) * Real.log ((1 - u) / ((M : ℝ) - 1)) := by
          field_simp [hMsub_ne]
        rw [hmul]
        ring
      rw [heq]
      have h1 : Continuous (fun u : ℝ => u * Real.log u) := Real.continuous_mul_log
      have h2 : Continuous (fun u : ℝ =>
          ((1 - u) / ((M : ℝ) - 1)) * Real.log ((1 - u) / ((M : ℝ) - 1))) :=
        Real.continuous_mul_log.comp ((continuous_const.sub continuous_id).div_const _)
      exact continuous_const.add ((h1.add (continuous_const.mul h2)).div_const _)
    have hmono : StrictMonoOn f (Set.Icc ((1 : ℝ) / (M : ℝ)) 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc ((1 : ℝ) / (M : ℝ)) 1) hf_cont.continuousOn
      intro u hu
      rw [interior_Icc] at hu
      rw [(normalizedClonality_dominant_hasDerivAt hM hu.1 hu.2).deriv]
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hMu : 1 < (M : ℝ) * u := by
        have h := (div_lt_iff₀ hMpos).mp hu.1
        linarith
      have hgt1 : 1 < ((M : ℝ) - 1) * u / (1 - u) := (one_lt_div h1u).mpr (by linarith)
      exact div_pos (Real.log_pos hgt1) hlogM
    exact hmono ⟨hq1_lo, le_trans (le_of_lt hq12) hq2_hi⟩ ⟨le_trans hq1_lo (le_of_lt hq12), hq2_hi⟩ hq12
  · intro M q hM hq1 hq2
    have hMpos : (0 : ℝ) < (M : ℝ) := by
      have h2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    have hlogM : 0 < Real.log (M : ℝ) := log_nat_pos_of_two_le hM
    refine ⟨normalizedClonality_dominant_hasDerivAt hM hq1 hq2, ?_⟩
    have h1q : 0 < 1 - q := by linarith
    have hMq : 1 < (M : ℝ) * q := by
      have h := (div_lt_iff₀ hMpos).mp hq1
      linarith
    have hgt1 : 1 < ((M : ℝ) - 1) * q / (1 - q) := (one_lt_div h1q).mpr (by linarith)
    exact div_pos (Real.log_pos hgt1) hlogM

private lemma cloneRatio_eq_exp (N1_0 N2_0 r1 r2 t : ℝ) :
    cloneRatio N1_0 N2_0 r1 r2 t = (N1_0 / N2_0) * Real.exp ((r1 - r2) * t) := by
  unfold cloneRatio cloneCount
  have hsub : (r1 - r2) * t = r1 * t - r2 * t := by ring
  rw [hsub, Real.exp_sub]
  ring

private lemma cloneCount_hasDerivAt (N0 r t : ℝ) :
    HasDerivAt (fun s => cloneCount N0 r s) (r * cloneCount N0 r t) t := by
  unfold cloneCount
  have hlin : HasDerivAt (fun s : ℝ => r * s) r t := by
    have h : HasDerivAt (fun s : ℝ => r * s) (r * 1) t := (hasDerivAt_id t).const_mul r
    rwa [mul_one] at h
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (r * s)) (Real.exp (r * t) * r) t :=
    hlin.exp
  have hmul : HasDerivAt (fun s : ℝ => N0 * Real.exp (r * s)) (N0 * (Real.exp (r * t) * r)) t :=
    hexp.const_mul N0
  have heq_d : N0 * (Real.exp (r * t) * r) = r * (N0 * Real.exp (r * t)) := by ring
  rwa [heq_d] at hmul

theorem solution_two_clone_expansion_ratio : TargetTwoCloneExpansionRatio := by
  refine ⟨?_, ?_, ?_⟩
  · intro N1_0 N2_0 r1 r2 t h1 h2
    have hrat_eq := cloneRatio_eq_exp N1_0 N2_0 r1 r2 t
    refine ⟨hrat_eq, ?_, ?_⟩
    · rw [hrat_eq, Real.log_mul (ne_of_gt (div_pos h1 h2)) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    · have hfn : (fun s => cloneRatio N1_0 N2_0 r1 r2 s) =
          (fun s => (N1_0 / N2_0) * Real.exp ((r1 - r2) * s)) := by
        funext s; exact cloneRatio_eq_exp N1_0 N2_0 r1 r2 s
      rw [hfn, hrat_eq]
      have hlin : HasDerivAt (fun s : ℝ => (r1 - r2) * s) (r1 - r2) t := by
        have h : HasDerivAt (fun s : ℝ => (r1 - r2) * s) ((r1 - r2) * 1) t :=
          (hasDerivAt_id t).const_mul (r1 - r2)
        rwa [mul_one] at h
      have hexp : HasDerivAt (fun s : ℝ => (N1_0 / N2_0) * Real.exp ((r1 - r2) * s))
          ((N1_0 / N2_0) * (Real.exp ((r1 - r2) * t) * (r1 - r2))) t :=
        hlin.exp.const_mul (N1_0 / N2_0)
      have heq_d : (N1_0 / N2_0) * (Real.exp ((r1 - r2) * t) * (r1 - r2)) =
          (r1 - r2) * ((N1_0 / N2_0) * Real.exp ((r1 - r2) * t)) := by ring
      rwa [heq_d] at hexp
  · intro N1_0 N2_0 r1 r2 h1 h12 hr
    have h2 : 0 < N2_0 := lt_trans h1 h12
    have hdr : 0 < r1 - r2 := by linarith
    have hgt1 : 1 < N2_0 / N1_0 := (one_lt_div h1).mpr h12
    have htpos : 0 < crossoverTime N1_0 N2_0 r1 r2 := by
      unfold crossoverTime
      exact div_pos (Real.log_pos hgt1) hdr
    have hcross : cloneRatio N1_0 N2_0 r1 r2 (crossoverTime N1_0 N2_0 r1 r2) = 1 := by
      rw [cloneRatio_eq_exp]
      unfold crossoverTime
      have hmul : (r1 - r2) * (Real.log (N2_0 / N1_0) / (r1 - r2)) = Real.log (N2_0 / N1_0) := by
        field_simp [ne_of_gt hdr]
      rw [hmul, Real.exp_log (div_pos h2 h1)]
      field_simp [ne_of_gt h1, ne_of_gt h2]
    have hmono : ∀ t1 t2 : ℝ, t1 < t2 →
        cloneRatio N1_0 N2_0 r1 r2 t1 < cloneRatio N1_0 N2_0 r1 r2 t2 := by
      intro t1 t2 ht
      rw [cloneRatio_eq_exp, cloneRatio_eq_exp]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ht hdr))
        (div_pos h1 h2)
    refine ⟨htpos, hcross, hmono, ?_, ?_⟩
    · intro t ht
      have hlt1 : cloneRatio N1_0 N2_0 r1 r2 t < 1 := by
        rw [← hcross]
        exact hmono t (crossoverTime N1_0 N2_0 r1 r2) ht
      unfold cloneRatio at hlt1
      have hc2 : 0 < cloneCount N2_0 r2 t := mul_pos h2 (Real.exp_pos _)
      exact (div_lt_one hc2).mp hlt1
    · intro t ht
      have hgt1' : 1 < cloneRatio N1_0 N2_0 r1 r2 t := by
        rw [← hcross]
        exact hmono (crossoverTime N1_0 N2_0 r1 r2) t ht
      unfold cloneRatio at hgt1'
      have hc2 : 0 < cloneCount N2_0 r2 t := mul_pos h2 (Real.exp_pos _)
      exact (one_lt_div hc2).mp hgt1'
  · intro N1_0 N2_0 r1 r2 c t h1 h2
    have hc1 : 0 < cloneCount N1_0 r1 t := mul_pos h1 (Real.exp_pos _)
    have hc2 : 0 < cloneCount N2_0 r2 t := mul_pos h2 (Real.exp_pos _)
    have hsum : 0 < cloneCount N1_0 r1 t + cloneCount N2_0 r2 t := add_pos hc1 hc2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold twoCloneFreq
      exact div_pos hc1 hsum
    · unfold twoCloneFreq
      exact (div_lt_one hsum).mpr (by linarith)
    · unfold twoCloneFreq
      have hd1 := cloneCount_hasDerivAt N1_0 r1 t
      have hd2 := cloneCount_hasDerivAt N2_0 r2 t
      have hd : HasDerivAt
          (fun s => cloneCount N1_0 r1 s / (cloneCount N1_0 r1 s + cloneCount N2_0 r2 s))
          ((r1 * cloneCount N1_0 r1 t * (cloneCount N1_0 r1 t + cloneCount N2_0 r2 t) -
            cloneCount N1_0 r1 t * (r1 * cloneCount N1_0 r1 t + r2 * cloneCount N2_0 r2 t)) /
            (cloneCount N1_0 r1 t + cloneCount N2_0 r2 t) ^ 2) t :=
        hd1.div (hd1.add hd2) (ne_of_gt hsum)
      have heq_d :
          (r1 * cloneCount N1_0 r1 t * (cloneCount N1_0 r1 t + cloneCount N2_0 r2 t) -
            cloneCount N1_0 r1 t * (r1 * cloneCount N1_0 r1 t + r2 * cloneCount N2_0 r2 t)) /
            (cloneCount N1_0 r1 t + cloneCount N2_0 r2 t) ^ 2 =
          (r1 - r2) * (cloneCount N1_0 r1 t / (cloneCount N1_0 r1 t + cloneCount N2_0 r2 t)) *
            (1 - cloneCount N1_0 r1 t / (cloneCount N1_0 r1 t + cloneCount N2_0 r2 t)) := by
        field_simp [ne_of_gt hsum]
        ring
      rwa [heq_d] at hd
    · rw [cloneRatio_eq_exp, cloneRatio_eq_exp]
      have hr : (r1 + c) - (r2 + c) = r1 - r2 := by ring
      rw [hr]
    · unfold twoCloneFreq cloneCount
      have he1 : Real.exp ((r1 + c) * t) = Real.exp (r1 * t) * Real.exp (c * t) := by
        rw [add_mul, Real.exp_add]
      have he2 : Real.exp ((r2 + c) * t) = Real.exp (r2 * t) * Real.exp (c * t) := by
        rw [add_mul, Real.exp_add]
      rw [he1, he2]
      have hce : Real.exp (c * t) ≠ 0 := ne_of_gt (Real.exp_pos _)
      have hsum' : N1_0 * Real.exp (r1 * t) + N2_0 * Real.exp (r2 * t) ≠ 0 := by
        exact ne_of_gt (add_pos (mul_pos h1 (Real.exp_pos _)) (mul_pos h2 (Real.exp_pos _)))
      field_simp [hce, hsum']

end BioProblems.Proofs.CARTClonalKinetics
