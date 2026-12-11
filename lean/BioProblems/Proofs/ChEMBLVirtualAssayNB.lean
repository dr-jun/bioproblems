import BioProblems.Statements.ChEMBLVirtualAssayNB

/-!
# Verified Proofs for ChEMBL Virtual Assay Benchmark (Naive Bayes, ROC-AUC, Assay Discordance)

Machine-checked Lean 4 proofs for Mayr, Klambauer, Unterthiner, Steijaert, Wegner, Ceulemans,
Clevert & Hochreiter (2018), *Chemical Science* 9:5441–5451 (`PMC6011237`):
1. Laplacian-adjusted Naive Bayes feature log-enrichment and log-odds weights
   (`solution_laplacian_nb_feature_weights`).
2. Exact ROC-AUC / Mann–Whitney U bounds, inversion symmetries, monotone invariance, and
   separation criteria (`solution_roc_auc_mann_whitney`).
3. Virtual-vs-surrogate binary assay parity decomposition, triangle inequality, and two-sided
   discordance/accuracy transfer bounds (`solution_virtual_surrogate_discordance`).
-/

namespace BioProblems.Proofs.ChEMBLVirtualAssayNB

open BioProblems.Statements.ChEMBLVirtualAssayNB

private lemma laplacianCorrProb_bounds {A B p K : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hp0 : 0 < p) (hp1 : p < 1) (hK : 0 < K) :
    0 < laplacianCorrProb A B p K ∧ laplacianCorrProb A B p K < 1 := by
  unfold laplacianCorrProb
  have hBK : 0 < B + K := by linarith
  have hnum : 0 < A + p * K := by nlinarith
  have hlt : A + p * K < B + K := by nlinarith
  exact ⟨div_pos hnum hBK, (div_lt_one hBK).mpr hlt⟩

private lemma oddsRatio_rewrite {A B p K : ℝ} (hBK : B + K ≠ 0) :
    (laplacianCorrProb A B p K * (1 - p)) / ((1 - laplacianCorrProb A B p K) * p) =
      ((A + p * K) * (1 - p)) / (((B - A) + (1 - p) * K) * p) := by
  unfold laplacianCorrProb
  have h1 : 1 - (A + p * K) / (B + K) = ((B - A) + (1 - p) * K) / (B + K) := by
    field_simp [hBK]
    ring
  rw [h1]
  field_simp [hBK]

theorem solution_laplacian_nb_feature_weights : TargetLaplacianNBFeatureWeights := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B p K hA hAB hp0 hp1 hK
    have ⟨hP0, hP1⟩ := laplacianCorrProb_bounds hA hAB hp0 hp1 hK
    have hBK : 0 < B + K := by linarith
    have h1p : 0 < 1 - p := by linarith
    have h1P : 0 < 1 - laplacianCorrProb A B p K := by linarith
    have hratio_pos : 0 < laplacianCorrProb A B p K / p := div_pos hP0 hp0
    have hodds_pos :
        0 < (laplacianCorrProb A B p K * (1 - p)) / ((1 - laplacianCorrProb A B p K) * p) :=
      div_pos (mul_pos hP0 h1p) (mul_pos h1P hp0)
    have hlo_arg : K / (B + K) ≤ laplacianCorrProb A B p K / p := by
      unfold laplacianCorrProb
      have hden : 0 < p * (B + K) := mul_pos hp0 hBK
      have hrw : (A + p * K) / (B + K) / p = (A + p * K) / (p * (B + K)) := by
        field_simp [ne_of_gt hp0, ne_of_gt hBK]
      rw [hrw, div_le_div_iff₀ hBK hden]
      nlinarith
    have hhi_arg : laplacianCorrProb A B p K / p ≤ 1 / p :=
      div_le_div_of_nonneg_right (le_of_lt hP1) (le_of_lt hp0)
    refine ⟨hP0, hP1, hratio_pos, hodds_pos, ?_, ?_⟩
    · unfold nbFeatureWeight
      exact Real.log_le_log (div_pos hK hBK) hlo_arg
    · unfold nbFeatureWeight
      exact Real.log_le_log hratio_pos hhi_arg
  · intro A B p hA hAB hp0 _hp1
    unfold nbFeatureWeight laplacianCorrProb
    congr 1
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have hden1 : B + 1 / p ≠ 0 := by
      have : 0 < 1 / p := div_pos one_pos hp0
      linarith
    have hden2 : p * B + 1 ≠ 0 := by nlinarith
    field_simp [hp_ne, hden1, hden2]
  · intro A B p K hA hB hp0 hK
    have hBK : 0 < B + K := by linarith
    have hnum : 0 < A + p * K := by nlinarith
    have h1 : HasDerivAt (fun a : ℝ => a + p * K) 1 A :=
      (hasDerivAt_id A).add_const (p * K)
    have h2 : HasDerivAt (fun a : ℝ => (a + p * K) / (B + K)) (1 / (B + K)) A :=
      h1.div_const (B + K)
    have h3 : HasDerivAt (fun a : ℝ => (a + p * K) / (B + K) / p) (1 / (B + K) / p) A :=
      h2.div_const p
    have hne : (A + p * K) / (B + K) / p ≠ 0 :=
      ne_of_gt (div_pos (div_pos hnum hBK) hp0)
    have h4 := h3.log hne
    have hderiv_eq : (1 / (B + K) / p) / ((A + p * K) / (B + K) / p) = 1 / (A + p * K) := by
      field_simp [ne_of_gt hBK, ne_of_gt hp0, ne_of_gt hnum]
    rw [hderiv_eq] at h4
    exact h4
  · intro A1 A2 B p K hA1 hA12 hA2B hp0 hp1 hK
    have hBK : 0 < B + K := by linarith
    have hBK_ne : B + K ≠ 0 := ne_of_gt hBK
    have h1p : 0 < 1 - p := by linarith
    have hnum1 : 0 < A1 + p * K := by nlinarith
    have hden1 : 0 < ((B - A1) + (1 - p) * K) * p := mul_pos (by nlinarith) hp0
    have hden2 : 0 < ((B - A2) + (1 - p) * K) * p := mul_pos (by nlinarith) hp0
    constructor
    · unfold nbFeatureWeight laplacianCorrProb
      apply Real.log_lt_log (div_pos (div_pos hnum1 hBK) hp0)
      exact div_lt_div_of_pos_right (div_lt_div_of_pos_right (by linarith) hBK) hp0
    · unfold nbLogOddsWeight
      rw [oddsRatio_rewrite hBK_ne, oddsRatio_rewrite hBK_ne]
      apply Real.log_lt_log (div_pos (mul_pos hnum1 h1p) hden1)
      rw [div_lt_div_iff₀ hden1 hden2]
      have hdiff :
          (A2 + p * K) * (1 - p) * (((B - A1) + (1 - p) * K) * p) -
            (A1 + p * K) * (1 - p) * (((B - A2) + (1 - p) * K) * p) =
          (A2 - A1) * (B + K) * p * (1 - p) := by ring
      have hpos : 0 < (A2 - A1) * (B + K) * p * (1 - p) :=
        mul_pos (mul_pos (mul_pos (by linarith) hBK) hp0) h1p
      linarith
  · intro A B p K hA hAB hp0 hp1 hK
    have hBK : 0 < B + K := by linarith
    have hBK_ne : B + K ≠ 0 := ne_of_gt hBK
    have h1p : 0 < 1 - p := by linarith
    have hnum : 0 < A + p * K := by nlinarith
    have hden_w : 0 < p * (B + K) := mul_pos hp0 hBK
    have hden_lor : 0 < ((B - A) + (1 - p) * K) * p := mul_pos (by nlinarith) hp0
    have hrw_w : laplacianCorrProb A B p K / p = (A + p * K) / (p * (B + K)) := by
      unfold laplacianCorrProb
      field_simp [ne_of_gt hp0, hBK_ne]
    have hpos_w : 0 < (A + p * K) / (p * (B + K)) := div_pos hnum hden_w
    have hpos_lor : 0 < ((A + p * K) * (1 - p)) / (((B - A) + (1 - p) * K) * p) :=
      div_pos (mul_pos hnum h1p) hden_lor
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold nbFeatureWeight
      rw [hrw_w, Real.log_eq_zero]
      constructor
      · intro h
        have heq1 : (A + p * K) / (p * (B + K)) = 1 := by
          rcases h with h0 | h1 | hm1
          · linarith
          · exact h1
          · linarith
        have := (div_eq_one_iff_eq (ne_of_gt hden_w)).mp heq1
        linarith
      · intro hEq
        right; left
        rw [div_eq_one_iff_eq (ne_of_gt hden_w)]
        linarith
    · unfold nbFeatureWeight
      rw [hrw_w, Real.log_pos_iff (le_of_lt hpos_w), one_lt_div hden_w]
      constructor <;> intro h <;> linarith
    · unfold nbLogOddsWeight
      rw [oddsRatio_rewrite hBK_ne, Real.log_eq_zero]
      constructor
      · intro h
        have heq1 : ((A + p * K) * (1 - p)) / (((B - A) + (1 - p) * K) * p) = 1 := by
          rcases h with h0 | h1 | hm1
          · linarith
          · exact h1
          · linarith
        have := (div_eq_one_iff_eq (ne_of_gt hden_lor)).mp heq1
        linarith
      · intro hEq
        right; left
        rw [div_eq_one_iff_eq (ne_of_gt hden_lor)]
        linarith
    · unfold nbLogOddsWeight
      rw [oddsRatio_rewrite hBK_ne, Real.log_pos_iff (le_of_lt hpos_lor), one_lt_div hden_lor]
      constructor <;> intro h <;> linarith

private lemma mwKernel_nonneg (a b : ℝ) : 0 ≤ mwKernel a b := by
  unfold mwKernel
  split_ifs <;> norm_num

private lemma mwKernel_le_one (a b : ℝ) : mwKernel a b ≤ 1 := by
  unfold mwKernel
  split_ifs <;> norm_num

private lemma mwKernel_neg_add (a b : ℝ) : mwKernel (-a) (-b) + mwKernel a b = 1 := by
  unfold mwKernel
  by_cases h1 : b < a
  · have h2 : ¬ (-b < -a) := by linarith
    have h3 : ¬ (-a = -b) := by linarith
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2
      norm_num
    · have hlt : a < b := lt_of_le_of_ne (le_of_not_gt h1) h2
      have hneg : -b < -a := by linarith
      simp [h1, h2, hneg]

private lemma mwKernel_swap_add (a b : ℝ) : mwKernel b a + mwKernel a b = 1 := by
  unfold mwKernel
  by_cases h1 : b < a
  · have h2 : ¬ (a < b) := by linarith
    have h3 : ¬ (b = a) := by linarith
    simp [h1, h2, h3]
  · by_cases h2 : a = b
    · subst h2
      norm_num
    · have hlt : a < b := lt_of_le_of_ne (le_of_not_gt h1) h2
      simp [h1, h2, hlt]

private lemma mwKernel_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (a b : ℝ) :
    mwKernel (f a) (f b) = mwKernel a b := by
  unfold mwKernel
  simp [hf.lt_iff_lt, hf.injective.eq_iff]

private lemma mwKernel_eq_one_iff (a b : ℝ) : mwKernel a b = 1 ↔ b < a := by
  unfold mwKernel
  by_cases h1 : b < a
  · simp [h1]
  · by_cases h2 : a = b
    · simp [h2]
    · simp [h1, h2]

private lemma mwKernel_eq_zero_iff (a b : ℝ) : mwKernel a b = 0 ↔ a < b := by
  unfold mwKernel
  by_cases h1 : b < a
  · simp [h1]
    linarith
  · by_cases h2 : a = b
    · subst h2
      simp
    · have hlt : a < b := lt_of_le_of_ne (le_of_not_gt h1) h2
      simp [h1, h2, hlt]

theorem solution_roc_auc_mann_whitney : TargetROCAUCMannWhitney := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n sPos sNeg hm hn
    unfold rocAUC
    have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
    have hsum_nonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, mwKernel (sPos i) (sNeg j) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mwKernel_nonneg _ _
    have hsum_le :
        ∑ i : Fin m, ∑ j : Fin n, mwKernel (sPos i) (sNeg j) ≤ (m : ℝ) * (n : ℝ) := by
      calc ∑ i : Fin m, ∑ j : Fin n, mwKernel (sPos i) (sNeg j)
          ≤ ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mwKernel_le_one _ _
        _ = (m : ℝ) * (n : ℝ) := by simp
    exact ⟨div_nonneg hsum_nonneg (le_of_lt hmn), (div_le_one hmn).mpr hsum_le⟩
  · intro m n sPos sNeg hm hn
    have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
    have hmn_ne : (m : ℝ) * (n : ℝ) ≠ 0 := ne_of_gt hmn
    constructor
    · have hadd :
          rocAUC (fun i => -sPos i) (fun j => -sNeg j) + rocAUC sPos sNeg = 1 := by
        unfold rocAUC
        rw [← add_div]
        have hsum :
            (∑ i : Fin m, ∑ j : Fin n, mwKernel (-sPos i) (-sNeg j)) +
              (∑ i : Fin m, ∑ j : Fin n, mwKernel (sPos i) (sNeg j)) = (m : ℝ) * (n : ℝ) := by
          rw [← Finset.sum_add_distrib]
          have hinner :
              ∀ i : Fin m,
                (∑ j : Fin n, mwKernel (-sPos i) (-sNeg j)) +
                  (∑ j : Fin n, mwKernel (sPos i) (sNeg j)) = (n : ℝ) := by
            intro i
            rw [← Finset.sum_add_distrib]
            simp [mwKernel_neg_add]
          simp [hinner]
        rw [hsum, div_self hmn_ne]
      linarith
    · have hadd : rocAUC sNeg sPos + rocAUC sPos sNeg = 1 := by
        unfold rocAUC
        rw [mul_comm (n : ℝ) (m : ℝ), ← add_div]
        have hsum :
            (∑ j : Fin n, ∑ i : Fin m, mwKernel (sNeg j) (sPos i)) +
              (∑ i : Fin m, ∑ j : Fin n, mwKernel (sPos i) (sNeg j)) = (m : ℝ) * (n : ℝ) := by
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          have hinner :
              ∀ i : Fin m,
                (∑ j : Fin n, mwKernel (sNeg j) (sPos i)) +
                  (∑ j : Fin n, mwKernel (sPos i) (sNeg j)) = (n : ℝ) := by
            intro i
            rw [← Finset.sum_add_distrib]
            simp [mwKernel_swap_add]
          simp [hinner]
        rw [hsum, div_self hmn_ne]
      linarith
  · intro m n c hm hn
    unfold rocAUC mwKernel
    have hmn_ne : (m : ℝ) * (n : ℝ) ≠ 0 :=
      ne_of_gt (mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn))
    simp
    field_simp [hmn_ne]
  · intro m n f sPos sNeg hf
    unfold rocAUC
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact mwKernel_strictMono hf (sPos i) (sNeg j)
  · intro m n sPos sNeg hm hn
    have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
    have hmn_ne : (m : ℝ) * (n : ℝ) ≠ 0 := ne_of_gt hmn
    constructor
    · unfold rocAUC
      rw [div_eq_one_iff_eq hmn_ne]
      have hconst : (m : ℝ) * (n : ℝ) = ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) := by simp
      rw [hconst]
      constructor
      · intro heq
        have houter :
            ∀ i ∈ (Finset.univ : Finset (Fin m)),
              (∑ j : Fin n, mwKernel (sPos i) (sNeg j)) = ∑ _j : Fin n, (1 : ℝ) :=
          (Finset.sum_eq_sum_iff_of_le (fun i _ =>
            Finset.sum_le_sum fun j _ => mwKernel_le_one _ _)).mp heq
        intro i j
        have hi := houter i (Finset.mem_univ i)
        have hinner :=
          (Finset.sum_eq_sum_iff_of_le (fun j' _ => mwKernel_le_one (sPos i) (sNeg j'))).mp hi
        exact (mwKernel_eq_one_iff _ _).mp (hinner j (Finset.mem_univ j))
      · intro hlt
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact (mwKernel_eq_one_iff _ _).mpr (hlt i j)
    · unfold rocAUC
      rw [div_eq_zero_iff]
      simp only [hmn_ne, or_false]
      constructor
      · intro h0
        have houter :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
            Finset.sum_nonneg fun j _ => mwKernel_nonneg (sPos i) (sNeg j))).mp h0
        intro i j
        have hi := houter i (Finset.mem_univ i)
        have hinner :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => mwKernel_nonneg (sPos i) (sNeg j'))).mp hi
        exact (mwKernel_eq_zero_iff _ _).mp (hinner j (Finset.mem_univ j))
      · intro hlt
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        exact (mwKernel_eq_zero_iff _ _).mpr (hlt i j)

private lemma bool_acc_add_disc (a b : Bool) :
    (if a = b then (1 : ℝ) else 0) + (if a ≠ b then (1 : ℝ) else 0) = 1 := by
  cases a <;> cases b <;> norm_num

private lemma bool_parity_disc (a b c : Bool) :
    (if a ≠ c then (1 : ℝ) else 0) =
      (if a ≠ b then (1 : ℝ) else 0) + (if b ≠ c then (1 : ℝ) else 0) -
        2 * (if a ≠ b ∧ b ≠ c then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> cases c <;> norm_num

private lemma bool_joint_le_left (a b c : Bool) :
    (if a ≠ b ∧ b ≠ c then (1 : ℝ) else 0) ≤ (if a ≠ b then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> cases c <;> norm_num

private lemma bool_joint_le_right (a b c : Bool) :
    (if a ≠ b ∧ b ≠ c then (1 : ℝ) else 0) ≤ (if b ≠ c then (1 : ℝ) else 0) := by
  cases a <;> cases b <;> cases c <;> norm_num

private lemma assay_acc_add_disc {N : ℕ} (u v : Fin N → Bool) (hN : 0 < N) :
    assayAccuracy u v + assayDiscordance u v = 1 := by
  unfold assayAccuracy assayDiscordance
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  rw [← add_div, ← Finset.sum_add_distrib]
  have hsum :
      (∑ k : Fin N, ((if u k = v k then (1 : ℝ) else 0) +
        (if u k ≠ v k then (1 : ℝ) else 0))) = (N : ℝ) := by
    calc ∑ k : Fin N, ((if u k = v k then (1 : ℝ) else 0) +
            (if u k ≠ v k then (1 : ℝ) else 0))
        = ∑ _k : Fin N, (1 : ℝ) :=
          Finset.sum_congr rfl fun k _ => bool_acc_add_disc (u k) (v k)
      _ = (N : ℝ) := by simp
  rw [hsum, div_self hN_ne]

private lemma assay_disc_symm {N : ℕ} (u v : Fin N → Bool) :
    assayDiscordance u v = assayDiscordance v u := by
  unfold assayDiscordance
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : u k = v k
  · simp [h]
  · have h' : v k ≠ u k := Ne.symm h
    simp [h, h']

private lemma assay_disc_parity {N : ℕ} (u v w : Fin N → Bool) :
    assayDiscordance u w =
      assayDiscordance u v + assayDiscordance v w - 2 * jointDiscordance u v w := by
  unfold assayDiscordance jointDiscordance
  have hsum :
      (∑ k : Fin N, if u k ≠ w k then (1 : ℝ) else 0) =
        (∑ k : Fin N, if u k ≠ v k then (1 : ℝ) else 0) +
        (∑ k : Fin N, if v k ≠ w k then (1 : ℝ) else 0) -
        2 * (∑ k : Fin N, if u k ≠ v k ∧ v k ≠ w k then (1 : ℝ) else 0) := by
    calc ∑ k : Fin N, (if u k ≠ w k then (1 : ℝ) else 0)
        = ∑ k : Fin N, ((if u k ≠ v k then (1 : ℝ) else 0) +
            (if v k ≠ w k then (1 : ℝ) else 0) -
            2 * (if u k ≠ v k ∧ v k ≠ w k then (1 : ℝ) else 0)) :=
          Finset.sum_congr rfl fun k _ => bool_parity_disc (u k) (v k) (w k)
      _ = (∑ k : Fin N, ((if u k ≠ v k then (1 : ℝ) else 0) +
            (if v k ≠ w k then (1 : ℝ) else 0))) -
          (∑ k : Fin N, 2 * (if u k ≠ v k ∧ v k ≠ w k then (1 : ℝ) else 0)) :=
          Finset.sum_sub_distrib _ _
      _ = (∑ k : Fin N, if u k ≠ v k then (1 : ℝ) else 0) +
          (∑ k : Fin N, if v k ≠ w k then (1 : ℝ) else 0) -
          2 * (∑ k : Fin N, if u k ≠ v k ∧ v k ≠ w k then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  ring

private lemma joint_disc_nonneg {N : ℕ} (u v w : Fin N → Bool) :
    0 ≤ jointDiscordance u v w := by
  unfold jointDiscordance
  refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (Nat.cast_nonneg N)
  split_ifs <;> norm_num

private lemma assay_disc_triangle {N : ℕ} (u v w : Fin N → Bool) :
    assayDiscordance u w ≤ assayDiscordance u v + assayDiscordance v w := by
  have hp := assay_disc_parity u v w
  have hj := joint_disc_nonneg u v w
  linarith

theorem solution_virtual_surrogate_discordance : TargetVirtualSurrogateDiscordance := by
  intro N yVirt ySurr yTrue hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcomp_vt : assayAccuracy yVirt yTrue + assayDiscordance yVirt yTrue = 1 :=
    assay_acc_add_disc yVirt yTrue hN
  have hcomp_st : assayAccuracy ySurr yTrue + assayDiscordance ySurr yTrue = 1 :=
    assay_acc_add_disc ySurr yTrue hN
  have hcomp_vs : assayAccuracy yVirt ySurr + assayDiscordance yVirt ySurr = 1 :=
    assay_acc_add_disc yVirt ySurr hN
  have hsym_vs : assayDiscordance yVirt ySurr = assayDiscordance ySurr yVirt :=
    assay_disc_symm yVirt ySurr
  have hdisc_nonneg : 0 ≤ assayDiscordance yVirt yTrue := by
    unfold assayDiscordance
    refine div_nonneg (Finset.sum_nonneg fun k _ => ?_) (le_of_lt hN_pos)
    split_ifs <;> norm_num
  have hdisc_le_one : assayDiscordance yVirt yTrue ≤ 1 := by
    unfold assayDiscordance
    rw [div_le_one hN_pos]
    calc ∑ k : Fin N, (if yVirt k ≠ yTrue k then (1 : ℝ) else 0)
        ≤ ∑ _k : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => by split_ifs <;> norm_num
      _ = (N : ℝ) := by simp
  have hpar := assay_disc_parity yVirt ySurr yTrue
  have hj_nonneg := joint_disc_nonneg yVirt ySurr yTrue
  have hj_le_vs : jointDiscordance yVirt ySurr yTrue ≤ assayDiscordance yVirt ySurr := by
    unfold jointDiscordance assayDiscordance
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
    exact Finset.sum_le_sum fun k _ => bool_joint_le_left (yVirt k) (ySurr k) (yTrue k)
  have hj_le_st : jointDiscordance yVirt ySurr yTrue ≤ assayDiscordance ySurr yTrue := by
    unfold jointDiscordance assayDiscordance
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hN_pos)
    exact Finset.sum_le_sum fun k _ => bool_joint_le_right (yVirt k) (ySurr k) (yTrue k)
  have htri_vt := assay_disc_triangle yVirt ySurr yTrue
  have htri_st : assayDiscordance ySurr yTrue ≤ assayDiscordance ySurr yVirt + assayDiscordance yVirt yTrue :=
    assay_disc_triangle ySurr yVirt yTrue
  have htri_vs : assayDiscordance yVirt ySurr ≤ assayDiscordance yVirt yTrue + assayDiscordance yTrue ySurr :=
    assay_disc_triangle yVirt yTrue ySurr
  have hsym_st : assayDiscordance yTrue ySurr = assayDiscordance ySurr yTrue :=
    assay_disc_symm yTrue ySurr
  refine ⟨hcomp_vt, hdisc_nonneg, hdisc_le_one, hsym_vs, hpar, hj_nonneg,
    le_min hj_le_vs hj_le_st, htri_vt, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · linarith
  · linarith
  · have habs : |assayAccuracy yVirt ySurr - assayAccuracy ySurr yTrue| ≤ assayDiscordance yVirt yTrue := by
      rw [abs_le]
      constructor <;> linarith
    linarith

end BioProblems.Proofs.ChEMBLVirtualAssayNB
