import BioProblems.Statements.WideDTABindingAffinityMetrics

/-!
# Formal Proofs for WideDTA: Prediction of Drug-Target Binding Affinity

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites for
Hakime Ozturk, Elif Ozkirimli, and Arzucan Ozgur (2019), *WideDTA: prediction of drug-target
binding affinity*, arXiv:1902.04166:
1. Davis `pK_d` conversion, strict antitonicity, multiplicative-to-additive fold-change scaling,
   thermodynamic `Delta Delta G` correspondence, and 4-channel word-window / CNN combinatorics.
2. Concordance Index (`Eq. 1 / eq:10`) bounds `[0, 1]`, anti-symmetry, exact extremizers,
   strict-monotone invariance (predictions & targets), permutation invariance, and Davis `K_d` law.
3. Companion Roy `r_m^2` metric: exact finite-sample zero-intercept residual identity
   `r^2 - r_0^2 = n * alpha_hat^2 * SSP / (SST * sum p_i^2) >= 0`, bounds, negativity witness under
   large shift bias, strict monotonicity, Roy `r_m^2 > 1/2` necessary bounds, and `y <-> p` asymmetry.
4. MSE (`Eq. 2 / eq:11`) and Pearson correlation (`Eq. 3 / eq:12`): bias-variance-correlation
   decomposition, Cauchy-Schwarz `[-1, 1]`, symmetry, affine invariance / sign flip, and sharp
   target-variance bound `(1 - r^2) * Var(y) <= MSE`.
5. Complete Tables 1-5 benchmark audit, Chk1 case study, and 5 verbatim published errata audited
   directly against `template.tex` (`arXiv:1902.04166`).
-/

namespace BioProblems.WideDTABindingAffinityMetrics

noncomputable section

open Finset
open scoped Classical

/-! ### Internal Algebraic Helper Lemmas for Finite-Sample Statistics -/

private lemma log10_pos : (0 : ℝ) < Real.log 10 :=
  Real.log_pos (by norm_num)

private lemma log10_ne_zero : Real.log 10 ≠ 0 :=
  ne_of_gt log10_pos

private lemma sum_centered_eq_zero {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (x i - vecMean x) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold vecMean
  field_simp [hnR]
  ring

private lemma sumSq_eq_sumSqDev_add {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    sumSq x = sumSqDev x + (n : ℝ) * vecMean x ^ 2 := by
  have hc := sum_centered_eq_zero hn x
  have hexp : ∑ i : Fin n, x i ^ 2 =
      ∑ i : Fin n, ((x i - vecMean x) ^ 2 + 2 * vecMean x * (x i - vecMean x) + vecMean x ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold sumSq sumSqDev
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hc, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma dotProd_eq_sumCrossDev_add {n : ℕ} (hn : 0 < n) (p y : Fin n → ℝ) :
    dotProd p y = sumCrossDev p y + (n : ℝ) * vecMean p * vecMean y := by
  have hcp := sum_centered_eq_zero hn p
  have hcy := sum_centered_eq_zero hn y
  have hexp : ∑ i : Fin n, p i * y i =
      ∑ i : Fin n, ((p i - vecMean p) * (y i - vecMean y) +
        vecMean y * (p i - vecMean p) + vecMean p * (y i - vecMean y) + vecMean p * vecMean y) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  unfold dotProd sumCrossDev
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcp, mul_zero, add_zero, ← Finset.mul_sum, hcy, mul_zero, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sumCrossDev_sq_le {n : ℕ} (p y : Fin n → ℝ) :
    sumCrossDev p y ^ 2 ≤ sumSqDev p * sumSqDev y := by
  unfold sumCrossDev sumSqDev
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => p i - vecMean p) (fun i => y i - vecMean y)

private lemma pearsonR_sq_eq {n : ℕ} (hn : 0 < n) (p y : Fin n → ℝ)
    (hp : 0 < sumSqDev p) (hy : 0 < sumSqDev y) :
    pearsonR p y ^ 2 = sumCrossDev p y ^ 2 / (sumSqDev p * sumSqDev y) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hvp : 0 < sampleVar p := div_pos hp hnPos
  have hvy : 0 < sampleVar y := div_pos hy hnPos
  unfold pearsonR sampleCov sampleStd
  rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hvp), Real.sq_sqrt (le_of_lt hvy)]
  unfold sampleVar
  have hnNe : (n : ℝ) ≠ 0 := ne_of_gt hnPos
  have hpNe : sumSqDev p ≠ 0 := ne_of_gt hp
  have hyNe : sumSqDev y ≠ 0 := ne_of_gt hy
  field_simp [hnNe, hpNe, hyNe]

private lemma sumSqDev_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sumSqDev x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma sampleVar_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ sampleVar x :=
  div_nonneg (sumSqDev_nonneg x) (Nat.cast_nonneg n)

private lemma vecMean_affine {n : ℕ} (hn : 0 < n) (a b : ℝ) (x : Fin n → ℝ) :
    vecMean (fun i => a * x i + b) = a * vecMean x + b := by
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold vecMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnNe]

private lemma sumSqDev_affine {n : ℕ} (hn : 0 < n) (a b : ℝ) (x : Fin n → ℝ) :
    sumSqDev (fun i => a * x i + b) = a ^ 2 * sumSqDev x := by
  unfold sumSqDev
  rw [vecMean_affine hn]
  have hcongr : ∑ i : Fin n, (a * x i + b - (a * vecMean x + b)) ^ 2 =
      ∑ i : Fin n, a ^ 2 * (x i - vecMean x) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hcongr, ← Finset.mul_sum]

private lemma sumCrossDev_affine_left {n : ℕ} (hn : 0 < n) (a b : ℝ) (p y : Fin n → ℝ) :
    sumCrossDev (fun i => a * p i + b) y = a * sumCrossDev p y := by
  unfold sumCrossDev
  rw [vecMean_affine hn]
  have hcongr : ∑ i : Fin n, (a * p i + b - (a * vecMean p + b)) * (y i - vecMean y) =
      ∑ i : Fin n, a * ((p i - vecMean p) * (y i - vecMean y)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hcongr, ← Finset.mul_sum]

/-! ### Suite 1: Davis `pK_d` Conversion, Fold-Change Scaling & 4-Channel Word Architecture -/

theorem solution_davis_pkd_and_word_architecture :
    -- (1) Exact Davis anchors (10000 nM <-> pK_d = 5 at L92, 1 nM <-> 9, 1 M <-> 0) & invertibility
    (pKdFromKdNm 10000 = 5 ∧ pKdFromKdNm 1 = 9 ∧ pKdFromKdNm 1000000000 = 0 ∧
      (∀ kdNm : ℝ, 0 < kdNm → kdNmFromPKd (pKdFromKdNm kdNm) = kdNm) ∧
      (∀ pkd : ℝ, pKdFromKdNm (kdNmFromPKd pkd) = pkd)) ∧
    -- (2) Strict antitonicity: stronger binding (smaller K_d) <-> strictly larger pK_d
    (∀ k1 k2 : ℝ, 0 < k1 → 0 < k2 → (pKdFromKdNm k2 < pKdFromKdNm k1 ↔ k1 < k2)) ∧
    -- (3) Multiplicative-to-additive fold-change law, decadic step, and Gibbs Delta Delta G link
    ((∀ kd c : ℝ, 0 < kd → 0 < c →
        pKdFromKdNm (c * kd) = pKdFromKdNm kd - Real.log c / Real.log 10) ∧
      (∀ kd : ℝ, 0 < kd → ∀ m : ℕ,
        pKdFromKdNm ((10 : ℝ) ^ m * kd) = pKdFromKdNm kd - (m : ℝ)) ∧
      (∀ RT k1 k2 : ℝ, 0 < k1 → 0 < k2 →
        RT * Real.log (k2 / k1) = (RT * Real.log 10) * (pKdFromKdNm k1 - pKdFromKdNm k2))) ∧
    -- (4) WideDTA 4-channel word-window combinatorics, SGK1 3-frame decomposition & tensor sizes
    ((∀ L k : ℕ, k ≤ L → kmerCount L k + k = L + 1) ∧
      (∀ L : ℕ, 2 ≤ L →
        readingFrame3Count L 0 + readingFrame3Count L 1 + readingFrame3Count L 2 = kmerCount L 3) ∧
      readingFrame3Count 431 0 = 143 ∧
      kmerCount 431 3 = 429 ∧
      kmerCount 18 8 = 11 ∧
      kmerCount 20 8 = 13 ∧
      embeddingScalars 85 1000 500 30 128 = 206720 ∧
      embeddingScalars 100 1000 650 35 128 = 228480 ∧
      concatFeatureDim 2 64 = 128 ∧
      concatFeatureDim 3 64 = 192 ∧
      concatFeatureDim 4 64 = 256) := by
  have hl10 : (0 : ℝ) < Real.log 10 := log10_pos
  have hl10ne : Real.log 10 ≠ 0 := log10_ne_zero
  have hpKd_alt : ∀ kd : ℝ, 0 < kd → pKdFromKdNm kd = 9 - Real.log kd / Real.log 10 := by
    intro kd hkd
    unfold pKdFromKdNm
    rw [Real.log_div (ne_of_gt hkd) (by positivity), Real.log_pow]
    field_simp [hl10ne]
    ring
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hpKd_alt 10000 (by norm_num)]
    have h4 : (10000 : ℝ) = (10 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    field_simp [hl10ne]; ring
  · rw [hpKd_alt 1 (by norm_num), Real.log_one]
    simp
  · rw [hpKd_alt 1000000000 (by norm_num)]
    have h9 : (1000000000 : ℝ) = (10 : ℝ) ^ (9 : ℕ) := by norm_num
    rw [h9, Real.log_pow]
    field_simp [hl10ne]; ring
  · intro kdNm hkd
    rw [hpKd_alt kdNm hkd]
    unfold kdNmFromPKd
    have hexp : (9 : ℝ) - (9 - Real.log kdNm / Real.log 10) = Real.log kdNm / Real.log 10 := by ring
    rw [hexp, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hcancel : Real.log 10 * (Real.log kdNm / Real.log 10) = Real.log kdNm := by
      field_simp [hl10ne]
    rw [hcancel, Real.exp_log hkd]
  · intro pkd
    unfold kdNmFromPKd
    have hpos : (0 : ℝ) < (10 : ℝ) ^ (9 - pkd) := Real.rpow_pos_of_pos (by norm_num) _
    rw [hpKd_alt _ hpos, Real.log_rpow (by norm_num : (0 : ℝ) < 10)]
    field_simp [hl10ne]; ring
  · intro k1 k2 h1 h2
    rw [hpKd_alt k1 h1, hpKd_alt k2 h2]
    constructor
    · intro hlt
      have hdiv : Real.log k1 / Real.log 10 < Real.log k2 / Real.log 10 := by linarith
      have hlog : Real.log k1 < Real.log k2 := (div_lt_div_iff_of_pos_right hl10).mp hdiv
      exact (Real.log_lt_log_iff h1 h2).mp hlog
    · intro hlt
      have hlog : Real.log k1 < Real.log k2 := Real.log_lt_log h1 hlt
      have hdiv : Real.log k1 / Real.log 10 < Real.log k2 / Real.log 10 :=
        div_lt_div_of_pos_right hlog hl10
      linarith
  · intro kd c hkd hc
    rw [hpKd_alt (c * kd) (mul_pos hc hkd), hpKd_alt kd hkd,
      Real.log_mul (ne_of_gt hc) (ne_of_gt hkd)]
    ring
  · intro kd hkd m
    have hpow : (0 : ℝ) < (10 : ℝ) ^ m := by positivity
    rw [hpKd_alt ((10 : ℝ) ^ m * kd) (mul_pos hpow hkd), hpKd_alt kd hkd,
      Real.log_mul (ne_of_gt hpow) (ne_of_gt hkd), Real.log_pow]
    field_simp [hl10ne]; ring
  · intro RT k1 k2 h1 h2
    rw [hpKd_alt k1 h1, hpKd_alt k2 h2, Real.log_div (ne_of_gt h2) (ne_of_gt h1)]
    field_simp [hl10ne]; ring
  · refine ⟨fun L k hk => by unfold kmerCount; omega,
      fun L hL => by unfold readingFrame3Count kmerCount; omega,
      by unfold readingFrame3Count; norm_num,
      by unfold kmerCount; norm_num,
      by unfold kmerCount; norm_num,
      by unfold kmerCount; norm_num,
      by unfold embeddingScalars; norm_num,
      by unfold embeddingScalars; norm_num,
      by unfold concatFeatureDim; norm_num,
      by unfold concatFeatureDim; norm_num,
      by unfold concatFeatureDim; norm_num⟩

/-! ### Suite 2: Concordance Index (`Eq. 1` / `eq:10`) Bounds, Monotone Invariance & Anti-Symmetry -/

theorem solution_concordance_index_properties :
    -- (1) Step-function bounds & exact anti-symmetry h(m) + h(-m) = 1
    ((∀ m : ℝ, 0 ≤ ciStep m ∧ ciStep m ≤ 1) ∧
      (∀ m : ℝ, ciStep m + ciStep (-m) = 1) ∧
      ciStep 0 = 1 / 2) ∧
    -- (2) Universal range CI in [0, 1]
    (∀ {n : ℕ} (y p : Fin n → ℝ), 0 ≤ concordanceIndex y p ∧ concordanceIndex y p ≤ 1) ∧
    -- (3) Exact extremizers (1 for concordant, 1/2 for constant ties, 0 for discordant) & anti-symmetry
    ((∀ {n : ℕ} (y p : Fin n → ℝ), 0 < ciNorm y →
        (∀ i j, y j < y i → p j < p i) → concordanceIndex y p = 1) ∧
      (∀ {n : ℕ} (y p : Fin n → ℝ), 0 < ciNorm y →
        (∀ i j, p i = p j) → concordanceIndex y p = 1 / 2) ∧
      (∀ {n : ℕ} (y p : Fin n → ℝ), 0 < ciNorm y →
        (∀ i j, y j < y i → p i < p j) → concordanceIndex y p = 0) ∧
      (∀ {n : ℕ} (y p : Fin n → ℝ), 0 < ciNorm y →
        concordanceIndex y p + concordanceIndex y (fun i => -p i) = 1)) ∧
    -- (4) Exact strict-monotone invariance (predictions & targets), permutation invariance, & Davis K_d law
    ((∀ {n : ℕ} (y p : Fin n → ℝ) (f : ℝ → ℝ), StrictMono f →
        concordanceIndex y (fun i => f (p i)) = concordanceIndex y p) ∧
      (∀ {n : ℕ} (y p : Fin n → ℝ) (g : ℝ → ℝ), StrictMono g →
        concordanceIndex (fun i => g (y i)) p = concordanceIndex y p) ∧
      (∀ {n : ℕ} (y p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)),
        concordanceIndex (y ∘ σ) (p ∘ σ) = concordanceIndex y p) ∧
      (∀ {n : ℕ} (kd kdHat : Fin n → ℝ), (∀ i, 0 < kd i) → (∀ i, 0 < kdHat i) →
        concordanceIndex (fun i => pKdFromKdNm (kd i)) (fun i => pKdFromKdNm (kdHat i)) =
          concordanceIndex (fun i => -(kd i)) (fun i => -(kdHat i)))) := by
  have hstep_bounds : ∀ m : ℝ, 0 ≤ ciStep m ∧ ciStep m ≤ 1 := by
    intro m; unfold ciStep; split_ifs <;> norm_num
  have hstep_anti : ∀ m : ℝ, ciStep m + ciStep (-m) = 1 := by
    intro m; unfold ciStep
    rcases lt_trichotomy m 0 with hlt | heq | hgt
    · have h1 : ¬ (0 < m) := not_lt.mpr (le_of_lt hlt)
      have h2 : m ≠ 0 := ne_of_lt hlt
      have h3 : 0 < -m := neg_pos.mpr hlt
      simp [h1, h2, h3]
    · subst heq; norm_num
    · have h1 : ¬ (0 < -m) := by linarith
      have h2 : -m ≠ 0 := by linarith
      simp [hgt, h1, h2]
  have hstep_mono : ∀ (f : ℝ → ℝ), StrictMono f → ∀ a b : ℝ, ciStep (f a - f b) = ciStep (a - b) := by
    intro f hf a b
    unfold ciStep
    rcases lt_trichotomy b a with hlt | heq | hgt
    · have h1 : 0 < a - b := sub_pos.mpr hlt
      have h2 : 0 < f a - f b := sub_pos.mpr (hf hlt)
      simp [h1, h2]
    · subst heq; norm_num
    · have h1 : ¬ (0 < a - b) := by linarith
      have h2 : a - b ≠ 0 := by linarith
      have h3 : f a < f b := hf hgt
      have h4 : ¬ (0 < f a - f b) := by linarith
      have h5 : f a - f b ≠ 0 := by linarith
      simp [h1, h2, h4, h5]
  refine ⟨⟨hstep_bounds, hstep_anti, by unfold ciStep; simp⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro n y p
    unfold concordanceIndex ciNorm
    by_cases hZ : (orderedPairs y).card = 0
    · rw [hZ]; simp
    · have hZpos : (0 : ℝ) < ((orderedPairs y).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hZ)
      have hsum_lo : 0 ≤ ∑ ij ∈ orderedPairs y, ciStep (p ij.1 - p ij.2) :=
        Finset.sum_nonneg fun ij _ => (hstep_bounds _).1
      have hsum_hi : ∑ ij ∈ orderedPairs y, ciStep (p ij.1 - p ij.2) ≤ ((orderedPairs y).card : ℝ) := by
        calc ∑ ij ∈ orderedPairs y, ciStep (p ij.1 - p ij.2)
            ≤ ∑ _ij ∈ orderedPairs y, (1 : ℝ) := Finset.sum_le_sum fun ij _ => (hstep_bounds _).2
          _ = ((orderedPairs y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact ⟨div_nonneg hsum_lo (le_of_lt hZpos), (div_le_one hZpos).mpr hsum_hi⟩
  · intro n y p hZ hconc
    unfold ciNorm at hZ; unfold concordanceIndex ciNorm
    have hZne : ((orderedPairs y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hZ)
    have hsum : ∑ ij ∈ orderedPairs y, ciStep (p ij.1 - p ij.2) = ((orderedPairs y).card : ℝ) := by
      calc ∑ ij ∈ orderedPairs y, ciStep (p ij.1 - p ij.2)
          = ∑ _ij ∈ orderedPairs y, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun ij hij => ?_
              have hlt : y ij.2 < y ij.1 := (Finset.mem_filter.mp hij).2
              have hp : 0 < p ij.1 - p ij.2 := sub_pos.mpr (hconc ij.1 ij.2 hlt)
              unfold ciStep; simp [hp]
        _ = ((orderedPairs y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, div_self hZne]
  · intro n y p hZ hconst
    unfold ciNorm at hZ; unfold concordanceIndex ciNorm
    have hZne : ((orderedPairs y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hZ)
    have hsum : ∑ ij ∈ orderedPairs y, ciStep (p ij.1 - p ij.2) =
        ((orderedPairs y).card : ℝ) * (1 / 2) := by
      calc ∑ ij ∈ orderedPairs y, ciStep (p ij.1 - p ij.2)
          = ∑ _ij ∈ orderedPairs y, ((1 : ℝ) / 2) := by
              refine Finset.sum_congr rfl fun ij _ => ?_
              rw [hconst ij.1 ij.2, sub_self]; unfold ciStep; simp
        _ = ((orderedPairs y).card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsum, mul_div_cancel_left₀ _ hZne]
  · intro n y p hZ hdisc
    unfold ciNorm at hZ; unfold concordanceIndex ciNorm
    have hsum : ∑ ij ∈ orderedPairs y, ciStep (p ij.1 - p ij.2) = 0 := by
      refine Finset.sum_eq_zero fun ij hij => ?_
      have hlt : y ij.2 < y ij.1 := (Finset.mem_filter.mp hij).2
      have hp : p ij.1 < p ij.2 := hdisc ij.1 ij.2 hlt
      unfold ciStep
      have h1 : ¬ (0 < p ij.1 - p ij.2) := by linarith
      have h2 : p ij.1 - p ij.2 ≠ 0 := by linarith
      simp [h1, h2]
    rw [hsum, zero_div]
  · intro n y p hZ
    unfold ciNorm at hZ; unfold concordanceIndex ciNorm
    have hZne : ((orderedPairs y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hZ)
    rw [← add_div, ← Finset.sum_add_distrib]
    have hsum : ∑ ij ∈ orderedPairs y, (ciStep (p ij.1 - p ij.2) + ciStep (-p ij.1 - -p ij.2)) =
        ((orderedPairs y).card : ℝ) := by
      calc ∑ ij ∈ orderedPairs y, (ciStep (p ij.1 - p ij.2) + ciStep (-p ij.1 - -p ij.2))
          = ∑ _ij ∈ orderedPairs y, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun ij _ => ?_
              have hneg : -p ij.1 - -p ij.2 = -(p ij.1 - p ij.2) := by ring
              rw [hneg, hstep_anti]
        _ = ((orderedPairs y).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum, div_self hZne]
  · intro n y p f hf
    unfold concordanceIndex
    congr 1
    refine Finset.sum_congr rfl fun ij _ => hstep_mono f hf (p ij.1) (p ij.2)
  · intro n y p g hg
    unfold concordanceIndex ciNorm orderedPairs
    have hfilt : (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => g (y ij.2) < g (y ij.1)) =
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => y ij.2 < y ij.1) := by
      ext ij; simp [hg.lt_iff_lt]
    rw [hfilt]
  · intro n y p σ
    unfold concordanceIndex ciNorm
    let e : (Fin n × Fin n) ≃ (Fin n × Fin n) := Equiv.prodCongr σ σ
    have hmem : ∀ ij : Fin n × Fin n, ij ∈ orderedPairs (y ∘ σ) ↔ e ij ∈ orderedPairs y := by
      intro ij; simp [orderedPairs, e]
    have hcard : (orderedPairs (y ∘ σ)).card = (orderedPairs y).card :=
      Finset.card_bij (fun ij _ => e ij) (fun ij h => (hmem ij).mp h)
        (fun _ _ _ _ h => e.injective h)
        (fun kl hkl => ⟨e.symm kl, (hmem _).mpr (by simpa using hkl), e.apply_symm_apply kl⟩)
    have hsum : ∑ ij ∈ orderedPairs (y ∘ σ), ciStep ((p ∘ σ) ij.1 - (p ∘ σ) ij.2) =
        ∑ kl ∈ orderedPairs y, ciStep (p kl.1 - p kl.2) := by
      refine Finset.sum_bij (fun ij _ => e ij) (fun ij h => (hmem ij).mp h)
        (fun _ _ _ _ h => e.injective h)
        (fun kl hkl => ⟨e.symm kl, (hmem _).mpr (by simpa using hkl), e.apply_symm_apply kl⟩)
        (fun ij _ => rfl)
    rw [hcard, hsum]
  · intro n kd kdHat hkd hkdHat
    have hanti := solution_davis_pkd_and_word_architecture.2.1
    unfold concordanceIndex ciNorm
    have hfilt : orderedPairs (fun i => pKdFromKdNm (kd i)) = orderedPairs (fun i => -(kd i)) := by
      ext ij
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hanti (kd ij.1) (kd ij.2) (hkd ij.1) (hkd ij.2)]
      constructor <;> intro h <;> linarith
    rw [hfilt]
    congr 1
    refine Finset.sum_congr rfl fun ij _ => ?_
    dsimp only
    unfold ciStep
    rcases lt_trichotomy (kdHat ij.1) (kdHat ij.2) with hlt | heq | hgt
    · have h1 : pKdFromKdNm (kdHat ij.2) < pKdFromKdNm (kdHat ij.1) :=
        (hanti _ _ (hkdHat ij.1) (hkdHat ij.2)).mpr hlt
      split_ifs <;> linarith
    · rw [heq]; simp
    · have h1 : pKdFromKdNm (kdHat ij.1) < pKdFromKdNm (kdHat ij.2) :=
        (hanti _ _ (hkdHat ij.2) (hkdHat ij.1)).mpr hgt
      split_ifs <;> linarith

/-! ### Suite 3: Roy `r_m^2` Metric Bounds, Zero-Intercept Penalty & Asymmetry -/

theorem solution_roy_rm2_metric_bounds :
    -- (1) Exact finite-sample zero-intercept residual identity: r^2 - r_0^2 >= 0, = 0 iff alpha_hat = 0
    (∀ {n : ℕ} (p y : Fin n → ℝ), 0 < n → 0 < sumSqDev p → 0 < sumSqDev y → 0 < sumSq p →
      pearsonR p y ^ 2 - r0Squared p y =
        (n : ℝ) * olsIntercept p y ^ 2 * sumSqDev p / (sumSqDev y * sumSq p) ∧
      r0Squared p y ≤ pearsonR p y ^ 2 ∧
      (r0Squared p y = pearsonR p y ^ 2 ↔ olsIntercept p y = 0)) ∧
    -- (2) Upper bound royRm2 <= r^2, zero-intercept equality iff r_0^2 = r^2, & [0, 1] range when r_0^2 >= 0
    ((∀ r2 r02 : ℝ, 0 ≤ r2 → r02 ≤ r2 → royRm2 r2 r02 ≤ r2) ∧
      (∀ r2 r02 : ℝ, 0 < r2 → r02 ≤ r2 → (royRm2 r2 r02 = r2 ↔ r02 = r2)) ∧
      (∀ r2 r02 : ℝ, 0 ≤ r02 → r02 ≤ r2 → r2 ≤ 1 →
        0 ≤ royRm2 r2 r02 ∧ royRm2 r2 r02 ≤ r2 ∧ royRm2 r2 r02 ≤ 1) ∧
      (∀ r2 r02a r02b : ℝ, 0 < r2 → r02a < r02b → r02b ≤ r2 →
        royRm2 r2 r02a < royRm2 r2 r02b)) ∧
    -- (3) Roy acceptance threshold r_m^2 > 1/2 necessary bounds: r^2 > 1/2, r^2 - r_0^2 < 1/4, r_0^2 > 1/4
    (∀ r2 r02 : ℝ, 0 ≤ r2 → r2 ≤ 1 → r02 ≤ r2 → (1 : ℝ) / 2 < royRm2 r2 r02 →
      (1 : ℝ) / 2 < r2 ∧ r2 - r02 < (1 - 1 / (2 * r2)) ^ 2 ∧
      r2 - r02 < 1 / 4 ∧ (1 : ℝ) / 4 < r02) ∧
    -- (4) Negativity witness under Davis-range positive scale+shift bias (r^2 = 1, r_0^2 = -56/25, r_m^2 = -4/5 < 0)
    (let y : Fin 2 → ℝ := ![5, 8]
     let p : Fin 2 → ℝ := ![1, 7]
     pearsonR p y ^ 2 = 1 ∧ r0Squared p y = -56 / 25 ∧
       royRm2 (pearsonR p y ^ 2) (r0Squared p y) = -4 / 5 ∧
       royRm2 (pearsonR p y ^ 2) (r0Squared p y) < 0) ∧
    -- (5) Observed-predicted asymmetry witness: r^2(p, y) = r^2(y, p) but r_0^2(p, y) != r_0^2(y, p)
    (let y : Fin 2 → ℝ := ![1, 3]
     let p : Fin 2 → ℝ := ![2, 3]
     pearsonR p y ^ 2 = pearsonR y p ^ 2 ∧ r0Squared p y ≠ r0Squared y p) := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n p y hn hSP hSY hSp2
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum_res : ∑ i : Fin n, (y i - zeroInterceptSlope p y * p i) ^ 2 =
        sumSq y - dotProd y p ^ 2 / sumSq p := by
      have hexp : ∑ i : Fin n, (y i - zeroInterceptSlope p y * p i) ^ 2 =
          ∑ i : Fin n, (y i ^ 2 - 2 * zeroInterceptSlope p y * (y i * p i) +
            zeroInterceptSlope p y ^ 2 * p i ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      change sumSq y - 2 * zeroInterceptSlope p y * dotProd y p +
          zeroInterceptSlope p y ^ 2 * sumSq p = sumSq y - dotProd y p ^ 2 / sumSq p
      unfold zeroInterceptSlope
      have hne : sumSq p ≠ 0 := ne_of_gt hSp2
      field_simp [hne]; ring
    have hdot_sym : dotProd y p = dotProd p y := by
      unfold dotProd; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hid : pearsonR p y ^ 2 - r0Squared p y =
        (n : ℝ) * olsIntercept p y ^ 2 * sumSqDev p / (sumSqDev y * sumSq p) := by
      rw [pearsonR_sq_eq hn p y hSP hSY]
      unfold r0Squared olsIntercept olsSlope
      rw [hsum_res, hdot_sym, sumSq_eq_sumSqDev_add hn y, dotProd_eq_sumCrossDev_add hn p y]
      have hsp_eq : sumSq p = sumSqDev p + (n : ℝ) * vecMean p ^ 2 := sumSq_eq_sumSqDev_add hn p
      have hSPne : sumSqDev p ≠ 0 := ne_of_gt hSP
      have hSYne : sumSqDev y ≠ 0 := ne_of_gt hSY
      have hSp2ne : sumSq p ≠ 0 := ne_of_gt hSp2
      have hSp2ne' : sumSqDev p + (n : ℝ) * vecMean p ^ 2 ≠ 0 := by rwa [← hsp_eq]
      rw [hsp_eq]
      field_simp [hSPne, hSYne, hSp2ne']
      ring
    refine ⟨hid, ?_, ?_⟩
    · have hnn : 0 ≤ (n : ℝ) * olsIntercept p y ^ 2 * sumSqDev p / (sumSqDev y * sumSq p) := by
        positivity
      linarith
    · constructor
      · intro heq
        have hzero : (n : ℝ) * olsIntercept p y ^ 2 * sumSqDev p / (sumSqDev y * sumSq p) = 0 := by
          linarith
        have hdenom : sumSqDev y * sumSq p ≠ 0 := ne_of_gt (mul_pos hSY hSp2)
        have hnum : (n : ℝ) * olsIntercept p y ^ 2 * sumSqDev p = 0 := (div_eq_zero_iff.mp hzero).resolve_right hdenom
        have hsq : olsIntercept p y ^ 2 = 0 := by
          rcases mul_eq_zero.mp hnum with h1 | h2
          · rcases mul_eq_zero.mp h1 with h1a | h1b
            · exact absurd h1a (ne_of_gt hnPos)
            · exact h1b
          · exact absurd h2 (ne_of_gt hSP)
        exact sq_eq_zero_iff.mp hsq
      · intro hα
        rw [hα] at hid
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
          zero_div] at hid
        linarith
  · intro r2 r02 hr2 _
    unfold royRm2
    have hsq : 0 ≤ Real.sqrt (r2 - r02) := Real.sqrt_nonneg _
    nlinarith
  · intro r2 r02 hr2 hle
    unfold royRm2
    constructor
    · intro heq
      have hsqrt : Real.sqrt (r2 - r02) = 0 := by nlinarith
      have hdiff : r2 - r02 = 0 := (Real.sqrt_eq_zero (by linarith)).mp hsqrt
      linarith
    · intro heq
      rw [heq, sub_self, Real.sqrt_zero]; ring
  · intro r2 r02 hr02 hle hr2
    unfold royRm2
    have hdiff_le : r2 - r02 ≤ 1 := by linarith
    have hsqrt_le : Real.sqrt (r2 - r02) ≤ 1 := by
      calc Real.sqrt (r2 - r02) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hdiff_le
        _ = 1 := Real.sqrt_one
    have hsqrt_nn : 0 ≤ Real.sqrt (r2 - r02) := Real.sqrt_nonneg _
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro r2 r02a r02b hr2 hlt hle
    unfold royRm2
    have hdiff : r2 - r02b < r2 - r02a := by linarith
    have hsq : Real.sqrt (r2 - r02b) < Real.sqrt (r2 - r02a) :=
      Real.sqrt_lt_sqrt (by linarith) hdiff
    nlinarith
  · intro r2 r02 hr2_nn hr2_le hle hgt
    unfold royRm2 at hgt
    have hsqrt_nn : 0 ≤ Real.sqrt (r2 - r02) := Real.sqrt_nonneg _
    have hr2_gt : (1 : ℝ) / 2 < r2 := by nlinarith
    have hsqrt_lt : Real.sqrt (r2 - r02) < 1 - 1 / (2 * r2) := by
      have hpos : 0 < 2 * r2 := by linarith
      have h1 : 1 / (2 * r2) < 1 - Real.sqrt (r2 - r02) := by
        rw [div_lt_iff₀ hpos]; linarith
      linarith
    have hgap_lt : r2 - r02 < (1 - 1 / (2 * r2)) ^ 2 := by
      have hsq : Real.sqrt (r2 - r02) ^ 2 < (1 - 1 / (2 * r2)) ^ 2 :=
        sq_lt_sq' (by linarith) hsqrt_lt
      rwa [Real.sq_sqrt (by linarith)] at hsq
    have hbound : 1 - 1 / (2 * r2) ≤ 1 / 2 := by
      have hpos : 0 < 2 * r2 := by linarith
      have hinv : (1 : ℝ) / 2 ≤ 1 / (2 * r2) := by
        rw [div_le_div_iff₀ (by norm_num) hpos]; linarith
      linarith
    have hbound_nn : 0 ≤ 1 - 1 / (2 * r2) := by linarith
    have hsq_le : (1 - 1 / (2 * r2)) ^ 2 ≤ 1 / 4 := by nlinarith
    exact ⟨hr2_gt, hgap_lt, by linarith, by linarith⟩
  · dsimp only
    have hp1 : pearsonR (![1, 7] : Fin 2 → ℝ) ![5, 8] ^ 2 = 1 := by
      rw [pearsonR_sq_eq (by norm_num) _ _
        (by unfold sumSqDev vecMean; norm_num [Fin.sum_univ_two])
        (by unfold sumSqDev vecMean; norm_num [Fin.sum_univ_two])]
      unfold sumCrossDev sumSqDev vecMean
      norm_num [Fin.sum_univ_two]
    have hr0 : r0Squared (![1, 7] : Fin 2 → ℝ) ![5, 8] = -56 / 25 := by
      unfold r0Squared zeroInterceptSlope dotProd sumSq sumSqDev vecMean
      norm_num [Fin.sum_univ_two]
    have hrm2 : royRm2 (pearsonR (![1, 7] : Fin 2 → ℝ) ![5, 8] ^ 2)
        (r0Squared (![1, 7] : Fin 2 → ℝ) ![5, 8]) = -4 / 5 := by
      rw [hp1, hr0]
      unfold royRm2
      have hsq : Real.sqrt ((1 : ℝ) - -56 / 25) = 9 / 5 := by
        rw [show (1 : ℝ) - -56 / 25 = (9 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
    exact ⟨hp1, hr0, hrm2, by linarith⟩
  · dsimp only
    have hr2_eq : pearsonR (![2, 3] : Fin 2 → ℝ) ![1, 3] ^ 2 =
        pearsonR (![1, 3] : Fin 2 → ℝ) ![2, 3] ^ 2 := by
      rw [pearsonR_sq_eq (by norm_num) _ _
          (by unfold sumSqDev vecMean; norm_num [Fin.sum_univ_two])
          (by unfold sumSqDev vecMean; norm_num [Fin.sum_univ_two]),
        pearsonR_sq_eq (by norm_num) _ _
          (by unfold sumSqDev vecMean; norm_num [Fin.sum_univ_two])
          (by unfold sumSqDev vecMean; norm_num [Fin.sum_univ_two])]
      unfold sumCrossDev sumSqDev vecMean
      norm_num [Fin.sum_univ_two]
    have hr0_ne : r0Squared (![2, 3] : Fin 2 → ℝ) ![1, 3] ≠
        r0Squared (![1, 3] : Fin 2 → ℝ) ![2, 3] := by
      unfold r0Squared zeroInterceptSlope dotProd sumSq sumSqDev vecMean
      norm_num [Fin.sum_univ_two]
    exact ⟨hr2_eq, hr0_ne⟩

/-! ### Suite 4: MSE (`Eq. 2` / `eq:11`) & Pearson Correlation (`Eq. 3` / `eq:12`) Geometry -/

theorem solution_mse_and_pearson_geometry :
    -- (1) MSE nonnegativity & exact zero characterization
    ((∀ {n : ℕ} (p y : Fin n → ℝ), 0 ≤ mse p y) ∧
      (∀ {n : ℕ} (p y : Fin n → ℝ), 0 < n → (mse p y = 0 ↔ p = y))) ∧
    -- (2) Exact MSE bias-variance-correlation decomposition
    (∀ {n : ℕ} (p y : Fin n → ℝ), 0 < n → 0 < sampleVar p → 0 < sampleVar y →
      mse p y = (vecMean p - vecMean y) ^ 2 + (sampleStd p - sampleStd y) ^ 2 +
        2 * sampleStd p * sampleStd y * (1 - pearsonR p y)) ∧
    -- (3) Cauchy-Schwarz bound -1 <= r <= 1 & exact symmetry
    ((∀ {n : ℕ} (p y : Fin n → ℝ), -1 ≤ pearsonR p y ∧ pearsonR p y ≤ 1) ∧
      (∀ {n : ℕ} (p y : Fin n → ℝ), pearsonR p y = pearsonR y p)) ∧
    -- (4) Positive affine invariance, negative affine sign flip, & arbitrary-shift MSE inflation at r = 1
    ((∀ {n : ℕ} (p y : Fin n → ℝ) (a b : ℝ), 0 < n → 0 < a →
        pearsonR (fun i => a * p i + b) y = pearsonR p y) ∧
      (∀ {n : ℕ} (p y : Fin n → ℝ) (a b : ℝ), 0 < n → a < 0 →
        pearsonR (fun i => a * p i + b) y = -pearsonR p y) ∧
      (∀ {n : ℕ} (y : Fin n → ℝ) (b : ℝ), 0 < n → 0 < sampleVar y →
        pearsonR (fun i => y i + b) y = 1 ∧ mse (fun i => y i + b) y = b ^ 2)) ∧
    -- (5) Sharp MSE lower bound (1 - r^2) * Var(y) <= MSE(p, y)
    (∀ {n : ℕ} (p y : Fin n → ℝ), 0 < n → 0 < sampleVar y →
      (1 - pearsonR p y ^ 2) * sampleVar y ≤ mse p y) := by
  have hmse_decomp_raw : ∀ {n : ℕ} (p y : Fin n → ℝ), 0 < n →
      mse p y = (vecMean p - vecMean y) ^ 2 + sampleVar p + sampleVar y - 2 * sampleCov p y := by
    intro n p y hn
    have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hcp := sum_centered_eq_zero hn p
    have hcy := sum_centered_eq_zero hn y
    have hexp : ∑ i : Fin n, (p i - y i) ^ 2 =
        ∑ i : Fin n, ((p i - vecMean p) ^ 2 + (y i - vecMean y) ^ 2 -
          2 * ((p i - vecMean p) * (y i - vecMean y)) +
          2 * (vecMean p - vecMean y) * (p i - vecMean p) -
          2 * (vecMean p - vecMean y) * (y i - vecMean y) +
          (vecMean p - vecMean y) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    unfold mse sampleVar sampleCov sumSqDev sumCrossDev
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, hcp, hcy, mul_zero, add_zero, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnNe]; ring
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro n p y
    unfold mse
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg n)
  · intro n p y hn
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    constructor
    · intro h0
      unfold mse at h0
      have hsum : ∑ i : Fin n, (p i - y i) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hnPos)
      funext i
      have hi : (p i - y i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p j - y j))).mp hsum i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hi]
    · intro heq; subst heq; unfold mse; simp
  · intro n p y hn hvp hvy
    rw [hmse_decomp_raw p y hn]
    have hsp : 0 < sampleStd p := Real.sqrt_pos.mpr hvp
    have hsy : 0 < sampleStd y := Real.sqrt_pos.mpr hvy
    have hsp2 : sampleStd p ^ 2 = sampleVar p := Real.sq_sqrt (le_of_lt hvp)
    have hsy2 : sampleStd y ^ 2 = sampleVar y := Real.sq_sqrt (le_of_lt hvy)
    have hcov : sampleCov p y = pearsonR p y * (sampleStd p * sampleStd y) := by
      unfold pearsonR
      have hne : sampleStd p * sampleStd y ≠ 0 := ne_of_gt (mul_pos hsp hsy)
      field_simp [hne]
    rw [hcov, ← hsp2, ← hsy2]; ring
  · intro n p y
    by_cases hdenom : sampleStd p * sampleStd y = 0
    · unfold pearsonR; rw [hdenom, div_zero]; norm_num
    · have hsp_nn : 0 ≤ sampleStd p := Real.sqrt_nonneg _
      have hsy_nn : 0 ≤ sampleStd y := Real.sqrt_nonneg _
      have hdenom_pos : 0 < sampleStd p * sampleStd y :=
        lt_of_le_of_ne (mul_nonneg hsp_nn hsy_nn) (Ne.symm hdenom)
      have hsq_le : pearsonR p y ^ 2 ≤ 1 := by
        unfold pearsonR
        rw [div_pow, div_le_one (sq_pos_of_pos hdenom_pos), mul_pow]
        unfold sampleStd
        rw [Real.sq_sqrt (sampleVar_nonneg p), Real.sq_sqrt (sampleVar_nonneg y)]
        unfold sampleCov sampleVar
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
          rw [div_pow, div_mul_div_comm, ← sq]
          exact div_le_div_of_nonneg_right (sumCrossDev_sq_le p y) (le_of_lt hn2)
      exact ⟨by nlinarith, by nlinarith⟩
  · intro n p y
    unfold pearsonR sampleCov sumCrossDev
    have hcomm : ∑ i : Fin n, (p i - vecMean p) * (y i - vecMean y) =
        ∑ i : Fin n, (y i - vecMean y) * (p i - vecMean p) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, mul_comm (sampleStd p) (sampleStd y)]
  · intro n p y a b hn ha
    unfold pearsonR sampleCov sampleStd sampleVar
    rw [sumCrossDev_affine_left hn a b p y, sumSqDev_affine hn a b p]
    have hmul : a ^ 2 * sumSqDev p / (n : ℝ) = a ^ 2 * (sumSqDev p / (n : ℝ)) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (le_of_lt ha)]
    have haNe : a ≠ 0 := ne_of_gt ha
    field_simp [haNe]
  · intro n p y a b hn ha
    unfold pearsonR sampleCov sampleStd sampleVar
    rw [sumCrossDev_affine_left hn a b p y, sumSqDev_affine hn a b p]
    have hmul : a ^ 2 * sumSqDev p / (n : ℝ) = (-a) ^ 2 * (sumSqDev p / (n : ℝ)) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg (-a)), Real.sqrt_sq (by linarith)]
    have haNe : a ≠ 0 := ne_of_lt ha
    field_simp [haNe]
  · intro n y b hn hvy
    have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have h1 : pearsonR (fun i => y i + b) y = 1 := by
      have haff : (fun i => y i + b) = (fun i => 1 * y i + b) := by funext i; ring
      rw [haff]
      unfold pearsonR sampleCov sampleStd sampleVar
      rw [sumCrossDev_affine_left hn 1 b y y, sumSqDev_affine hn 1 b y]
      have hcross : sumCrossDev y y = sumSqDev y := by
        unfold sumCrossDev sumSqDev; refine Finset.sum_congr rfl fun i _ => by ring
      have hvy' : 0 < sumSqDev y / (n : ℝ) := hvy
      rw [one_mul, one_pow, one_mul, hcross, ← Real.sqrt_mul (le_of_lt hvy'), Real.sqrt_mul_self (le_of_lt hvy')]
      exact div_self (ne_of_gt hvy')
    have h2 : mse (fun i => y i + b) y = b ^ 2 := by
      unfold mse
      have hsum : ∑ i : Fin n, (y i + b - y i) ^ 2 = (n : ℝ) * b ^ 2 := by
        calc ∑ i : Fin n, (y i + b - y i) ^ 2
            = ∑ _i : Fin n, b ^ 2 := Finset.sum_congr rfl fun i _ => by ring
          _ = (n : ℝ) * b ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum]; field_simp [hnNe]
    exact ⟨h1, h2⟩
  · intro n p y hn hvy
    rw [hmse_decomp_raw p y hn]
    by_cases hvp : sampleVar p = 0
    · have hsp : sampleStd p = 0 := by unfold sampleStd; rw [hvp, Real.sqrt_zero]
      have hcov0 : sampleCov p y = 0 := by
        have hsq : sumCrossDev p y ^ 2 ≤ sumSqDev p * sumSqDev y := sumCrossDev_sq_le p y
        have hSP0 : sumSqDev p = 0 := by
          unfold sampleVar at hvp
          exact (div_eq_zero_iff.mp hvp).resolve_right (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))
        rw [hSP0, zero_mul] at hsq
        have hcd0 : sumCrossDev p y = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
        unfold sampleCov; rw [hcd0, zero_div]
      have hr0 : pearsonR p y = 0 := by unfold pearsonR; rw [hsp, zero_mul, div_zero]
      rw [hr0, hvp, hcov0]
      nlinarith [sq_nonneg (vecMean p - vecMean y)]
    · have hvpPos : 0 < sampleVar p := lt_of_le_of_ne (sampleVar_nonneg p) (Ne.symm hvp)
      have hspPos : 0 < sampleStd p := Real.sqrt_pos.mpr hvpPos
      have hsyPos : 0 < sampleStd y := Real.sqrt_pos.mpr hvy
      have hsp2 : sampleStd p ^ 2 = sampleVar p := Real.sq_sqrt (le_of_lt hvpPos)
      have hsy2 : sampleStd y ^ 2 = sampleVar y := Real.sq_sqrt (le_of_lt hvy)
      have hcov : sampleCov p y = pearsonR p y * sampleStd p * sampleStd y := by
        unfold pearsonR
        have hne : sampleStd p * sampleStd y ≠ 0 := ne_of_gt (mul_pos hspPos hsyPos)
        field_simp [hne]
      have hid : (vecMean p - vecMean y) ^ 2 + sampleVar p + sampleVar y - 2 * sampleCov p y -
          (1 - pearsonR p y ^ 2) * sampleVar y =
          (vecMean p - vecMean y) ^ 2 + (sampleStd p - pearsonR p y * sampleStd y) ^ 2 := by
        rw [hcov, ← hsp2, ← hsy2]; ring
      have hnn : 0 ≤ (vecMean p - vecMean y) ^ 2 + (sampleStd p - pearsonR p y * sampleStd y) ^ 2 := by
        positivity
      linarith

/-! ### Suite 5: Benchmark Tables 1-5 Quantitative Audit & 5 Verbatim Published Errata (`template.tex`) -/

theorem solution_benchmark_tables_and_verbatim_errata :
    -- (A) Tables 2-5 benchmark dominance & variance upper-bound consistency
    ((∀ a : WideDTAAblation, a ≠ .allFour →
        (table2Davis a).ci < (table2Davis .allFour).ci ∧
        (table2Davis .allFour).mseVal < (table2Davis a).mseVal ∧
        (table2Davis a).pearson < (table2Davis .allFour).pearson) ∧
      (table2Davis .psLS).ci < (table2Davis .pdmLMCS).ci ∧
      (table2Davis .pdmLMCS).mseVal < (table2Davis .psLS).mseVal ∧
      (table3Kiba .psLMCS).ci < (table3Kiba .psLS).ci ∧
      (table3Kiba .psLS).mseVal < (table3Kiba .psLMCS).mseVal ∧
      (table3Kiba .psLMCS).pearson < (table3Kiba .psLS).pearson ∧
      (table5KibaSOTA .deepDTA).ci < (table5KibaSOTA .wideDTABest).ci ∧
      (table5KibaSOTA .wideDTABest).mseVal < (table5KibaSOTA .deepDTA).mseVal ∧
      (table5KibaSOTA .deepDTA).ci < (table3Kiba .psLS).ci ∧
      (table3Kiba .psLS).mseVal < (table5KibaSOTA .deepDTA).mseVal ∧
      varUpperBound (table2Davis .tripleBest).mseVal (table2Davis .tripleBest).pearson < 4 / 5 ∧
      varUpperBound (table3Kiba .pdmLS).mseVal (table3Kiba .pdmLS).pearson < 66 / 100) ∧
    -- (B) Erratum 1 (Table 1 Tab:01 L97-102 & L92): 3 header cells != 4 declared columns; KIBA/Davis ratio ~3.934x (not ~3x)
    ((3 : ℕ) ≠ 4 ∧
      davisStats.proteins * davisStats.compounds = davisStats.interactions ∧
      kibaStats.interactions < kibaStats.proteins * kibaStats.compounds ∧
      (393 : ℝ) / 100 < (kibaStats.interactions : ℝ) / (davisStats.interactions : ℝ) ∧
      (kibaStats.interactions : ℝ) / (davisStats.interactions : ℝ) < 394 / 100 ∧
      kibaStats.interactions - 3 * davisStats.interactions = 28086) ∧
    -- (C) Erratum 2 (Eq. 3 / eq:12 L222-226): unsubscripted denominator sigma*p*sigma*y != sigma_p*sigma_y & shift-invariance vs difference claim
    (printedPearsonScalar (1 / 2) 2 3 4 ≠ (1 / 2) / (2 * 5) ∧
      pearsonR (fun i : Fin 2 => (![5, 7] : Fin 2 → ℝ) i + 10) ![5, 7] = 1 ∧
      mse (fun i : Fin 2 => (![5, 7] : Fin 2 → ℝ) i + 10) ![5, 7] = 100) ∧
    -- (D) Erratum 3 (L262 vs Table 3 tab:kiba1 L273, L280-281): 3-module KIBA strictly worse on ALL 3 metrics & 4-module MSE tied with larger std
    ((table3Kiba .tripleBest).ci < (table3Kiba .psLS).ci ∧
      (table3Kiba .psLS).mseVal < (table3Kiba .tripleBest).mseVal ∧
      (table3Kiba .tripleBest).pearson < (table3Kiba .psLS).pearson ∧
      (table3Kiba .allFour).mseVal = (table3Kiba .psLS).mseVal ∧
      (table3Kiba .psLS).mseStd < (table3Kiba .allFour).mseStd) ∧
    -- (E) Erratum 4 (L314 & Conclusion L381 vs Tables 2 & 4): Davis PS+LS strictly worse than DeepDTA on BOTH CI & MSE; WideDTA(best) worse on MSE
    ((table2Davis .psLS).ci < (table4DavisSOTA .deepDTA).ci ∧
      (table4DavisSOTA .deepDTA).mseVal < (table2Davis .psLS).mseVal ∧
      (table2Davis .psLS).mseVal - (table4DavisSOTA .deepDTA).mseVal = 34 / 1000 ∧
      (table4DavisSOTA .deepDTA).mseVal < (table4DavisSOTA .wideDTABest).mseVal) ∧
    -- (F) Erratum 5 (Sec. 3.1 L371 Chk1 case study ranking inversion & L245/L269 9 vs 8 columns)
    (mse chk1PredAllFour chk1True = 8245 / 100000 ∧
      mse chk1PredPdmLmcs chk1True = 954 / 1000 ∧
      mse chk1PredAllFour chk1True < mse chk1PredPdmLmcs chk1True ∧
      concordanceIndex chk1True chk1PredAllFour = 0 ∧
      concordanceIndex chk1True chk1PredPdmLmcs = 0 ∧
      pearsonR chk1PredAllFour chk1True = -1 ∧
      pearsonR chk1PredPdmLmcs chk1True = -1 ∧
      (8 : ℕ) ≠ 9) := by
  refine ⟨⟨?_, by unfold table2Davis; norm_num, by unfold table2Davis; norm_num,
      by unfold table3Kiba; norm_num, by unfold table3Kiba; norm_num, by unfold table3Kiba; norm_num,
      by unfold table5KibaSOTA; norm_num, by unfold table5KibaSOTA; norm_num,
      by unfold table5KibaSOTA table3Kiba; norm_num, by unfold table5KibaSOTA table3Kiba; norm_num,
      by unfold varUpperBound table2Davis; norm_num, by unfold varUpperBound table3Kiba; norm_num⟩,
    by unfold davisStats kibaStats; norm_num,
    ?_,
    by unfold table3Kiba; norm_num,
    by unfold table2Davis table4DavisSOTA; norm_num,
    ?_⟩
  · intro a ha
    cases a <;> first | exact absurd rfl ha | (unfold table2Davis; norm_num)
  · have hshift := solution_mse_and_pearson_geometry.2.2.2.1.2.2 (![5, 7] : Fin 2 → ℝ) 10 (by norm_num)
      (by unfold sampleVar sumSqDev vecMean; norm_num [Fin.sum_univ_two])
    exact ⟨by unfold printedPearsonScalar; norm_num, hshift.1, by rw [hshift.2]; norm_num⟩
  · have hmse1 : mse chk1PredAllFour chk1True = 8245 / 100000 := by
      unfold mse chk1PredAllFour chk1True; norm_num [Fin.sum_univ_two]
    have hmse2 : mse chk1PredPdmLmcs chk1True = 954 / 1000 := by
      unfold mse chk1PredPdmLmcs chk1True; norm_num [Fin.sum_univ_two]
    have hciNorm : 0 < ciNorm chk1True := by
      unfold ciNorm orderedPairs
      refine Finset.card_pos.mpr ⟨(1, 0), ?_⟩
      simp [chk1True]; norm_num
    have hci1 : concordanceIndex chk1True chk1PredAllFour = 0 := by
      refine solution_concordance_index_properties.2.2.1.2.2.1 chk1True chk1PredAllFour hciNorm ?_
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [chk1True, chk1PredAllFour] at hij ⊢ <;> linarith
    have hci2 : concordanceIndex chk1True chk1PredPdmLmcs = 0 := by
      refine solution_concordance_index_properties.2.2.1.2.2.1 chk1True chk1PredPdmLmcs hciNorm ?_
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [chk1True, chk1PredPdmLmcs] at hij ⊢ <;> linarith
    have hr1 : pearsonR chk1PredAllFour chk1True = -1 := by
      unfold pearsonR sampleCov sampleStd sampleVar sumCrossDev sumSqDev vecMean chk1PredAllFour chk1True
      norm_num [Fin.sum_univ_two]
    have hr2 : pearsonR chk1PredPdmLmcs chk1True = -1 := by
      unfold pearsonR sampleCov sampleStd sampleVar sumCrossDev sumSqDev vecMean chk1PredPdmLmcs chk1True
      norm_num [Fin.sum_univ_two]
    exact ⟨hmse1, hmse2, by linarith, hci1, hci2, hr1, hr2, by norm_num⟩

end

end BioProblems.WideDTABindingAffinityMetrics
