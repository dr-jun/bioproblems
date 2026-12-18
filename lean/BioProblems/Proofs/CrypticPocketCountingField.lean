import BioProblems.Statements.CrypticPocketCountingField

/-!
# Formal Proofs for Auditable Algebraic Counting Field (ACF) for Cryptic-Pocket Detection

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 theorem suites and 5
verbatim-verified mathematical/edge-case audit findings for:

S. Yu & X. Wu (2026),
*Auditable Algebraic Counting Field for Cryptic-Pocket Detection from Apo Structures*,
arXiv:2610.00988 (accepted for publication in Pacific Symposium on Biocomputing (PSB) 2027).

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO `native_decide`, ZERO custom `axiom`,
ZERO warnings under `-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard
Lean axioms `{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.CrypticPocketCountingField

noncomputable section

open scoped BigOperators

/-! ### Private Auxiliary Lemmas -/

private lemma finsetRawVar_eq_finsetCenteredVar {α : Type*} (S : Finset α) (x : α → ℝ)
    (hS : S.Nonempty) :
    finsetRawVar S x = finsetCenteredVar S x := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  unfold finsetRawVar finsetCenteredVar finsetMean
  set μ : ℝ := (∑ j ∈ S, x j) / (S.card : ℝ)
  have hsum_x : ∑ j ∈ S, x j = (S.card : ℝ) * μ := by
    dsimp [μ]
    field_simp [hcard_ne]
  have hexp :
      ∑ j ∈ S, (x j - μ) ^ 2 =
        (∑ j ∈ S, (x j) ^ 2) - 2 * μ * (∑ j ∈ S, x j) + (S.card : ℝ) * μ ^ 2 := by
    have h1 : ∀ j ∈ S, (x j - μ) ^ 2 = (x j) ^ 2 - 2 * μ * x j + μ ^ 2 := fun j _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [hexp, hsum_x]
  field_simp [hcard_ne]
  ring

private lemma finsetCenteredVar_nonneg {α : Type*} (S : Finset α) (x : α → ℝ) :
    0 ≤ finsetCenteredVar S x := by
  unfold finsetCenteredVar finsetMean
  apply div_nonneg
  · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · exact Nat.cast_nonneg _

private lemma finsetRawVar_nonneg {α : Type*} (S : Finset α) (x : α → ℝ) (hS : S.Nonempty) :
    0 ≤ finsetRawVar S x := by
  rw [finsetRawVar_eq_finsetCenteredVar S x hS]
  exact finsetCenteredVar_nonneg S x

private lemma finsetSd_sq {α : Type*} (S : Finset α) (x : α → ℝ) (hS : S.Nonempty) :
    finsetSd S x ^ 2 = finsetCenteredVar S x := by
  unfold finsetSd
  rw [finsetRawVar_eq_finsetCenteredVar S x hS,
    max_eq_left (finsetCenteredVar_nonneg S x),
    Real.sq_sqrt (finsetCenteredVar_nonneg S x)]

private lemma finsetSd_eq_zero_iff {α : Type*} (S : Finset α) (x : α → ℝ) (hS : S.Nonempty) :
    finsetSd S x = 0 ↔ ∀ j ∈ S, x j = finsetMean S x := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hcard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  constructor
  · intro hsd
    have hvar : finsetCenteredVar S x = 0 := by
      have h := finsetSd_sq S x hS
      rw [hsd] at h
      linarith
    unfold finsetCenteredVar finsetMean at hvar
    have hsum : ∑ j ∈ S, (x j - (∑ k ∈ S, x k) / (S.card : ℝ)) ^ 2 = 0 := by
      exact (div_eq_zero_iff.mp hvar).resolve_right hcard_ne
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum
    intro j hj
    have hsq : (x j - finsetMean S x) ^ 2 = 0 := hall j hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hall
    have hvar : finsetCenteredVar S x = 0 := by
      unfold finsetCenteredVar finsetMean
      have hsum : ∑ j ∈ S, (x j - finsetMean S x) ^ 2 = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        rw [hall j hj, sub_self, sq]
        ring
      unfold finsetMean at hsum
      rw [hsum, zero_div]
    unfold finsetSd
    rw [finsetRawVar_eq_finsetCenteredVar S x hS, hvar, max_self, Real.sqrt_zero]

private lemma chainSd_sq {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    chainSd x ^ 2 = chainVar x :=
  finsetSd_sq Finset.univ x Finset.univ_nonempty

private lemma chainSd_nonneg {n : ℕ} (x : Fin n → ℝ) :
    0 ≤ chainSd x :=
  Real.sqrt_nonneg _

private lemma finsetMean_affine {α : Type*} (S : Finset α) (x : α → ℝ) (a b : ℝ)
    (hS : S.Nonempty) :
    finsetMean S (fun j => a * x j + b) = a * finsetMean S x + b := by
  have hcard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hS.card_pos)
  unfold finsetMean
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard_ne]

private lemma finsetCenteredVar_affine {α : Type*} (S : Finset α) (x : α → ℝ) (a b : ℝ)
    (hS : S.Nonempty) :
    finsetCenteredVar S (fun j => a * x j + b) = a ^ 2 * finsetCenteredVar S x := by
  unfold finsetCenteredVar
  rw [finsetMean_affine S x a b hS]
  unfold finsetMean
  have hcongr :
      ∀ j ∈ S,
        (a * x j + b - (a * ((∑ k ∈ S, x k) / (S.card : ℝ)) + b)) ^ 2 =
          a ^ 2 * (x j - (∑ k ∈ S, x k) / (S.card : ℝ)) ^ 2 := fun _ _ => by ring
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  ring

private lemma finsetSd_affine {α : Type*} (S : Finset α) (x : α → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (hS : S.Nonempty) :
    finsetSd S (fun j => a * x j + b) = a * finsetSd S x := by
  unfold finsetSd
  rw [finsetRawVar_eq_finsetCenteredVar S _ hS, finsetRawVar_eq_finsetCenteredVar S x hS,
    finsetCenteredVar_affine S x a b hS,
    max_eq_left (mul_nonneg (sq_nonneg a) (finsetCenteredVar_nonneg S x)),
    max_eq_left (finsetCenteredVar_nonneg S x),
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

private lemma chainCov_sq_le {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    chainCov x y ^ 2 ≤ chainVar x * chainVar y := by
  unfold chainCov chainVar finsetCenteredVar chainMean
  unfold finsetMean
  simp only [Finset.card_univ, Fintype.card_fin]
  have hcs :
      (∑ i : Fin n, (x i - (∑ j : Fin n, x j) / (n : ℝ)) *
          (y i - (∑ j : Fin n, y j) / (n : ℝ))) ^ 2 ≤
        (∑ i : Fin n, (x i - (∑ j : Fin n, x j) / (n : ℝ)) ^ 2) *
          (∑ i : Fin n, (y i - (∑ j : Fin n, y j) / (n : ℝ)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => x i - (∑ j : Fin n, x j) / (n : ℝ))
      (fun i => y i - (∑ j : Fin n, y j) / (n : ℝ))
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg (n : ℝ))

private lemma chainVar_add_smul {n : ℕ} [NeZero n] (S Sbar : Fin n → ℝ) (r : ℝ) :
    chainVar (fun i => S i + r * Sbar i) =
      chainVar S + 2 * r * chainCov S Sbar + r ^ 2 * chainVar Sbar := by
  have hmean :
      finsetMean Finset.univ (fun i : Fin n => S i + r * Sbar i) =
        chainMean S + r * chainMean Sbar := by
    unfold chainMean finsetMean
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, add_div, mul_div_assoc]
  unfold chainVar chainCov finsetCenteredVar
  rw [hmean]
  change finsetMean Finset.univ (fun i : Fin n => (S i + r * Sbar i - (chainMean S + r * chainMean Sbar)) ^ 2) =
    finsetMean Finset.univ (fun i : Fin n => (S i - chainMean S) ^ 2) +
      2 * r * finsetMean Finset.univ (fun i : Fin n => (S i - chainMean S) * (Sbar i - chainMean Sbar)) +
      r ^ 2 * finsetMean Finset.univ (fun i : Fin n => (Sbar i - chainMean Sbar) ^ 2)
  unfold finsetMean
  have hcongr :
      ∀ i ∈ (Finset.univ : Finset (Fin n)),
        (S i + r * Sbar i - (chainMean S + r * chainMean Sbar)) ^ 2 =
          (S i - chainMean S) ^ 2 +
            2 * r * ((S i - chainMean S) * (Sbar i - chainMean Sbar)) +
            r ^ 2 * (Sbar i - chainMean Sbar) ^ 2 := fun _ _ => by ring
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private lemma midRank_bounds {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    0 ≤ midRank x i ∧ midRank x i ≤ (n : ℝ) - 1 := by
  unfold midRank
  set sLt := Finset.univ.filter (fun l : Fin n => x l < x i)
  set sEq := Finset.univ.filter (fun l : Fin n => x l = x i)
  have hiEq : i ∈ sEq := by simp [sEq]
  have hEq_ge : 1 ≤ sEq.card := Finset.one_le_card.mpr ⟨i, hiEq⟩
  have hdisj : Disjoint sLt sEq := by
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [sLt, sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
    linarith
  have hle : sLt.card + sEq.card ≤ n := by
    have hsub : sLt ∪ sEq ⊆ Finset.univ := Finset.subset_univ _
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hEq_r : (1 : ℝ) ≤ (sEq.card : ℝ) := by exact_mod_cast hEq_ge
  have hLt_r : (0 : ℝ) ≤ (sLt.card : ℝ) := Nat.cast_nonneg _
  have hsum_r : (sLt.card : ℝ) + (sEq.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
  constructor <;> linarith

private lemma nat_floor_div_eq_nat_div (a b : ℕ) (hb : 0 < b) :
    Nat.floor ((a : ℝ) / (b : ℝ)) = a / b := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg a) (le_of_lt hb_r))]
  constructor
  · rw [le_div_iff₀ hb_r]
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [div_lt_iff₀ hb_r]
    have hnat : a < (a / b + 1) * b := by
      have h1 := Nat.div_add_mod a b
      have h2 := Nat.mod_lt a hb
      nlinarith
    exact_mod_cast hnat

private lemma rankDigitReal_nat_eq_untied (n r : ℕ) :
    rankDigitReal n (r : ℝ) = untiedRankDigit n r := by
  unfold rankDigitReal untiedRankDigit
  congr 1
  have hcast : (4 : ℝ) * (r : ℝ) / ((max (n - 1) 1 : ℕ) : ℝ) =
      ((4 * r : ℕ) : ℝ) / ((max (n - 1) 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast, nat_floor_div_eq_nat_div (4 * r) (max (n - 1) 1) (by omega)]

private lemma min3_div_eq_zero_iff (a m : ℕ) (hm : 0 < m) :
    min 3 (a / m) = 0 ↔ a < m := by
  have h0 : min 3 (a / m) = 0 ↔ a / m = 0 := by omega
  rw [h0, Nat.div_eq_zero_iff]
  omega

private lemma min3_div_eq_one_iff (a m : ℕ) (hm : 0 < m) :
    min 3 (a / m) = 1 ↔ m ≤ a ∧ a < 2 * m := by
  have h1 : min 3 (a / m) = 1 ↔ 1 ≤ a / m ∧ a / m < 2 := by omega
  rw [h1, Nat.le_div_iff_mul_le hm, Nat.div_lt_iff_lt_mul hm]
  omega

private lemma min3_div_eq_two_iff (a m : ℕ) (hm : 0 < m) :
    min 3 (a / m) = 2 ↔ 2 * m ≤ a ∧ a < 3 * m := by
  have h2 : min 3 (a / m) = 2 ↔ 2 ≤ a / m ∧ a / m < 3 := by omega
  rw [h2, Nat.le_div_iff_mul_le hm, Nat.div_lt_iff_lt_mul hm]

private lemma min3_div_eq_three_iff (a m : ℕ) (hm : 0 < m) :
    min 3 (a / m) = 3 ↔ 3 * m ≤ a := by
  have h3 : min 3 (a / m) = 3 ↔ 3 ≤ a / m := by omega
  rw [h3, Nat.le_div_iff_mul_le hm]

private lemma untiedRankDigit_even_sym {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    ∀ r < n, untiedRankDigit n r + untiedRankDigit n (n - 1 - r) = 3 := by
  obtain ⟨k, hk⟩ := heven
  intro r hr
  unfold untiedRankDigit
  have hmax : max (n - 1) 1 = n - 1 := by omega
  rw [hmax]
  set m := n - 1
  have hm_pos : 0 < m := by omega
  by_cases hr0 : r = 0
  · subst hr0
    have h1 : 4 * 0 / m = 0 := by simp
    have h2 : 4 * (n - 1 - 0) / m = 4 := by
      have : n - 1 - 0 = m := by omega
      rw [this, Nat.mul_div_cancel _ hm_pos]
    rw [h1, h2]
    norm_num
  · by_cases hrm : r = m
    · have h1 : 4 * r / m = 4 := by rw [hrm, Nat.mul_div_cancel _ hm_pos]
      have h2 : 4 * (n - 1 - r) / m = 0 := by
        have : n - 1 - r = 0 := by omega
        rw [this]
        simp
      rw [h1, h2]
      norm_num
    · have hr_pos : 0 < r := by omega
      have hnotdiv : ¬ (m ∣ 4 * r) := by
        intro hdiv
        have hcop : Nat.Coprime m 4 := by
          have hcop2 : Nat.Coprime m 2 := by
            rw [Nat.coprime_comm]
            exact (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
          have h4 : 4 = 2 ^ 2 := by norm_num
          rw [h4]
          exact hcop2.pow_right 2
        have hdvd_r : m ∣ r := hcop.dvd_of_dvd_mul_left hdiv
        have := Nat.le_of_dvd hr_pos hdvd_r
        omega
      set q := 4 * r / m
      set rem := 4 * r % m
      have hrem_pos : 0 < rem := by
        have h0 : rem ≠ 0 := fun h => hnotdiv (Nat.dvd_of_mod_eq_zero h)
        omega
      have hrem_lt : rem < m := Nat.mod_lt _ hm_pos
      have hdiv_eq : m * q + rem = 4 * r := Nat.div_add_mod (4 * r) m
      have hq_le : q ≤ 3 := by
        have : m * q < m * 4 := by omega
        exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
      have hcomp_eq : 4 * (n - 1 - r) = (3 - q) * m + (m - rem) := by
        have h1 : n - 1 - r = m - r := by omega
        rw [h1]
        have h2 : 4 * (m - r) = 4 * m - 4 * r := Nat.mul_sub_left_distrib 4 m r
        rw [h2]
        have hmq : m * q = q * m := mul_comm m q
        have hle3 : q * m ≤ 3 * m := Nat.mul_le_mul_right m hq_le
        have hsub3 : (3 - q) * m = 3 * m - q * m := Nat.sub_mul 3 q m
        omega
      have hq2 : 4 * (n - 1 - r) / m = 3 - q := by
        rw [hcomp_eq, add_comm, Nat.add_mul_div_right _ _ hm_pos,
          Nat.div_eq_of_lt (by omega : m - rem < m), zero_add]
      rw [hq2]
      change min 3 q + min 3 (3 - q) = 3
      rw [min_eq_right hq_le, min_eq_right (Nat.sub_le 3 q)]
      omega

private lemma untiedBinCount_filter_Ico (n b lo hi : ℕ) (hhi : hi ≤ n)
    (hiff : ∀ r < n, untiedRankDigit n r = b ↔ lo ≤ r ∧ r < hi) :
    untiedBinCount n b = hi - lo := by
  unfold untiedBinCount
  have hset :
      (Finset.range n).filter (fun r => untiedRankDigit n r = b) = Finset.Ico lo hi := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro ⟨hrn, hdig⟩
      exact (hiff r hrn).mp hdig
    · intro ⟨h1, h2⟩
      exact ⟨lt_of_lt_of_le h2 hhi, (hiff r (lt_of_lt_of_le h2 hhi)).mpr ⟨h1, h2⟩⟩
  rw [hset, Nat.card_Ico]

private lemma psd_offdiag_bound {K : ℕ} (Smat : Matrix (Fin K) (Fin K) ℝ)
    (hsym : Smat.transpose = Smat) (hpsd : ∀ v : Fin K → ℝ, 0 ≤ quadForm Smat v)
    (a b : Fin K) :
    |Smat a b| ≤ Real.sqrt (Smat a a) * Real.sqrt (Smat b b) := by
  have hdiag : ∀ i : Fin K, 0 ≤ Smat i i := by
    intro i
    have h := hpsd (Pi.single i 1)
    unfold quadForm at h
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hba : Smat b a = Smat a b := by
    have := congrArg (fun M : Matrix (Fin K) (Fin K) ℝ => M a b) hsym
    simpa [Matrix.transpose_apply] using this
  have hquad : ∀ t : ℝ, 0 ≤ Smat a a + 2 * t * Smat a b + t ^ 2 * Smat b b := by
    intro t
    have h := hpsd (fun i => (if i = a then (1 : ℝ) else 0) + (if i = b then t else 0))
    unfold quadForm at h
    have hexp :
        dotProduct (fun i => (if i = a then (1 : ℝ) else 0) + (if i = b then t else 0))
          (Smat.mulVec (fun i => (if i = a then (1 : ℝ) else 0) + (if i = b then t else 0))) =
        Smat a a + 2 * t * Smat a b + t ^ 2 * Smat b b := by
      simp only [dotProduct, Matrix.mulVec]
      simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hba]
      ring
    linarith
  have hsq : Smat a b ^ 2 ≤ Smat a a * Smat b b := by
    by_cases hbb : Smat b b = 0
    · have hlin : ∀ t : ℝ, 0 ≤ Smat a a + 2 * t * Smat a b := by
        intro t
        have := hquad t
        rw [hbb, mul_zero, add_zero] at this
        exact this
      have hab0 : Smat a b = 0 := by
        by_contra hne
        have hval := hlin (-(Smat a a + 1) / (2 * Smat a b))
        have hcalc : Smat a a + 2 * (-(Smat a a + 1) / (2 * Smat a b)) * Smat a b = -1 := by
          field_simp [hne]
          ring
        linarith
      rw [hab0, hbb]
      norm_num
    · have hbb_pos : 0 < Smat b b := lt_of_le_of_ne (hdiag b) (Ne.symm hbb)
      have hval := hquad (-(Smat a b) / Smat b b)
      have hcalc :
          Smat a a + 2 * (-(Smat a b) / Smat b b) * Smat a b +
            (-(Smat a b) / Smat b b) ^ 2 * Smat b b =
          (Smat a a * Smat b b - Smat a b ^ 2) / Smat b b := by
        field_simp [ne_of_gt hbb_pos]
        ring
      rw [hcalc] at hval
      have hnum : 0 ≤ Smat a a * Smat b b - Smat a b ^ 2 :=
        (div_nonneg_iff.mp hval).resolve_right (fun hc => by linarith) |>.1
      linarith
  rw [← Real.sqrt_mul (hdiag a), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma psd_quadForm_le_trace_mul_normSq {K : ℕ} (Smat : Matrix (Fin K) (Fin K) ℝ)
    (hsym : Smat.transpose = Smat) (hpsd : ∀ v : Fin K → ℝ, 0 ≤ quadForm Smat v)
    (v : Fin K → ℝ) :
    quadForm Smat v ≤ Matrix.trace Smat * dotProduct v v := by
  have hdiag : ∀ i : Fin K, 0 ≤ Smat i i := by
    intro i
    have h := hpsd (Pi.single i 1)
    unfold quadForm at h
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have hstep1 :
      quadForm Smat v ≤
        ∑ a : Fin K, ∑ b : Fin K, |v a| * Real.sqrt (Smat a a) * (|v b| * Real.sqrt (Smat b b)) := by
    unfold quadForm
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    have h1 : v a * (Smat a b * v b) ≤ |v a * (Smat a b * v b)| := le_abs_self _
    have h2 : |v a * (Smat a b * v b)| = |v a| * |Smat a b| * |v b| := by
      rw [abs_mul, abs_mul]
      ring
    have h3 := psd_offdiag_bound Smat hsym hpsd a b
    have h4 : |v a| * |Smat a b| * |v b| ≤
        |v a| * (Real.sqrt (Smat a a) * Real.sqrt (Smat b b)) * |v b| := by
      have hva : 0 ≤ |v a| := abs_nonneg _
      have hvb : 0 ≤ |v b| := abs_nonneg _
      calc
        |v a| * |Smat a b| * |v b| = (|v a| * |v b|) * |Smat a b| := by ring
        _ ≤ (|v a| * |v b|) * (Real.sqrt (Smat a a) * Real.sqrt (Smat b b)) :=
              mul_le_mul_of_nonneg_left h3 (mul_nonneg hva hvb)
        _ = |v a| * (Real.sqrt (Smat a a) * Real.sqrt (Smat b b)) * |v b| := by ring
    linarith
  have hstep2 :
      (∑ a : Fin K, ∑ b : Fin K, |v a| * Real.sqrt (Smat a a) * (|v b| * Real.sqrt (Smat b b))) =
        (∑ a : Fin K, |v a| * Real.sqrt (Smat a a)) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hcs :
      (∑ a : Fin K, |v a| * Real.sqrt (Smat a a)) ^ 2 ≤
        (∑ a : Fin K, |v a| ^ 2) * (∑ a : Fin K, Real.sqrt (Smat a a) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => |v a|) (fun a => Real.sqrt (Smat a a))
  have hnorm : (∑ a : Fin K, |v a| ^ 2) = dotProduct v v := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro a _
    rw [sq_abs, sq]
  have htr : (∑ a : Fin K, Real.sqrt (Smat a a) ^ 2) = Matrix.trace Smat := by
    rw [Matrix.trace]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.diag_apply]
    exact Real.sq_sqrt (hdiag a)
  rw [hstep2] at hstep1
  rw [hnorm, htr] at hcs
  linarith

/-! ### Suite 1: Laplace-Smoothed Propensity & Unseen-Prior Rank-Extremality Audit (Erratum 1) -/

/-- **Suite 1 (`supplement_wire_definitions.tex` Eq. 1, lines 101-107)**:
    (1) Strict open-interval bounds `0 < 1/(2+tot) <= pi_t <= (1+tot)/(2+tot) < 1`;
    (2) Unseen prior `pi_t(0, 0) = 1/2`, exact convex-combination shrinkage toward `1/2`,
        and bias bound `|pi_t - pos/tot| <= 1/(2+tot)`;
    (3) Strict monotonicity in `pos` (increasing) and `tot` (decreasing);
    (4) **Audit Finding 1 (Rank-Extremality of "Neutral" Unseen Prior)**: exact iff
        `pi_t(pos, tot) < 1/2 <-> 2 * pos < tot`, proving that on any chain (`n >= 2`) where all
        seen residue types have empirical cryptic rate `< 1/2` (as in CryptoBench where the global
        base rate is `13524 / 234838 = 0.05759 << 1/2`), an unseen residue type (`pi = 1/2`) is
        strictly rank-maximal (`midRank = n - 1`, `wireDigit = 3`), contradicting the "neutral
        prior" claim;
    (5) **Repaired Empirical-Bayes Prior** `ebPropensity p0 pos tot = (2*p0 + pos)/(2 + tot)`:
        evaluates to `p0` when unseen (`tot = 0`), remains strictly in `(0, 1)`, and preserves sign
        relative to `p0` via exact shrinkage `pi_EB - p0 = (tot/(2+tot)) * (pos/tot - p0)`. -/
theorem solution_propensity_and_unseen_prior_audit :
    (∀ pos tot : ℕ, pos ≤ tot →
      0 < (1 : ℝ) / (2 + (tot : ℝ)) ∧
      (1 : ℝ) / (2 + (tot : ℝ)) ≤ laplacePropensity pos tot ∧
      laplacePropensity pos tot ≤ (1 + (tot : ℝ)) / (2 + (tot : ℝ)) ∧
      (1 + (tot : ℝ)) / (2 + (tot : ℝ)) < 1) ∧
    (laplacePropensity 0 0 = (1 : ℝ) / 2) ∧
    (∀ pos tot : ℕ, 0 < tot → pos ≤ tot →
      laplacePropensity pos tot =
        ((tot : ℝ) / (2 + (tot : ℝ))) * empiricalRate pos tot +
          (2 / (2 + (tot : ℝ))) * ((1 : ℝ) / 2) ∧
      laplacePropensity pos tot - (1 : ℝ) / 2 =
        ((tot : ℝ) / (2 + (tot : ℝ))) * (empiricalRate pos tot - (1 : ℝ) / 2) ∧
      |laplacePropensity pos tot - empiricalRate pos tot| ≤ 1 / (2 + (tot : ℝ))) ∧
    (∀ p1 p2 tot : ℕ, p1 < p2 → laplacePropensity p1 tot < laplacePropensity p2 tot) ∧
    (∀ pos t1 t2 : ℕ, t1 < t2 → laplacePropensity pos t2 < laplacePropensity pos t1) ∧
    (∀ pos tot : ℕ, laplacePropensity pos tot < (1 : ℝ) / 2 ↔ 2 * pos < tot) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (x : Fin n → ℝ) (i0 : Fin n),
      x i0 = laplacePropensity 0 0 →
      (∀ j : Fin n, j ≠ i0 → x j < (1 : ℝ) / 2) →
      midRank x i0 = (n : ℝ) - 1 ∧ wireDigit x i0 = 3) ∧
    (∀ p0 : ℝ, 0 < p0 → p0 < 1 →
      ebPropensity p0 0 0 = p0 ∧
      (∀ pos tot : ℕ, pos ≤ tot →
        0 < ebPropensity p0 pos tot ∧ ebPropensity p0 pos tot < 1) ∧
      (∀ pos tot : ℕ, 0 < tot →
        ebPropensity p0 pos tot - p0 =
          ((tot : ℝ) / (2 + (tot : ℝ))) * (empiricalRate pos tot - p0))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pos tot hle
    have hden : (0 : ℝ) < 2 + (tot : ℝ) := by positivity
    have hpos_r : (0 : ℝ) ≤ (pos : ℝ) := Nat.cast_nonneg _
    have hle_r : (pos : ℝ) ≤ (tot : ℝ) := by exact_mod_cast hle
    unfold laplacePropensity
    refine ⟨div_pos one_pos hden, ?_, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
    · exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
    · rw [div_lt_one hden]
      linarith
  · unfold laplacePropensity
    norm_num
  · intro pos tot htot hle
    have htot_pos : (0 : ℝ) < (tot : ℝ) := Nat.cast_pos.mpr htot
    have htot_ne : (tot : ℝ) ≠ 0 := ne_of_gt htot_pos
    have hden_pos : (0 : ℝ) < 2 + (tot : ℝ) := by linarith
    have hden_ne : (2 : ℝ) + (tot : ℝ) ≠ 0 := ne_of_gt hden_pos
    have hpos_r : (0 : ℝ) ≤ (pos : ℝ) := Nat.cast_nonneg _
    have hle_r : (pos : ℝ) ≤ (tot : ℝ) := by exact_mod_cast hle
    unfold laplacePropensity empiricalRate
    refine ⟨?_, ?_, ?_⟩
    · field_simp [htot_ne, hden_ne]
      ring
    · field_simp [htot_ne, hden_ne]
      ring
    · have hdiff :
          (1 + (pos : ℝ)) / (2 + (tot : ℝ)) - (pos : ℝ) / (tot : ℝ) =
            ((tot : ℝ) - 2 * (pos : ℝ)) / ((tot : ℝ) * (2 + (tot : ℝ))) := by
        field_simp [htot_ne, hden_ne]
        ring
      rw [hdiff, abs_div, abs_of_pos (mul_pos htot_pos hden_pos)]
      have habs : |(tot : ℝ) - 2 * (pos : ℝ)| ≤ (tot : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
      calc
        |(tot : ℝ) - 2 * (pos : ℝ)| / ((tot : ℝ) * (2 + (tot : ℝ)))
            ≤ (tot : ℝ) / ((tot : ℝ) * (2 + (tot : ℝ))) :=
              div_le_div_of_nonneg_right habs (le_of_lt (mul_pos htot_pos hden_pos))
        _ = 1 / (2 + (tot : ℝ)) := by field_simp [htot_ne, hden_ne]
  · intro p1 p2 tot hlt
    have hden : (0 : ℝ) < 2 + (tot : ℝ) := by positivity
    have hlt_r : (p1 : ℝ) < (p2 : ℝ) := by exact_mod_cast hlt
    unfold laplacePropensity
    exact div_lt_div_of_pos_right (by linarith) hden
  · intro pos t1 t2 hlt
    have hnum : (0 : ℝ) < 1 + (pos : ℝ) := by positivity
    have hden1 : (0 : ℝ) < 2 + (t1 : ℝ) := by positivity
    have hlt_r : (t1 : ℝ) < (t2 : ℝ) := by exact_mod_cast hlt
    unfold laplacePropensity
    exact div_lt_div_of_pos_left hnum hden1 (by linarith)
  · intro pos tot
    have hden : (0 : ℝ) < 2 + (tot : ℝ) := by positivity
    unfold laplacePropensity
    rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    constructor
    · intro h
      have h' : (2 * pos : ℝ) < (tot : ℝ) := by linarith
      exact_mod_cast h'
    · intro h
      have h' : (2 * pos : ℝ) < (tot : ℝ) := by exact_mod_cast h
      linarith
  · intro n hn x i0 hi0 hlt
    have hi0_val : x i0 = (1 : ℝ) / 2 := by
      rw [hi0]
      unfold laplacePropensity
      norm_num
    have hflt_lt : Finset.univ.filter (fun l : Fin n => x l < x i0) = Finset.univ.erase i0 := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hl heq
        subst heq
        exact lt_irrefl _ hl
      · intro hne
        rw [hi0_val]
        exact hlt l hne
    have hflt_eq : Finset.univ.filter (fun l : Fin n => x l = x i0) = {i0} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro heq
        by_contra hne
        have := hlt l hne
        linarith
      · intro h
        rw [h]
    have hmr : midRank x i0 = (n : ℝ) - 1 := by
      unfold midRank
      rw [hflt_lt, hflt_eq, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      norm_num
    refine ⟨hmr, ?_⟩
    unfold wireDigit
    rw [hmr]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← hcast, rankDigitReal_nat_eq_untied]
    unfold untiedRankDigit
    have hmax : max (n - 1) 1 = n - 1 := by omega
    rw [hmax, Nat.mul_div_cancel _ (by omega : 0 < n - 1)]
    norm_num
  · intro p0 hp0 hp1
    refine ⟨?_, ?_, ?_⟩
    · unfold ebPropensity
      norm_num
    · intro pos tot hle
      have hden : (0 : ℝ) < 2 + (tot : ℝ) := by positivity
      have hpos_r : (0 : ℝ) ≤ (pos : ℝ) := Nat.cast_nonneg _
      have hle_r : (pos : ℝ) ≤ (tot : ℝ) := by exact_mod_cast hle
      unfold ebPropensity
      refine ⟨div_pos (by linarith) hden, ?_⟩
      rw [div_lt_one hden]
      linarith
    · intro pos tot htot
      have htot_ne : (tot : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr htot)
      have hden_ne : (2 : ℝ) + (tot : ℝ) ≠ 0 := by positivity
      unfold ebPropensity empiricalRate
      field_simp [htot_ne, hden_ne]
      ring

/-! ### Suite 2: Multiscale Neighborhood Operators, Samuelson Coupling, Conservation & Erratum 2 -/

/-- **Suite 2 (`main.tex` lines 201-227; `supplement_wire_definitions.tex` lines 18-138)**:
    (1) Exact bias-variance identity `finsetRawVar = finsetCenteredVar >= 0` (proving `max(., 0)`
        in `sd_r` and `var_rho` is algebraically redundant over `R`) and zero-dispersion iff
        constancy on `N_r(i)`;
    (2) Sharp Samuelson coupling `(D_r[x]_i)^2 <= (|N_r(i)| - 1) * sd_r[x]_i^2` for every residue
        `i in N_r(i)`, with exact equality attained on `pathNbr3` with `rawScore3 = (0, 1, 0)`;
    (3) Exact degree-weighted conservation `sum_i |N_r(i)| * D_r[x]_i = 0` on every symmetric
        contact graph, contrasted with nonzero unweighted sum `sum_i D_r[rawScore3]_i = -1/3`;
    (4) Positive affine equivariance of mean, `sd_r`, and `D_r`, strict-monotonicity invariance
        of `K_r`, strict upper bound `0 <= K_r[x]_i <= 1 - 1/|N_r(i)| < 1`, and tie-aware reversal
        `K_r[x]_i + K_r[-x]_i = 1 - t_i / |N_r(i)|`;
    (5) **Audit Finding 2**: explicit non-strictly monotone function `g(t) = 0` refuting
        `supplement_wire_definitions.tex` line 138's unqualified "any monotone rescaling" claim
        for `K_r`;
    (6) Exact G5 shape-tensor algebraic syzygy `anisotropy = (1 - sphericity)/(1 + planarity +
        2 * sphericity) in [0, 1]` with `planarity + sphericity <= 1`. -/
theorem solution_multiscale_operators_and_descriptors :
    (∀ {α : Type*} (S : Finset α) (x : α → ℝ), S.Nonempty →
      finsetRawVar S x = finsetCenteredVar S x ∧
      0 ≤ finsetRawVar S x ∧
      finsetSd S x ^ 2 = finsetCenteredVar S x ∧
      (finsetSd S x = 0 ↔ ∀ j ∈ S, x j = finsetMean S x)) ∧
    (∀ {n : ℕ} (nbr : Fin n → Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n),
      i ∈ nbr i →
      (centeredDiff nbr x i) ^ 2 ≤
        (((nbr i).card : ℝ) - 1) * (finsetSd (nbr i) x) ^ 2) ∧
    ((centeredDiff pathNbr3 rawScore3 ⟨1, by omega⟩) ^ 2 =
      (((pathNbr3 ⟨1, by omega⟩).card : ℝ) - 1) *
        (finsetSd (pathNbr3 ⟨1, by omega⟩) rawScore3) ^ 2) ∧
    (∀ {n : ℕ} (nbr : Fin n → Finset (Fin n)) (x : Fin n → ℝ),
      (∀ i, i ∈ nbr i) →
      (∀ i j, j ∈ nbr i ↔ i ∈ nbr j) →
      ∑ i : Fin n, ((nbr i).card : ℝ) * centeredDiff nbr x i = 0) ∧
    (∑ i : Fin 3, centeredDiff pathNbr3 rawScore3 i = -(1 : ℝ) / 3) ∧
    (∀ {n : ℕ} (nbr : Fin n → Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) {a : ℝ}, 0 ≤ a →
      ∀ (b : ℝ), i ∈ nbr i →
      finsetMean (nbr i) (fun j => a * x j + b) = a * finsetMean (nbr i) x + b ∧
      finsetSd (nbr i) (fun j => a * x j + b) = a * finsetSd (nbr i) x ∧
      centeredDiff nbr (fun j => a * x j + b) i = a * centeredDiff nbr x i) ∧
    (∀ {n : ℕ} (nbr : Fin n → Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n),
      i ∈ nbr i →
      0 ≤ localRank nbr x i ∧
      localRank nbr x i ≤ 1 - 1 / ((nbr i).card : ℝ) ∧
      localRank nbr x i < 1 ∧
      (∀ g : ℝ → ℝ, StrictMono g → localRank nbr (g ∘ x) i = localRank nbr x i) ∧
      localRank nbr x i + localRank nbr (fun j => -x j) i =
        1 - (((nbr i).filter (fun j => x j = x i)).card : ℝ) / ((nbr i).card : ℝ)) ∧
    (Monotone (fun _ : ℝ => (0 : ℝ)) ∧
      localRank pathNbr3 rawScore3 ⟨1, by omega⟩ = (2 : ℝ) / 3 ∧
      localRank pathNbr3 ((fun _ : ℝ => (0 : ℝ)) ∘ rawScore3) ⟨1, by omega⟩ = 0) ∧
    (∀ l1 l2 l3 : ℝ, 0 ≤ l3 → l3 ≤ l2 → l2 ≤ l1 → 0 < l1 →
      0 ≤ g5Planarity l1 l2 l3 ∧
      0 ≤ g5Sphericity l1 l3 ∧
      g5Planarity l1 l2 l3 + g5Sphericity l1 l3 ≤ 1 ∧
      g5Anisotropy l1 l2 l3 =
        (1 - g5Sphericity l1 l3) / (1 + g5Planarity l1 l2 l3 + 2 * g5Sphericity l1 l3) ∧
      0 ≤ g5Anisotropy l1 l2 l3 ∧
      g5Anisotropy l1 l2 l3 ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α S x hS
    exact ⟨finsetRawVar_eq_finsetCenteredVar S x hS, finsetRawVar_nonneg S x hS,
      finsetSd_sq S x hS, finsetSd_eq_zero_iff S x hS⟩
  · intro n nbr x i hi
    set S := nbr i
    have hS : S.Nonempty := ⟨i, hi⟩
    rw [finsetSd_sq S x hS]
    set μ := finsetMean S x
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hcard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    have hsum_zero : ∑ j ∈ S, (x j - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      dsimp [μ]
      unfold finsetMean
      field_simp [hcard_ne]
      ring
    set S' := S.erase i
    have hcard' : (S'.card : ℝ) = (S.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.one_le_card.mpr hS), Nat.cast_one]
    have hsplit1 : ∑ j ∈ S, (x j - μ) = (x i - μ) + ∑ j ∈ S', (x j - μ) := by
      rw [← Finset.add_sum_erase S (fun j => x j - μ) hi]
    have hsum' : ∑ j ∈ S', (x j - μ) = -(x i - μ) := by linarith
    have hsplit2 : ∑ j ∈ S, (x j - μ) ^ 2 = (x i - μ) ^ 2 + ∑ j ∈ S', (x j - μ) ^ 2 := by
      rw [← Finset.add_sum_erase S (fun j => (x j - μ) ^ 2) hi]
    have hcs_raw :=
      Finset.sum_mul_sq_le_sq_mul_sq S' (fun _ => (1 : ℝ)) (fun j => x j - μ)
    have hcs : (∑ j ∈ S', (x j - μ)) ^ 2 ≤ (S'.card : ℝ) * ∑ j ∈ S', (x j - μ) ^ 2 := by
      simpa using hcs_raw
    rw [hsum', neg_sq, hcard'] at hcs
    have hmul :
        (S.card : ℝ) * (x i - μ) ^ 2 ≤ ((S.card : ℝ) - 1) * ∑ j ∈ S, (x j - μ) ^ 2 := by
      nlinarith
    unfold centeredDiff finsetCenteredVar finsetMean
    have hμ : (∑ j ∈ S, x j) / (S.card : ℝ) = μ := rfl
    rw [hμ]
    have hdiv :
        (x i - μ) ^ 2 ≤ (((S.card : ℝ) - 1) * ∑ j ∈ S, (x j - μ) ^ 2) / (S.card : ℝ) := by
      rw [le_div_iff₀ hcard_pos]
      linarith
    calc
      (x i - μ) ^ 2 ≤ (((S.card : ℝ) - 1) * ∑ j ∈ S, (x j - μ) ^ 2) / (S.card : ℝ) := hdiv
      _ = ((S.card : ℝ) - 1) * ((∑ j ∈ S, (x j - μ) ^ 2) / (S.card : ℝ)) := by ring
  · have h1 : pathNbr3 ⟨1, by omega⟩ = Finset.univ := by
      ext j
      fin_cases j <;> simp [pathNbr3]
    have hmean : finsetMean (pathNbr3 ⟨1, by omega⟩) rawScore3 = (1 : ℝ) / 3 := by
      rw [h1]
      unfold finsetMean
      rw [Fin.sum_univ_three]
      simp [rawScore3]
    have hsd2 : finsetSd (pathNbr3 ⟨1, by omega⟩) rawScore3 ^ 2 = (2 : ℝ) / 9 := by
      rw [finsetSd_sq _ _ ⟨⟨1, by omega⟩, by simp [pathNbr3]⟩]
      unfold finsetCenteredVar
      rw [hmean, h1]
      unfold finsetMean
      rw [Fin.sum_univ_three]
      simp [rawScore3]
      norm_num
    unfold centeredDiff
    rw [hmean, hsd2, h1]
    simp [rawScore3]
    norm_num
  · intro n nbr x hrefl hsym
    have hterm :
        ∀ i : Fin n,
          ((nbr i).card : ℝ) * centeredDiff nbr x i =
            ((nbr i).card : ℝ) * x i - ∑ j ∈ nbr i, x j := by
      intro i
      have hpos : (0 : ℝ) < ((nbr i).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hrefl i⟩)
      have hne : ((nbr i).card : ℝ) ≠ 0 := ne_of_gt hpos
      unfold centeredDiff finsetMean
      field_simp [hne]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hswap :
        ∑ i : Fin n, ∑ j ∈ nbr i, x j = ∑ j : Fin n, ((nbr j).card : ℝ) * x j := by
      calc
        ∑ i : Fin n, ∑ j ∈ nbr i, x j
            = ∑ i : Fin n, ∑ j : Fin n, if j ∈ nbr i then x j else 0 := by
                apply Finset.sum_congr rfl
                intro i _
                rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ j : Fin n, ∑ i : Fin n, if j ∈ nbr i then x j else 0 := Finset.sum_comm
        _ = ∑ j : Fin n, ∑ i : Fin n, if i ∈ nbr j then x j else 0 := by
              apply Finset.sum_congr rfl
              intro j _
              apply Finset.sum_congr rfl
              intro i _
              simp [hsym i j]
        _ = ∑ j : Fin n, ∑ _i ∈ nbr j, x j := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ j : Fin n, ((nbr j).card : ℝ) * x j := by
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.sum_const, nsmul_eq_mul]
    rw [hswap, sub_self]
  · rw [Fin.sum_univ_three]
    have h0 : centeredDiff pathNbr3 rawScore3 0 = -(1 : ℝ) / 2 := by
      unfold centeredDiff finsetMean pathNbr3
      simp [rawScore3]
      norm_num
    have h1 : centeredDiff pathNbr3 rawScore3 1 = (2 : ℝ) / 3 := by
      unfold centeredDiff finsetMean pathNbr3
      simp [rawScore3]
      norm_num
    have h2 : centeredDiff pathNbr3 rawScore3 2 = -(1 : ℝ) / 2 := by
      unfold centeredDiff finsetMean pathNbr3
      simp [rawScore3]
      norm_num
    rw [h0, h1, h2]
    norm_num
  · intro n nbr x i a ha b hi
    have hS : (nbr i).Nonempty := ⟨i, hi⟩
    refine ⟨finsetMean_affine (nbr i) x a b hS, finsetSd_affine (nbr i) x ha b hS, ?_⟩
    unfold centeredDiff
    rw [finsetMean_affine (nbr i) x a b hS]
    ring
  · intro n nbr x i hi
    set S := nbr i
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi⟩)
    have hcard_ne : (S.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    set sLt := S.filter (fun j => x j < x i)
    set sEq := S.filter (fun j => x j = x i)
    set sGt := S.filter (fun j => x i < x j)
    have hsub : sLt ⊆ S.erase i := by
      intro j hj
      simp only [sLt, Finset.mem_filter] at hj
      refine Finset.mem_erase.mpr ⟨?_, hj.1⟩
      intro heq
      subst heq
      exact lt_irrefl _ hj.2
    have hcard_le : sLt.card ≤ S.card - 1 := by
      have h := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem hi] at h
    have hcard_le_r : (sLt.card : ℝ) ≤ (S.card : ℝ) - 1 := by
      have h1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨i, hi⟩
      have h2 : (sLt.card : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      rwa [Nat.cast_sub h1, Nat.cast_one] at h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold localRank
      exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hcard_pos)
    · unfold localRank
      have h1 : (sLt.card : ℝ) / (S.card : ℝ) ≤ ((S.card : ℝ) - 1) / (S.card : ℝ) :=
        div_le_div_of_nonneg_right hcard_le_r (le_of_lt hcard_pos)
      have h2 : ((S.card : ℝ) - 1) / (S.card : ℝ) = 1 - 1 / (S.card : ℝ) := by
        field_simp [hcard_ne]
      linarith
    · unfold localRank
      have h1 : (sLt.card : ℝ) / (S.card : ℝ) ≤ 1 - 1 / (S.card : ℝ) := by
        have h' : (sLt.card : ℝ) / (S.card : ℝ) ≤ ((S.card : ℝ) - 1) / (S.card : ℝ) :=
          div_le_div_of_nonneg_right hcard_le_r (le_of_lt hcard_pos)
        have h'' : ((S.card : ℝ) - 1) / (S.card : ℝ) = 1 - 1 / (S.card : ℝ) := by
          field_simp [hcard_ne]
        linarith
      have hinv : (0 : ℝ) < 1 / (S.card : ℝ) := div_pos one_pos hcard_pos
      linarith
    · intro g hg
      unfold localRank
      have hfilt :
          (nbr i).filter (fun j => (g ∘ x) j < (g ∘ x) i) =
            (nbr i).filter (fun j => x j < x i) := by
        apply Finset.filter_congr
        intro j _
        exact hg.lt_iff_lt
      rw [hfilt]
    · unfold localRank
      have hflt_gt : S.filter (fun j => -x j < -x i) = sGt := by
        apply Finset.filter_congr
        intro j _
        exact neg_lt_neg_iff
      have hd1 : Disjoint sLt sEq := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [sLt, sEq, Finset.mem_filter] at h1 h2
        linarith
      have hd2 : Disjoint (sLt ∪ sEq) sGt := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with h1 | h1 <;> linarith
      have hunion : sLt ∪ sEq ∪ sGt = S := by
        ext j
        simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hj
          rcases lt_trichotomy (x j) (x i) with h | h | h
          · exact Or.inl (Or.inl ⟨hj, h⟩)
          · exact Or.inl (Or.inr ⟨hj, h⟩)
          · exact Or.inr ⟨hj, h⟩
      have hsum_card : sLt.card + sEq.card + sGt.card = S.card := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion]
      have hsum_r : (sLt.card : ℝ) + (sEq.card : ℝ) + (sGt.card : ℝ) = (S.card : ℝ) := by
        exact_mod_cast hsum_card
      change (sLt.card : ℝ) / (S.card : ℝ) +
          ((S.filter (fun j => -x j < -x i)).card : ℝ) / (S.card : ℝ) =
        1 - (sEq.card : ℝ) / (S.card : ℝ)
      rw [hflt_gt]
      field_simp [hcard_ne]
      linarith
  · refine ⟨fun _ _ _ => le_rfl, ?_, ?_⟩
    · unfold localRank pathNbr3
      have hfilt :
          ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 3)).filter
            (fun j => rawScore3 j < rawScore3 ⟨1, by omega⟩) =
          {⟨0, by omega⟩, ⟨2, by omega⟩} := by
        ext j
        rw [Finset.mem_filter]
        fin_cases j <;> simp [rawScore3]
      rw [hfilt]
      norm_num
    · unfold localRank pathNbr3
      have hfilt :
          ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin 3)).filter
            (fun j => ((fun _ : ℝ => (0 : ℝ)) ∘ rawScore3) j <
              ((fun _ : ℝ => (0 : ℝ)) ∘ rawScore3) ⟨1, by omega⟩) = ∅ := by
        ext j
        simp
      rw [hfilt]
      norm_num
  · intro l1 l2 l3 hl3 h32 h21 hl1
    have htr_pos : 0 < l1 + l2 + l3 := by linarith
    have hl1_ne : l1 ≠ 0 := ne_of_gt hl1
    have htr_ne : l1 + l2 + l3 ≠ 0 := ne_of_gt htr_pos
    unfold g5Anisotropy g5Planarity g5Sphericity
    refine ⟨div_nonneg (by linarith) (le_of_lt hl1), div_nonneg hl3 (le_of_lt hl1), ?_, ?_,
      div_nonneg (by linarith) (le_of_lt htr_pos), ?_⟩
    · rw [← add_div, div_le_one hl1]
      linarith
    · have hden : 1 + (l2 - l3) / l1 + 2 * (l3 / l1) = (l1 + l2 + l3) / l1 := by
        field_simp [hl1_ne]
        ring
      rw [hden]
      field_simp [hl1_ne, htr_ne]
    · rw [div_le_one htr_pos]
      linarith

/-! ### Suite 3: Within-Chain Mid-Rank Discretization, Parity Asymmetry, Mod-4 Bin Counts & Pair Bank (Erratum 3) -/

/-- **Suite 3 (`main.tex` lines 229-256; `supplement_wire_definitions.tex` Eq. 7)**:
    (1) Exact mid-rank bounds `[0, n - 1]`, digit range `{0, 1, 2, 3}`, strict-monotonicity
        invariance, order preservation, and **exact mid-rank negation duality**
        `midRank (-x) i = (n - 1) - midRank x i` (holding for arbitrary ties!);
    (2) **Audit Finding 3a (Even/Odd Sign-Reversal Parity Dichotomy)**: for untied chains `n >= 2`,
        sign-reversal symmetry `d(r) + d(n - 1 - r) = 3` holds for all `r < n` **if and only if
        `n` is even**; for every odd `n = 2*m + 1 >= 3`, the median rank maps to `d(m) = 2` so
        `d(m) + d(m) = 4 != 3`;
    (3) **Audit Finding 3b (Exact Mod-4 Untied Bin-Count Theorem)**: exact closed-form populations
        of all 4 bins for `n = 4q, 4q+1, 4q+2, 4q+3` (equal bins iff `4 | n`; bin 1 empty at
        `n = 3` with counts `[1, 0, 1, 1]`; exact `+1` upper-half bias `(c_2+c_3)-(c_0+c_1) = 1`
        for every odd `n >= 3`);
    (4) **Audit Finding 3c (Constant-Wire Collapse)**: every constant wire on `n >= 2` collapses
        all residues to digit `2` (upward-biased), vs digit `0` on `n = 1`;
    (5) Base-4 width-2 address bijection `(du, dv) <-> du + 4 * dv` with published example
        `(2, 1) |-> 6`, and exact pair-bank handshaking proving at least `629` of `645` wires
        occur in all `16` rounds (matching seed `20260725`'s `629 * 16 + 16 * 15 = 10,304`). -/
theorem solution_rank_discretization_and_address_bank :
    (∀ {n : ℕ} (x : Fin n → ℝ) (i : Fin n),
      0 ≤ midRank x i ∧
      midRank x i ≤ (n : ℝ) - 1 ∧
      wireDigit x i ≤ 3 ∧
      (∀ g : ℝ → ℝ, StrictMono g → midRank (g ∘ x) i = midRank x i ∧ wireDigit (g ∘ x) i = wireDigit x i) ∧
      (∀ k : Fin n, x i ≤ x k → midRank x i ≤ midRank x k ∧ wireDigit x i ≤ wireDigit x k) ∧
      midRank (fun l => -x l) i = ((n : ℝ) - 1) - midRank x i) ∧
    (∀ n : ℕ, 2 ≤ n →
      ((∀ r < n, untiedRankDigit n r + untiedRankDigit n (n - 1 - r) = 3) ↔ Even n)) ∧
    (∀ m : ℕ, 1 ≤ m → untiedRankDigit (2 * m + 1) m = 2) ∧
    (∀ q : ℕ, 1 ≤ q →
      (untiedBinCount (4 * q) 0 = q ∧ untiedBinCount (4 * q) 1 = q ∧
        untiedBinCount (4 * q) 2 = q ∧ untiedBinCount (4 * q) 3 = q) ∧
      (untiedBinCount (4 * q + 1) 0 = q ∧ untiedBinCount (4 * q + 1) 1 = q ∧
        untiedBinCount (4 * q + 1) 2 = q ∧ untiedBinCount (4 * q + 1) 3 = q + 1) ∧
      (untiedBinCount (4 * q + 2) 0 = q + 1 ∧ untiedBinCount (4 * q + 2) 1 = q ∧
        untiedBinCount (4 * q + 2) 2 = q ∧ untiedBinCount (4 * q + 2) 3 = q + 1) ∧
      (untiedBinCount (4 * q + 3) 0 = q + 1 ∧ untiedBinCount (4 * q + 3) 1 = q ∧
        untiedBinCount (4 * q + 3) 2 = q + 1 ∧ untiedBinCount (4 * q + 3) 3 = q + 1)) ∧
    (untiedBinCount 3 0 = 1 ∧ untiedBinCount 3 1 = 0 ∧
      untiedBinCount 3 2 = 1 ∧ untiedBinCount 3 3 = 1) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (c : ℝ) (i : Fin n),
      midRank (fun _ : Fin n => c) i = ((n : ℝ) - 1) / 2 ∧
      wireDigit (fun _ : Fin n => c) i = 2) ∧
    (∀ (c : ℝ) (i : Fin 1),
      midRank (fun _ : Fin 1 => c) i = 0 ∧ wireDigit (fun _ : Fin 1 => c) i = 0) ∧
    (∀ du dv : ℕ, du < 4 → dv < 4 →
      tableAddress du dv < 16 ∧
      addressFirst (tableAddress du dv) = du ∧
      addressSecond (tableAddress du dv) = dv) ∧
    (∀ a : ℕ, a < 16 → tableAddress (addressFirst a) (addressSecond a) = a) ∧
    (tableAddress 2 1 = 6) ∧
    (∀ c : Fin 645 → ℕ, (∀ w, c w ≤ 16) → (∑ w : Fin 645, c w) = 2 * 5152 →
      629 ≤ (Finset.univ.filter (fun w : Fin 645 => c w = 16)).card) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x i
    obtain ⟨hlo, hhi⟩ := midRank_bounds x i
    refine ⟨hlo, hhi, Nat.min_le_left _ _, ?_, ?_, ?_⟩
    · intro g hg
      have hmr : midRank (g ∘ x) i = midRank x i := by
        unfold midRank
        have h1 :
            Finset.univ.filter (fun l : Fin n => (g ∘ x) l < (g ∘ x) i) =
              Finset.univ.filter (fun l : Fin n => x l < x i) := by
          apply Finset.filter_congr
          intro l _
          exact hg.lt_iff_lt
        have h2 :
            Finset.univ.filter (fun l : Fin n => (g ∘ x) l = (g ∘ x) i) =
              Finset.univ.filter (fun l : Fin n => x l = x i) := by
          apply Finset.filter_congr
          intro l _
          exact hg.injective.eq_iff
        rw [h1, h2]
      exact ⟨hmr, by unfold wireDigit; rw [hmr]⟩
    · intro k hik
      have hmr : midRank x i ≤ midRank x k := by
        rcases eq_or_lt_of_le hik with heq | hlt
        · unfold midRank
          simp [heq]
        · unfold midRank
          set sLtI := Finset.univ.filter (fun l : Fin n => x l < x i)
          set sEqI := Finset.univ.filter (fun l : Fin n => x l = x i)
          set sLtK := Finset.univ.filter (fun l : Fin n => x l < x k)
          set sEqK := Finset.univ.filter (fun l : Fin n => x l = x k)
          have hdisj : Disjoint sLtI sEqI := by
            rw [Finset.disjoint_left]
            intro l h1 h2
            simp only [sLtI, sEqI, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            linarith
          have hsub : sLtI ∪ sEqI ⊆ sLtK := by
            intro l hl
            simp only [sLtI, sEqI, sLtK, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and] at hl ⊢
            rcases hl with hl | hl <;> linarith
          have hcard : sLtI.card + sEqI.card ≤ sLtK.card := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card hsub
          have hkEq : 1 ≤ sEqK.card := Finset.one_le_card.mpr ⟨k, by simp [sEqK]⟩
          have hiEq : 1 ≤ sEqI.card := Finset.one_le_card.mpr ⟨i, by simp [sEqI]⟩
          have hcard_r : (sLtI.card : ℝ) + (sEqI.card : ℝ) ≤ (sLtK.card : ℝ) := by
            exact_mod_cast hcard
          have hkEq_r : (1 : ℝ) ≤ (sEqK.card : ℝ) := by exact_mod_cast hkEq
          have hiEq_r : (1 : ℝ) ≤ (sEqI.card : ℝ) := by exact_mod_cast hiEq
          linarith
      refine ⟨hmr, ?_⟩
      unfold wireDigit rankDigitReal
      apply min_le_min le_rfl
      apply Nat.floor_mono
      have hden : (0 : ℝ) < ((max (n - 1) 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hden)
    · unfold midRank
      set sLt := Finset.univ.filter (fun l : Fin n => x l < x i)
      set sEq := Finset.univ.filter (fun l : Fin n => x l = x i)
      set sGt := Finset.univ.filter (fun l : Fin n => x i < x l)
      have h1 : Finset.univ.filter (fun l : Fin n => -x l < -x i) = sGt := by
        apply Finset.filter_congr
        intro l _
        exact neg_lt_neg_iff
      have h2 : Finset.univ.filter (fun l : Fin n => -x l = -x i) = sEq := by
        apply Finset.filter_congr
        intro l _
        exact neg_inj
      rw [h1, h2]
      have hd1 : Disjoint sLt sEq := by
        rw [Finset.disjoint_left]
        intro l ha hb
        simp only [sLt, sEq, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        linarith
      have hd2 : Disjoint (sLt ∪ sEq) sGt := by
        rw [Finset.disjoint_left]
        intro l ha hb
        simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and] at ha hb
        rcases ha with ha | ha <;> linarith
      have hunion : sLt ∪ sEq ∪ sGt = Finset.univ := by
        ext l
        simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        rcases lt_trichotomy (x l) (x i) with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hsum_card : sLt.card + sEq.card + sGt.card = n := by
        rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, hunion,
          Finset.card_univ, Fintype.card_fin]
      have hsum_r : (sLt.card : ℝ) + (sEq.card : ℝ) + (sGt.card : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum_card
      linarith
  · intro n hn
    constructor
    · intro hsym
      by_contra hnot
      have hodd : n % 2 = 1 := by
        rcases Nat.even_or_odd n with he | ⟨m, hm⟩
        · exact absurd he hnot
        · omega
      set m := n / 2
      have hval := hsym m (by omega)
      have hsub : n - 1 - m = m := by omega
      rw [hsub] at hval
      have hd : untiedRankDigit n m = 2 := by
        unfold untiedRankDigit
        have hmax : max (n - 1) 1 = 2 * m := by omega
        rw [hmax]
        have hdiv : 4 * m / (2 * m) = 2 := by
          have : 4 * m = 2 * (2 * m) := by ring
          rw [this, Nat.mul_div_cancel _ (by omega)]
        rw [hdiv]
        norm_num
      omega
    · exact untiedRankDigit_even_sym hn
  · intro m hm
    unfold untiedRankDigit
    have hmax : max (2 * m + 1 - 1) 1 = 2 * m := by omega
    rw [hmax]
    have hdiv : 4 * m / (2 * m) = 2 := by
      have : 4 * m = 2 * (2 * m) := by ring
      rw [this, Nat.mul_div_cancel _ (by omega)]
    rw [hdiv]
    norm_num
  · intro q hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using untiedBinCount_filter_Ico (4 * q) 0 0 q (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q - 1) 1 = 4 * q - 1 := by omega
          rw [this, min3_div_eq_zero_iff (4 * r) (4 * q - 1) (by omega)]; omega)
      · have h := untiedBinCount_filter_Ico (4 * q) 1 q (2 * q) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q - 1) 1 = 4 * q - 1 := by omega
          rw [this, min3_div_eq_one_iff (4 * r) (4 * q - 1) (by omega)]; omega)
        omega
      · have h := untiedBinCount_filter_Ico (4 * q) 2 (2 * q) (3 * q) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q - 1) 1 = 4 * q - 1 := by omega
          rw [this, min3_div_eq_two_iff (4 * r) (4 * q - 1) (by omega)]; omega)
        omega
      · have h := untiedBinCount_filter_Ico (4 * q) 3 (3 * q) (4 * q) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q - 1) 1 = 4 * q - 1 := by omega
          rw [this, min3_div_eq_three_iff (4 * r) (4 * q - 1) (by omega)]; omega)
        omega
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using untiedBinCount_filter_Ico (4 * q + 1) 0 0 q (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 1 - 1) 1 = 4 * q := by omega
          rw [this, min3_div_eq_zero_iff (4 * r) (4 * q) (by omega)]; omega)
      · have h := untiedBinCount_filter_Ico (4 * q + 1) 1 q (2 * q) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 1 - 1) 1 = 4 * q := by omega
          rw [this, min3_div_eq_one_iff (4 * r) (4 * q) (by omega)]; omega)
        omega
      · have h := untiedBinCount_filter_Ico (4 * q + 1) 2 (2 * q) (3 * q) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 1 - 1) 1 = 4 * q := by omega
          rw [this, min3_div_eq_two_iff (4 * r) (4 * q) (by omega)]; omega)
        omega
      · have h := untiedBinCount_filter_Ico (4 * q + 1) 3 (3 * q) (4 * q + 1) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 1 - 1) 1 = 4 * q := by omega
          rw [this, min3_div_eq_three_iff (4 * r) (4 * q) (by omega)]; omega)
        omega
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using untiedBinCount_filter_Ico (4 * q + 2) 0 0 (q + 1) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 2 - 1) 1 = 4 * q + 1 := by omega
          rw [this, min3_div_eq_zero_iff (4 * r) (4 * q + 1) (by omega)]; omega)
      · have h := untiedBinCount_filter_Ico (4 * q + 2) 1 (q + 1) (2 * q + 1) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 2 - 1) 1 = 4 * q + 1 := by omega
          rw [this, min3_div_eq_one_iff (4 * r) (4 * q + 1) (by omega)]; omega)
        omega
      · have h := untiedBinCount_filter_Ico (4 * q + 2) 2 (2 * q + 1) (3 * q + 1) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 2 - 1) 1 = 4 * q + 1 := by omega
          rw [this, min3_div_eq_two_iff (4 * r) (4 * q + 1) (by omega)]; omega)
        omega
      · have h := untiedBinCount_filter_Ico (4 * q + 2) 3 (3 * q + 1) (4 * q + 2) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 2 - 1) 1 = 4 * q + 1 := by omega
          rw [this, min3_div_eq_three_iff (4 * r) (4 * q + 1) (by omega)]; omega)
        omega
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using untiedBinCount_filter_Ico (4 * q + 3) 0 0 (q + 1) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 3 - 1) 1 = 4 * q + 2 := by omega
          rw [this, min3_div_eq_zero_iff (4 * r) (4 * q + 2) (by omega)]; omega)
      · have h := untiedBinCount_filter_Ico (4 * q + 3) 1 (q + 1) (2 * q + 1) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 3 - 1) 1 = 4 * q + 2 := by omega
          rw [this, min3_div_eq_one_iff (4 * r) (4 * q + 2) (by omega)]; omega)
        omega
      · have h := untiedBinCount_filter_Ico (4 * q + 3) 2 (2 * q + 1) (3 * q + 2) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 3 - 1) 1 = 4 * q + 2 := by omega
          rw [this, min3_div_eq_two_iff (4 * r) (4 * q + 2) (by omega)]; omega)
        omega
      · have h := untiedBinCount_filter_Ico (4 * q + 3) 3 (3 * q + 2) (4 * q + 3) (by omega) (fun r hr => by
          unfold untiedRankDigit
          have : max (4 * q + 3 - 1) 1 = 4 * q + 2 := by omega
          rw [this, min3_div_eq_three_iff (4 * r) (4 * q + 2) (by omega)]; omega)
        omega
  · decide
  · intro n hn c i
    have hmr : midRank (fun _ : Fin n => c) i = ((n : ℝ) - 1) / 2 := by
      unfold midRank
      simp
    refine ⟨hmr, ?_⟩
    unfold wireDigit rankDigitReal
    rw [hmr]
    have hmax : max (n - 1) 1 = n - 1 := by omega
    rw [hmax]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hne : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [hcast]
    have hval : 4 * (((n : ℝ) - 1) / 2) / ((n : ℝ) - 1) = 2 := by
      field_simp [hne]
      ring
    rw [hval]
    norm_num
  · intro c i
    have hmr : midRank (fun _ : Fin 1 => c) i = 0 := by
      unfold midRank
      simp
    refine ⟨hmr, ?_⟩
    unfold wireDigit rankDigitReal
    rw [hmr]
    norm_num
  · intro du dv hdu hdv
    unfold tableAddress addressFirst addressSecond
    omega
  · intro a ha
    unfold tableAddress addressFirst addressSecond
    omega
  · decide
  · intro c hc hsum
    set Sfull := Finset.univ.filter (fun w : Fin 645 => c w = 16)
    set Sshort := Finset.univ.filter (fun w : Fin 645 => c w < 16)
    have hdef_sum : ∑ w : Fin 645, (16 - c w) = 16 := by
      have h1 : (∑ w : Fin 645, (16 - c w)) + (∑ w : Fin 645, c w) = ∑ _w : Fin 645, 16 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w _
        exact Nat.sub_add_cancel (hc w)
      have h2 : (∑ _w : Fin 645, 16) = 645 * 16 := by simp
      omega
    have hshort_le : Sshort.card ≤ 16 := by
      calc
        Sshort.card = ∑ _w ∈ Sshort, 1 := by simp
        _ ≤ ∑ w ∈ Sshort, (16 - c w) := by
              apply Finset.sum_le_sum
              intro w hw
              simp only [Sshort, Finset.mem_filter, Finset.mem_univ, true_and] at hw
              omega
        _ ≤ ∑ w : Fin 645, (16 - c w) :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = 16 := hdef_sum
    have hpart : Sfull.card + Sshort.card = 645 := by
      have hd : Disjoint Sfull Sshort := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        simp only [Sfull, Sshort, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        omega
      have hu : Sfull ∪ Sshort = Finset.univ := by
        ext w
        simp only [Sfull, Sshort, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        have := hc w
        omega
      rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    omega

/-! ### Suite 4: Integer-Weighted Counting Table Score `S(i)`, Auditability & Brier-Skill Identity -/

/-- **Suite 4 (`main.tex` lines 250-266)**:
    (1) Safe piecewise cell lookup `cellRateSafe in [0, 1]` vs raw display `0/0` fallback gap
        `p0 > 0` on unseen cells (`NTabCellsEmpty = 825`);
    (2) Exact sharp range `-M_- <= S(i) <= M_+`, `M_+ + M_- = L_1(m) <= K * M`, with explicit
        attainment of both endpoints `+M_+` and `-M_-`;
    (3) Exact half-split family partition of unity `sum_g familySplitScore g = S(i)` covering all
        cross-family width-2 lookup tables (`AudTablesMixed = 4,435`);
    (4) Exact Hamming / single-wire perturbation Lipschitz bound
        `|S(v1) - S(v2)| <= sum_{k in T} |m_k| <= |T| * M` (so single-wire change `|T| <= 16`,
        `M = 32` shifts `S(i)` by at most `512`);
    (5) Exact training-fold martingale calibration `tableTrainMean = p0` and **exact Brier-skill
        class-separation identity** `mu_{1,k} - mu_{0,k} = Var_train(v_k) / (p0 * (1 - p0)) in [0, 1]`
        (proving every table has nonnegative training class-mean separation, vanishing iff constant). -/
theorem solution_counting_table_score_and_calibration :
    (∀ p0 : ℝ, ∀ pos tot : ℕ, pos ≤ tot → 0 ≤ p0 → p0 ≤ 1 →
      0 ≤ cellRateSafe p0 pos tot ∧ cellRateSafe p0 pos tot ≤ 1) ∧
    (∀ p0 : ℝ, 0 < p0 → cellRateRaw 0 0 = 0 ∧ cellRateSafe p0 0 0 = p0 ∧
      cellRateSafe p0 0 0 ≠ cellRateRaw 0 0) ∧
    (∀ {K : ℕ} (m : Fin K → ℤ),
      posWeightSum m + negWeightSum m = fanOutL1 m ∧
      (∀ v : Fin K → ℝ, (∀ k, 0 ≤ v k ∧ v k ≤ 1) →
        -negWeightSum m ≤ unaggScore m v ∧
        unaggScore m v ≤ posWeightSum m ∧
        |unaggScore m v| ≤ fanOutL1 m) ∧
      (∃ vMax vMin : Fin K → ℝ,
        (∀ k, 0 ≤ vMax k ∧ vMax k ≤ 1) ∧
        (∀ k, 0 ≤ vMin k ∧ vMin k ≤ 1) ∧
        unaggScore m vMax = posWeightSum m ∧
        unaggScore m vMin = -negWeightSum m)) ∧
    (∀ {K : ℕ} (m : Fin K → ℤ) (M : ℕ),
      (∀ k, |(m k : ℝ)| ≤ (M : ℝ)) → fanOutL1 m ≤ (K : ℝ) * (M : ℝ)) ∧
    (∀ {K G : ℕ} (m : Fin K → ℤ) (v : Fin K → ℝ) (uFam vFam : Fin K → Fin G),
      ∑ g : Fin G, familySplitScore m v uFam vFam g = unaggScore m v) ∧
    (∀ {K : ℕ} (m : Fin K → ℤ) (v1 v2 : Fin K → ℝ) (T : Finset (Fin K)) (M : ℕ),
      (∀ k, 0 ≤ v1 k ∧ v1 k ≤ 1) →
      (∀ k, 0 ≤ v2 k ∧ v2 k ≤ 1) →
      (∀ k, k ∉ T → v1 k = v2 k) →
      (∀ k, |(m k : ℝ)| ≤ (M : ℝ)) →
      |unaggScore m v1 - unaggScore m v2| ≤ ∑ k ∈ T, |(m k : ℝ)| ∧
      |unaggScore m v1 - unaggScore m v2| ≤ (T.card : ℝ) * (M : ℝ)) ∧
    (∀ (pos tot : Fin 16 → ℕ) (N Npos : ℕ),
      (∀ a, pos a ≤ tot a) →
      (∑ a : Fin 16, tot a) = N →
      (∑ a : Fin 16, pos a) = Npos →
      0 < Npos → Npos < N →
      let p0 : ℝ := (Npos : ℝ) / (N : ℝ)
      tableTrainMean pos tot N = p0 ∧
      tableClassMean1 pos tot Npos - tableClassMean0 pos tot (N - Npos) =
        tableTrainVar pos tot N p0 / (p0 * (1 - p0)) ∧
      0 ≤ tableClassMean1 pos tot Npos - tableClassMean0 pos tot (N - Npos) ∧
      tableClassMean1 pos tot Npos - tableClassMean0 pos tot (N - Npos) ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p0 pos tot hle hp0 hp1
    unfold cellRateSafe
    split_ifs with h0
    · exact ⟨hp0, hp1⟩
    · have ht : (0 : ℝ) < (tot : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hp_r : (pos : ℝ) ≤ (tot : ℝ) := by exact_mod_cast hle
      exact ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt ht), (div_le_one ht).mpr hp_r⟩
  · intro p0 hp0
    unfold cellRateRaw cellRateSafe
    simp [ne_of_gt hp0]
  · intro K m
    have hsplit : posWeightSum m + negWeightSum m = fanOutL1 m := by
      unfold posWeightSum negWeightSum fanOutL1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rcases le_total (0 : ℝ) (m k : ℝ) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
    refine ⟨hsplit, ?_, ?_⟩
    · intro v hv
      have hlo : -negWeightSum m ≤ unaggScore m v := by
        unfold negWeightSum unaggScore
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_le_sum
        intro k _
        obtain ⟨hv0, hv1⟩ := hv k
        rcases le_total (0 : ℝ) (m k : ℝ) with h | h
        · rw [max_eq_right (by linarith : -(m k : ℝ) ≤ 0), neg_zero]
          exact mul_nonneg h hv0
        · rw [max_eq_left (by linarith : 0 ≤ -(m k : ℝ)), neg_neg]
          nlinarith
      have hhi : unaggScore m v ≤ posWeightSum m := by
        unfold posWeightSum unaggScore
        apply Finset.sum_le_sum
        intro k _
        obtain ⟨hv0, hv1⟩ := hv k
        rcases le_total (0 : ℝ) (m k : ℝ) with h | h
        · rw [max_eq_left h]
          nlinarith
        · rw [max_eq_right h]
          nlinarith
      have hpos_nn : 0 ≤ posWeightSum m := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
      have hneg_nn : 0 ≤ negWeightSum m := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
      refine ⟨hlo, hhi, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · refine ⟨fun k => if 0 ≤ m k then 1 else 0, fun k => if 0 ≤ m k then 0 else 1, ?_, ?_, ?_, ?_⟩
      · intro k; dsimp only; split_ifs <;> norm_num
      · intro k; dsimp only; split_ifs <;> norm_num
      · unfold unaggScore posWeightSum
        apply Finset.sum_congr rfl
        intro k _
        dsimp only
        split_ifs with h
        · have hr : (0 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast h
          rw [mul_one, max_eq_left hr]
        · have hr : (m k : ℝ) ≤ 0 := by
            have : m k ≤ 0 := by omega
            exact_mod_cast this
          rw [mul_zero, max_eq_right hr]
      · unfold unaggScore negWeightSum
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only
        split_ifs with h
        · have hr : (0 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast h
          rw [mul_zero, max_eq_right (by linarith), neg_zero]
        · have hr : (m k : ℝ) ≤ 0 := by
            have : m k ≤ 0 := by omega
            exact_mod_cast this
          rw [mul_one, max_eq_left (by linarith), neg_neg]
  · intro K m M hM
    unfold fanOutL1
    calc
      ∑ k : Fin K, |(m k : ℝ)| ≤ ∑ _k : Fin K, (M : ℝ) := Finset.sum_le_sum (fun k _ => hM k)
      _ = (K : ℝ) * (M : ℝ) := by simp
  · intro K G m v uFam vFam
    unfold familySplitScore unaggScore
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum]
    have hpart :
        ∑ g : Fin G,
          (((if uFam k = g then (1 : ℝ) else 0) + (if vFam k = g then (1 : ℝ) else 0)) / 2) = 1 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      norm_num
    rw [hpart, mul_one]
  · intro K m v1 v2 T M hv1 hv2 hagree hM
    have hdiff :
        unaggScore m v1 - unaggScore m v2 = ∑ k ∈ T, (m k : ℝ) * (v1 k - v2 k) := by
      unfold unaggScore
      rw [← Finset.sum_sub_distrib]
      have hcongr : ∀ k : Fin K, (m k : ℝ) * v1 k - (m k : ℝ) * v2 k =
          (m k : ℝ) * (v1 k - v2 k) := fun _ => by ring
      simp_rw [hcongr]
      symm
      apply Finset.sum_subset (Finset.subset_univ T)
      intro k _ hnot
      rw [hagree k hnot, sub_self, mul_zero]
    have hbound1 : |unaggScore m v1 - unaggScore m v2| ≤ ∑ k ∈ T, |(m k : ℝ)| := by
      rw [hdiff]
      calc
        |∑ k ∈ T, (m k : ℝ) * (v1 k - v2 k)|
            ≤ ∑ k ∈ T, |(m k : ℝ) * (v1 k - v2 k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ T, |(m k : ℝ)| := by
              apply Finset.sum_le_sum
              intro k _
              rw [abs_mul]
              have hvd : |v1 k - v2 k| ≤ 1 := by
                obtain ⟨a0, a1⟩ := hv1 k
                obtain ⟨b0, b1⟩ := hv2 k
                exact abs_le.mpr ⟨by linarith, by linarith⟩
              calc
                |(m k : ℝ)| * |v1 k - v2 k| ≤ |(m k : ℝ)| * 1 :=
                  mul_le_mul_of_nonneg_left hvd (abs_nonneg _)
                _ = |(m k : ℝ)| := mul_one _
    have hbound2 : ∑ k ∈ T, |(m k : ℝ)| ≤ (T.card : ℝ) * (M : ℝ) := by
      calc
        ∑ k ∈ T, |(m k : ℝ)| ≤ ∑ _k ∈ T, (M : ℝ) := Finset.sum_le_sum (fun k _ => hM k)
        _ = (T.card : ℝ) * (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    exact ⟨hbound1, le_trans hbound1 hbound2⟩
  · intro pos tot N Npos hle htotSum hposSum hNpos hNlt p0
    let Nr : ℝ := (N : ℝ)
    let Pr : ℝ := (Npos : ℝ)
    let Mr : ℝ := Nr - Pr
    have hN_pos : 0 < Nr := Nat.cast_pos.mpr (lt_trans hNpos hNlt)
    have hN_ne : Nr ≠ 0 := ne_of_gt hN_pos
    have hP_pos : 0 < Pr := Nat.cast_pos.mpr hNpos
    have hP_ne : Pr ≠ 0 := ne_of_gt hP_pos
    have hNneg_nat : 0 < N - Npos := Nat.sub_pos_of_lt hNlt
    have hNneg_cast : ((N - Npos : ℕ) : ℝ) = Mr := Nat.cast_sub (le_of_lt hNlt)
    have hM_pos : 0 < Mr := by
      rw [← hNneg_cast]
      exact Nat.cast_pos.mpr hNneg_nat
    have hM_ne : Mr ≠ 0 := ne_of_gt hM_pos
    have hp0_pos : 0 < p0 := div_pos hP_pos hN_pos
    have hp1_eq : 1 - p0 = Mr / Nr := by
      dsimp [p0, Mr, Nr, Pr]
      have hN_ne' : (N : ℝ) ≠ 0 := hN_ne
      field_simp [hN_ne']
    have hp1_pos : 0 < 1 - p0 := by
      rw [hp1_eq]
      exact div_pos hM_pos hN_pos
    have htotSum_r : (∑ a : Fin 16, (tot a : ℝ)) = Nr := by
      dsimp [Nr]; exact_mod_cast htotSum
    have hposSum_r : (∑ a : Fin 16, (pos a : ℝ)) = Pr := by
      dsimp [Pr]; exact_mod_cast hposSum
    have hmean : tableTrainMean pos tot N = p0 := by
      unfold tableTrainMean
      have hcongr :
          ∀ a : Fin 16,
            (if tot a = 0 then (0 : ℝ) else (tot a : ℝ) * ((pos a : ℝ) / (tot a : ℝ))) =
              (pos a : ℝ) := by
        intro a
        split_ifs with h0
        · have hp0a : pos a = 0 := Nat.le_zero.mp (h0 ▸ hle a)
          simp [hp0a]
        · have ht_ne : (tot a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          field_simp [ht_ne]
      rw [Finset.sum_congr rfl (fun a _ => hcongr a), hposSum_r]
    let Q2 : ℝ := ∑ a : Fin 16,
      if tot a = 0 then (0 : ℝ) else (pos a : ℝ) * ((pos a : ℝ) / (tot a : ℝ))
    have hmu1 : tableClassMean1 pos tot Npos = Q2 / Pr := rfl
    have hmu0 : tableClassMean0 pos tot (N - Npos) = (Pr - Q2) / Mr := by
      have hcongr :
          ∀ a : Fin 16,
            (if tot a = 0 then (0 : ℝ)
              else ((tot a - pos a : ℕ) : ℝ) * ((pos a : ℝ) / (tot a : ℝ))) =
            (pos a : ℝ) -
              (if tot a = 0 then (0 : ℝ) else (pos a : ℝ) * ((pos a : ℝ) / (tot a : ℝ))) := by
        intro a
        split_ifs with h0
        · have hp0a : pos a = 0 := Nat.le_zero.mp (h0 ▸ hle a)
          simp [hp0a]
        · have ht_ne : (tot a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          rw [Nat.cast_sub (hle a)]
          field_simp [ht_ne]
      have hnum :
          (∑ a : Fin 16,
            if tot a = 0 then (0 : ℝ)
            else ((tot a - pos a : ℕ) : ℝ) * ((pos a : ℝ) / (tot a : ℝ))) = Pr - Q2 := by
        rw [Finset.sum_congr rfl (fun a _ => hcongr a), Finset.sum_sub_distrib, hposSum_r]
      unfold tableClassMean0
      rw [hnum, hNneg_cast]
    have hvar_eq : tableTrainVar pos tot N p0 = (Q2 * Nr - Pr ^ 2) / Nr ^ 2 := by
      have hcongr :
          ∀ a : Fin 16,
            (if tot a = 0 then (0 : ℝ)
              else (tot a : ℝ) * ((pos a : ℝ) / (tot a : ℝ) - p0) ^ 2) =
            (if tot a = 0 then (0 : ℝ) else (pos a : ℝ) * ((pos a : ℝ) / (tot a : ℝ))) -
              2 * p0 * (pos a : ℝ) + p0 ^ 2 * (tot a : ℝ) := by
        intro a
        split_ifs with h0
        · have hp0a : pos a = 0 := Nat.le_zero.mp (h0 ▸ hle a)
          simp [hp0a, h0]
        · have ht_ne : (tot a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          field_simp [ht_ne]
          ring
      have hsum_split :
          (∑ a : Fin 16,
            if tot a = 0 then (0 : ℝ)
            else (tot a : ℝ) * ((pos a : ℝ) / (tot a : ℝ) - p0) ^ 2) =
          Q2 - 2 * p0 * Pr + p0 ^ 2 * Nr := by
        rw [Finset.sum_congr rfl (fun a _ => hcongr a), Finset.sum_add_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hposSum_r, htotSum_r]
      unfold tableTrainVar
      rw [hsum_split]
      have halg : ∀ q : ℝ, (q - 2 * (Pr / Nr) * Pr + (Pr / Nr) ^ 2 * Nr) / Nr =
          (q * Nr - Pr ^ 2) / Nr ^ 2 := fun q => by
        field_simp [hN_ne]
        ring
      exact halg Q2
    have hbrier :
        tableClassMean1 pos tot Npos - tableClassMean0 pos tot (N - Npos) =
          tableTrainVar pos tot N p0 / (p0 * (1 - p0)) := by
      rw [hmu1, hmu0, hvar_eq, hp1_eq]
      have hprod : p0 * (Mr / Nr) = Pr * Mr / Nr ^ 2 := by
        have hp0_def : p0 = Pr / Nr := rfl
        rw [hp0_def]
        ring
      rw [hprod]
      have halg : ∀ q : ℝ, q / Pr - (Pr - q) / Mr = (q * Nr - Pr ^ 2) / Nr ^ 2 / (Pr * Mr / Nr ^ 2) := by
        intro q
        have hM_def : Pr + Mr = Nr := by dsimp [Mr]; ring
        field_simp [hN_ne, hP_ne, hM_ne]
        nlinarith [hM_def]
      exact halg Q2
    have hvar_nn : 0 ≤ tableTrainVar pos tot N p0 := by
      unfold tableTrainVar
      apply div_nonneg
      · apply Finset.sum_nonneg
        intro a _
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
      · exact le_of_lt hN_pos
    have hmu1_le : tableClassMean1 pos tot Npos ≤ 1 := by
      unfold tableClassMean1
      rw [div_le_one hP_pos]
      calc
        ∑ a : Fin 16, (if tot a = 0 then (0 : ℝ) else (pos a : ℝ) * ((pos a : ℝ) / (tot a : ℝ)))
            ≤ ∑ a : Fin 16, (pos a : ℝ) := by
              apply Finset.sum_le_sum
              intro a _
              split_ifs with h0
              · exact Nat.cast_nonneg _
              · have ht_pos : (0 : ℝ) < (tot a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
                have hrat : (pos a : ℝ) / (tot a : ℝ) ≤ 1 :=
                  (div_le_one ht_pos).mpr (by exact_mod_cast hle a)
                calc
                  (pos a : ℝ) * ((pos a : ℝ) / (tot a : ℝ)) ≤ (pos a : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left hrat (Nat.cast_nonneg _)
                  _ = (pos a : ℝ) := mul_one _
        _ = Pr := hposSum_r
    have hmu0_nn : 0 ≤ tableClassMean0 pos tot (N - Npos) := by
      unfold tableClassMean0
      apply div_nonneg
      · apply Finset.sum_nonneg
        intro a _
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      · rw [hNneg_cast]; exact le_of_lt hM_pos
    refine ⟨hmean, hbrier, ?_, by linarith⟩
    rw [hbrier]
    exact div_nonneg hvar_nn (mul_pos hp0_pos hp1_pos).le

/-! ### Suite 5: Spatial-Smoothed Variance-Matched Field `F(i)` & Critical `alpha = 1` Annihilation (Erratum 4) -/

/-- **Suite 5 (`main.tex` lines 267-282)**:
    (1) Exact variance matching `Var(alpha * Sbar * sd(S)/sd(Sbar)) = alpha^2 * Var(S)` (exact
        matching at `alpha = 1`), total variance identity
        `Var(F_alpha) = (1 + alpha^2) Var(S) + 2 alpha (sd(S)/sd(Sbar)) Cov(S, Sbar)`, and sharp
        bounds `(1 - alpha)^2 Var(S) <= Var(F_alpha) <= (1 + alpha)^2 Var(S)`;
    (2) **Audit Finding 4a (Compact-Chain `diam <= 18 A` Singularity)**: whenever every pair lies
        within `R = 18 A`, `Sbar_R` is identically `chainMean S` so `sd(Sbar_R) = 0` even when
        `sd(S) > 0` (explicit 2-residue witness `![0, 1]` with `sd(S) = 1/2 > 0, sd(Sbar) = 0`);
    (3) **Audit Finding 4b (Uncentered `O(1/eps)` Blow-Up & Discontinuity as `sd(Sbar) -> 0+`)**:
        for `Sbar_eps = c0 + eps * u` (`eps > 0`, `sd(u) > 0`), the uncentered gate adds a
        constant shift `(c0 * sd(S)) / (eps * sd(u))` diverging as `1/eps` while keeping a fixed
        `O(sd(S))` fluctuation independent of `eps`;
    (4) **Audit Finding 4c (Critical `alpha = 1` Annihilation Dichotomy)**: for every `alpha != 1`
        (including logistic baseline `alpha = 0.5`), `sd(S) > 0 -> Var(F_alpha) > 0` (annihilation
        impossible); at deployed `alpha = 1` on the valid 3-residue Euclidean chain
        `coords3 = (0, 15, 30) A` (`R = 18 A` induces `pathNbr3`) with `rawScore3 = (0, 1, 0)`,
        we have `sd(S) > 0`, `sd(Sbar_18) > 0`, `sd(S)/sd(Sbar_18) = 6`, yet `F_1 = (3, 3, 3)` is
        **identically constant** (`Var(F_1) = 0`), with general slope `F_alpha(1) - F_alpha(0) =
        1 - alpha`;
    (5) Positive affine ranking equivariance of `F_alpha`, and **repaired centered spatial gate**
        preserving identical within-chain differences & variance matching with zero mean shift. -/
theorem solution_spatial_gate_variance_and_annihilation :
    (∀ {n : ℕ} [NeZero n] (α : ℝ) (S Sbar : Fin n → ℝ),
      0 ≤ α → 0 < chainSd Sbar →
      chainVar (fun i => α * Sbar i * (chainSd S / chainSd Sbar)) = α ^ 2 * chainVar S ∧
      chainVar (spatialGateRaw α S Sbar) =
        (1 + α ^ 2) * chainVar S + 2 * α * (chainSd S / chainSd Sbar) * chainCov S Sbar ∧
      (1 - α) ^ 2 * chainVar S ≤ chainVar (spatialGateRaw α S Sbar) ∧
      chainVar (spatialGateRaw α S Sbar) ≤ (1 + α) ^ 2 * chainVar S) ∧
    (∀ {n : ℕ} [NeZero n] (nbr : Fin n → Finset (Fin n)) (S : Fin n → ℝ),
      (∀ i, nbr i = Finset.univ) →
      (∀ i, spatialAvg nbr S i = chainMean S) ∧
      chainSd (spatialAvg nbr S) = 0) ∧
    (chainSd (![0, 1] : Fin 2 → ℝ) = (1 : ℝ) / 2 ∧
      chainSd (spatialAvg (fun _ : Fin 2 => Finset.univ) (![0, 1] : Fin 2 → ℝ)) = 0) ∧
    (∀ {n : ℕ} [NeZero n] (S u : Fin n → ℝ) (c0 eps : ℝ),
      0 < eps → 0 < chainSd u →
      ∀ i : Fin n,
        spatialGateRaw 1 S (fun j => c0 + eps * u j) i =
          S i + (c0 * chainSd S) / (eps * chainSd u) + u i * (chainSd S / chainSd u)) ∧
    (∀ {n : ℕ} [NeZero n] (α : ℝ) (S Sbar : Fin n → ℝ),
      0 ≤ α → α ≠ 1 → 0 < chainSd S → 0 < chainSd Sbar →
      0 < chainVar (spatialGateRaw α S Sbar)) ∧
    ((∀ i j : Fin 3, |coords3 i - coords3 j| ≤ 18 ↔ j ∈ pathNbr3 i) ∧
      chainVar rawScore3 = (2 : ℝ) / 9 ∧
      chainVar (spatialAvg pathNbr3 rawScore3) = (1 : ℝ) / 162 ∧
      chainSd rawScore3 / chainSd (spatialAvg pathNbr3 rawScore3) = 6 ∧
      (∀ i : Fin 3, spatialGateSafe 1 rawScore3 (spatialAvg pathNbr3 rawScore3) i = 3) ∧
      chainVar (spatialGateSafe 1 rawScore3 (spatialAvg pathNbr3 rawScore3)) = 0 ∧
      (∀ α : ℝ,
        spatialGateSafe α rawScore3 (spatialAvg pathNbr3 rawScore3) ⟨1, by omega⟩ -
          spatialGateSafe α rawScore3 (spatialAvg pathNbr3 rawScore3) ⟨0, by omega⟩ = 1 - α ∧
        spatialGateSafe α rawScore3 (spatialAvg pathNbr3 rawScore3) ⟨1, by omega⟩ -
          spatialGateSafe α rawScore3 (spatialAvg pathNbr3 rawScore3) ⟨2, by omega⟩ = 1 - α)) ∧
    (∀ {n : ℕ} [NeZero n] (α a c : ℝ) (S Sbar : Fin n → ℝ),
      0 < a → 0 < chainSd Sbar →
      ∀ i : Fin n,
        spatialGateRaw α (fun j => a * S j + c) (fun j => a * Sbar j + c) i =
          a * spatialGateRaw α S Sbar i + c * (1 + α * (chainSd S / chainSd Sbar))) ∧
    (∀ {n : ℕ} [NeZero n] (α : ℝ) (S Sbar : Fin n → ℝ),
      (∀ i j : Fin n,
        spatialGateCentered α S Sbar i - spatialGateCentered α S Sbar j =
          spatialGateSafe α S Sbar i - spatialGateSafe α S Sbar j) ∧
      chainMean (spatialGateCentered α S Sbar) = chainMean S ∧
      chainVar (spatialGateCentered α S Sbar) = chainVar (spatialGateSafe α S Sbar)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n _ α S Sbar hα hSbar_pos
    set r : ℝ := α * (chainSd S / chainSd Sbar)
    have hSbar_ne : chainSd Sbar ≠ 0 := ne_of_gt hSbar_pos
    have hSbar_sq : chainSd Sbar ^ 2 = chainVar Sbar := chainSd_sq Sbar
    have hS_sq : chainSd S ^ 2 = chainVar S := chainSd_sq S
    have hr2 : r ^ 2 * chainVar Sbar = α ^ 2 * chainVar S := by
      dsimp [r]
      rw [← hSbar_sq, ← hS_sq]
      field_simp [hSbar_ne]
    have hG_var : chainVar (fun i => α * Sbar i * (chainSd S / chainSd Sbar)) = α ^ 2 * chainVar S := by
      have hrew : (fun i => α * Sbar i * (chainSd S / chainSd Sbar)) = (fun i => r * Sbar i + 0) := by
        ext i; dsimp [r]; ring
      rw [hrew]
      unfold chainVar
      rw [finsetCenteredVar_affine Finset.univ Sbar r 0 Finset.univ_nonempty]
      exact hr2
    have hF_var :
        chainVar (spatialGateRaw α S Sbar) =
          (1 + α ^ 2) * chainVar S + 2 * α * (chainSd S / chainSd Sbar) * chainCov S Sbar := by
      have hrew : spatialGateRaw α S Sbar = fun i => S i + r * Sbar i := by
        ext i; unfold spatialGateRaw; dsimp [r]; ring
      rw [hrew, chainVar_add_smul S Sbar r, hr2]
      dsimp [r]
      ring
    have hcs := chainCov_sq_le S Sbar
    have hcov_abs : |chainCov S Sbar| ≤ chainSd S * chainSd Sbar := by
      have hprod : chainVar S * chainVar Sbar = (chainSd S * chainSd Sbar) ^ 2 := by
        rw [mul_pow, hS_sq, hSbar_sq]
      rw [hprod] at hcs
      exact abs_le_of_sq_le_sq hcs (mul_nonneg (chainSd_nonneg S) (le_of_lt hSbar_pos))
    have hcov_lo : -(chainSd S * chainSd Sbar) ≤ chainCov S Sbar := (abs_le.mp hcov_abs).1
    have hcov_hi : chainCov S Sbar ≤ chainSd S * chainSd Sbar := (abs_le.mp hcov_abs).2
    have hrat_nn : 0 ≤ 2 * α * (chainSd S / chainSd Sbar) :=
      mul_nonneg (by linarith) (div_nonneg (chainSd_nonneg S) (le_of_lt hSbar_pos))
    have hterm_lo :
        -(2 * α * chainVar S) ≤ 2 * α * (chainSd S / chainSd Sbar) * chainCov S Sbar := by
      calc
        -(2 * α * chainVar S)
            = 2 * α * (chainSd S / chainSd Sbar) * (-(chainSd S * chainSd Sbar)) := by
                rw [← hS_sq]; field_simp [hSbar_ne]
        _ ≤ 2 * α * (chainSd S / chainSd Sbar) * chainCov S Sbar :=
              mul_le_mul_of_nonneg_left hcov_lo hrat_nn
    have hterm_hi :
        2 * α * (chainSd S / chainSd Sbar) * chainCov S Sbar ≤ 2 * α * chainVar S := by
      calc
        2 * α * (chainSd S / chainSd Sbar) * chainCov S Sbar
            ≤ 2 * α * (chainSd S / chainSd Sbar) * (chainSd S * chainSd Sbar) :=
              mul_le_mul_of_nonneg_left hcov_hi hrat_nn
        _ = 2 * α * chainVar S := by
              rw [← hS_sq]; field_simp [hSbar_ne]
    refine ⟨hG_var, hF_var, ?_, ?_⟩ <;> nlinarith
  · intro n _ nbr S huniv
    have havg : ∀ i, spatialAvg nbr S i = chainMean S := by
      intro i
      unfold spatialAvg chainMean
      rw [huniv i]
    refine ⟨havg, ?_⟩
    unfold chainSd
    rw [finsetSd_eq_zero_iff Finset.univ _ Finset.univ_nonempty]
    intro j _
    rw [havg j]
    unfold finsetMean
    simp_rw [havg]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hne : ((Finset.univ : Finset (Fin n)).card : ℝ) ≠ 0 := by
      simp [NeZero.ne n]
    field_simp [hne]
  · refine ⟨?_, ?_⟩
    · have hmean : chainMean (![0, 1] : Fin 2 → ℝ) = (1 : ℝ) / 2 := by
        unfold chainMean finsetMean
        rw [Fin.sum_univ_two]
        norm_num
      have hvar : chainVar (![0, 1] : Fin 2 → ℝ) = (1 : ℝ) / 4 := by
        unfold chainVar finsetCenteredVar
        rw [show finsetMean Finset.univ (![0, 1] : Fin 2 → ℝ) = (1 : ℝ) / 2 from hmean]
        unfold finsetMean
        rw [Fin.sum_univ_two]
        norm_num
      have hsq : chainSd (![0, 1] : Fin 2 → ℝ) ^ 2 = ((1 : ℝ) / 2) ^ 2 := by
        rw [chainSd_sq, hvar]
        norm_num
      nlinarith [chainSd_nonneg (![0, 1] : Fin 2 → ℝ)]
    · unfold chainSd
      rw [finsetSd_eq_zero_iff Finset.univ _ Finset.univ_nonempty]
      intro j _
      unfold spatialAvg finsetMean
      rw [Fin.sum_univ_two]
      norm_num
  · intro n _ S u c0 eps heps hu i
    have hsd : chainSd (fun j => c0 + eps * u j) = eps * chainSd u := by
      have hrew : (fun j => c0 + eps * u j) = (fun j => eps * u j + c0) := by ext j; ring
      rw [hrew]
      exact finsetSd_affine Finset.univ u (le_of_lt heps) c0 Finset.univ_nonempty
    unfold spatialGateRaw
    rw [hsd]
    have heps_ne : eps ≠ 0 := ne_of_gt heps
    have hu_ne : chainSd u ≠ 0 := ne_of_gt hu
    field_simp [heps_ne, hu_ne]
    ring
  · intro n _ α S Sbar hα hα1 hS_pos hSbar_pos
    have hSbar_ne : chainSd Sbar ≠ 0 := ne_of_gt hSbar_pos
    have hSbar_sq : chainSd Sbar ^ 2 = chainVar Sbar := chainSd_sq Sbar
    have hS_sq : chainSd S ^ 2 = chainVar S := chainSd_sq S
    have hvarS_pos : 0 < chainVar S := by
      rw [← hS_sq]
      exact sq_pos_of_pos hS_pos
    set r : ℝ := α * (chainSd S / chainSd Sbar)
    have hr2 : r ^ 2 * chainVar Sbar = α ^ 2 * chainVar S := by
      dsimp [r]; rw [← hSbar_sq, ← hS_sq]; field_simp [hSbar_ne]
    have hF_var :
        chainVar (spatialGateRaw α S Sbar) =
          (1 + α ^ 2) * chainVar S + 2 * α * (chainSd S / chainSd Sbar) * chainCov S Sbar := by
      have hrew : spatialGateRaw α S Sbar = fun i => S i + r * Sbar i := by
        ext i; unfold spatialGateRaw; dsimp [r]; ring
      rw [hrew, chainVar_add_smul S Sbar r, hr2]
      dsimp [r]
      ring
    have hcs := chainCov_sq_le S Sbar
    have hcov_abs : |chainCov S Sbar| ≤ chainSd S * chainSd Sbar := by
      have hprod : chainVar S * chainVar Sbar = (chainSd S * chainSd Sbar) ^ 2 := by
        rw [mul_pow, hS_sq, hSbar_sq]
      rw [hprod] at hcs
      exact abs_le_of_sq_le_sq hcs (mul_nonneg (le_of_lt hS_pos) (le_of_lt hSbar_pos))
    have hcov_lo : -(chainSd S * chainSd Sbar) ≤ chainCov S Sbar := (abs_le.mp hcov_abs).1
    have hrat_nn : 0 ≤ 2 * α * (chainSd S / chainSd Sbar) :=
      mul_nonneg (by linarith) (div_nonneg (le_of_lt hS_pos) (le_of_lt hSbar_pos))
    have hterm_lo :
        -(2 * α * chainVar S) ≤ 2 * α * (chainSd S / chainSd Sbar) * chainCov S Sbar := by
      calc
        -(2 * α * chainVar S)
            = 2 * α * (chainSd S / chainSd Sbar) * (-(chainSd S * chainSd Sbar)) := by
                rw [← hS_sq]; field_simp [hSbar_ne]
        _ ≤ 2 * α * (chainSd S / chainSd Sbar) * chainCov S Sbar :=
              mul_le_mul_of_nonneg_left hcov_lo hrat_nn
    have hsq_pos : 0 < (1 - α) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hα1))
    nlinarith
  · have hSbar_vals :
        spatialAvg pathNbr3 rawScore3 0 = (1 : ℝ) / 2 ∧
        spatialAvg pathNbr3 rawScore3 1 = (1 : ℝ) / 3 ∧
        spatialAvg pathNbr3 rawScore3 2 = (1 : ℝ) / 2 := by
      refine ⟨?_, ?_, ?_⟩
      · unfold spatialAvg finsetMean pathNbr3; simp [rawScore3]
      · unfold spatialAvg finsetMean pathNbr3; simp [rawScore3]
      · unfold spatialAvg finsetMean pathNbr3; simp [rawScore3]
    have hvarS : chainVar rawScore3 = (2 : ℝ) / 9 := by
      have hm : chainMean rawScore3 = (1 : ℝ) / 3 := by
        unfold chainMean finsetMean; rw [Fin.sum_univ_three]; simp [rawScore3]
      unfold chainVar finsetCenteredVar
      rw [show finsetMean Finset.univ rawScore3 = (1 : ℝ) / 3 from hm]
      unfold finsetMean; rw [Fin.sum_univ_three]; simp [rawScore3]; norm_num
    have hvarSbar : chainVar (spatialAvg pathNbr3 rawScore3) = (1 : ℝ) / 162 := by
      have hm : chainMean (spatialAvg pathNbr3 rawScore3) = (4 : ℝ) / 9 := by
        unfold chainMean finsetMean; rw [Fin.sum_univ_three]
        rw [hSbar_vals.1, hSbar_vals.2.1, hSbar_vals.2.2]; norm_num
      unfold chainVar finsetCenteredVar
      rw [show finsetMean Finset.univ (spatialAvg pathNbr3 rawScore3) = (4 : ℝ) / 9 from hm]
      unfold finsetMean; rw [Fin.sum_univ_three]
      rw [hSbar_vals.1, hSbar_vals.2.1, hSbar_vals.2.2]; norm_num
    have hsdS_pos : 0 < chainSd rawScore3 := by
      have hsq : chainSd rawScore3 ^ 2 = (2 : ℝ) / 9 := by rw [chainSd_sq, hvarS]
      nlinarith [chainSd_nonneg rawScore3]
    have hsdSbar_pos : 0 < chainSd (spatialAvg pathNbr3 rawScore3) := by
      have hsq : chainSd (spatialAvg pathNbr3 rawScore3) ^ 2 = (1 : ℝ) / 162 := by
        rw [chainSd_sq, hvarSbar]
      nlinarith [chainSd_nonneg (spatialAvg pathNbr3 rawScore3)]
    have hratio : chainSd rawScore3 / chainSd (spatialAvg pathNbr3 rawScore3) = 6 := by
      have hsq : (chainSd rawScore3 / chainSd (spatialAvg pathNbr3 rawScore3)) ^ 2 = 36 := by
        rw [div_pow, chainSd_sq, chainSd_sq, hvarS, hvarSbar]
        norm_num
      have hnn : 0 ≤ chainSd rawScore3 / chainSd (spatialAvg pathNbr3 rawScore3) :=
        div_nonneg (le_of_lt hsdS_pos) (le_of_lt hsdSbar_pos)
      nlinarith
    have hF1 : ∀ i : Fin 3,
        spatialGateSafe 1 rawScore3 (spatialAvg pathNbr3 rawScore3) i = 3 := by
      intro i
      unfold spatialGateSafe spatialGateRaw
      simp only [if_neg (ne_of_gt hsdSbar_pos), hratio]
      fin_cases i
      · change rawScore3 0 + 1 * spatialAvg pathNbr3 rawScore3 0 * 6 = 3
        rw [hSbar_vals.1]; simp [rawScore3]; norm_num
      · change rawScore3 1 + 1 * spatialAvg pathNbr3 rawScore3 1 * 6 = 3
        rw [hSbar_vals.2.1]; simp [rawScore3]; norm_num
      · change rawScore3 2 + 1 * spatialAvg pathNbr3 rawScore3 2 * 6 = 3
        rw [hSbar_vals.2.2]; simp [rawScore3]; norm_num
    refine ⟨?_, hvarS, hvarSbar, hratio, hF1, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [coords3, pathNbr3] <;> norm_num
    · have hsd0 : chainSd (spatialGateSafe 1 rawScore3 (spatialAvg pathNbr3 rawScore3)) = 0 := by
        unfold chainSd
        rw [finsetSd_eq_zero_iff Finset.univ _ Finset.univ_nonempty]
        intro j _
        rw [hF1 j]
        unfold finsetMean
        simp_rw [hF1]
        norm_num
      rw [← chainSd_sq, hsd0]
      norm_num
    · intro α
      unfold spatialGateSafe spatialGateRaw
      simp only [if_neg (ne_of_gt hsdSbar_pos), hratio]
      refine ⟨?_, ?_⟩
      · change (rawScore3 1 + α * spatialAvg pathNbr3 rawScore3 1 * 6) -
            (rawScore3 0 + α * spatialAvg pathNbr3 rawScore3 0 * 6) = 1 - α
        rw [hSbar_vals.1, hSbar_vals.2.1]; simp [rawScore3]; ring
      · change (rawScore3 1 + α * spatialAvg pathNbr3 rawScore3 1 * 6) -
            (rawScore3 2 + α * spatialAvg pathNbr3 rawScore3 2 * 6) = 1 - α
        rw [hSbar_vals.2.1, hSbar_vals.2.2]; simp [rawScore3]; ring
  · intro n _ α a c S Sbar ha hSbar_pos i
    have hsdS : chainSd (fun j => a * S j + c) = a * chainSd S :=
      finsetSd_affine Finset.univ S (le_of_lt ha) c Finset.univ_nonempty
    have hsdSbar : chainSd (fun j => a * Sbar j + c) = a * chainSd Sbar :=
      finsetSd_affine Finset.univ Sbar (le_of_lt ha) c Finset.univ_nonempty
    unfold spatialGateRaw
    rw [hsdS, hsdSbar]
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hSbar_ne : chainSd Sbar ≠ 0 := ne_of_gt hSbar_pos
    field_simp [ha_ne, hSbar_ne]
    ring
  · intro n _ α S Sbar
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      unfold spatialGateCentered spatialGateSafe spatialGateRaw
      split_ifs <;> ring
    · unfold spatialGateCentered
      split_ifs with h0
      · rfl
      · set r : ℝ := α * (chainSd S / chainSd Sbar)
        have hrew :
            (fun i => S i + α * (Sbar i - chainMean Sbar) * (chainSd S / chainSd Sbar)) =
              (fun i => S i + r * (Sbar i - chainMean Sbar)) := by
          ext i; dsimp [r]; ring
        rw [hrew]
        change (∑ i : Fin n, (S i + r * (Sbar i - chainMean Sbar))) /
            ((Finset.univ : Finset (Fin n)).card : ℝ) = chainMean S
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul]
        have hne : ((Finset.univ : Finset (Fin n)).card : ℝ) ≠ 0 := by simp [NeZero.ne n]
        have hsum_zero :
            (∑ i : Fin n, Sbar i) - ((Finset.univ : Finset (Fin n)).card : ℝ) * chainMean Sbar = 0 := by
          unfold chainMean finsetMean
          field_simp [hne]
          ring
        rw [hsum_zero, mul_zero, add_zero]
        rfl
    · unfold spatialGateCentered spatialGateSafe
      split_ifs with h0
      · rfl
      · set shift : ℝ := -(α * chainMean Sbar * (chainSd S / chainSd Sbar))
        have hrew :
            (fun i => S i + α * (Sbar i - chainMean Sbar) * (chainSd S / chainSd Sbar)) =
              (fun i => 1 * spatialGateRaw α S Sbar i + shift) := by
          ext i; unfold spatialGateRaw; dsimp [shift]; ring
        rw [hrew]
        unfold chainVar
        rw [finsetCenteredVar_affine Finset.univ (spatialGateRaw α S Sbar) 1 shift Finset.univ_nonempty]
        ring

/-! ### Suite 6: Regularized Fisher LDA Ridge System, Universal Condition Bound & Quantization -/

/-- **Suite 6 (`main.tex` lines 283-298)**:
    (1) Pooled within-class covariance `Sigma = S_W / max(N - 2, 1)` is symmetric PSD with
        nonnegative trace, and satisfies the exact Popoviciu variance bound
        `Sigma_kk <= N / (4 * max(N - 2, 1))` for `[0, 1]`-valued table outputs;
    (2) For any symmetric PSD `Sigma` (`K >= 1`, `lam > 0`, `eps > 0`), `A_gamma = Sigma + gamma*I`
        is strictly positive-definite (`v^T A_gamma v >= gamma ||v||^2 > 0`), uniquely invertible
        (`A_gamma.mulVec` injective), and satisfies the **universal data-independent spectral
        condition bound** `(tr(Sigma) + gamma) / gamma < 1 + K / lam` (with Rayleigh enclosure
        `gamma ||v||^2 <= v^T A_gamma v <= (tr(Sigma) + gamma) ||v||^2`);
    (3) Unique variational global minimizer optimality of `w*` (`A_gamma w* = Delta`), exact
        regularized Fisher-Rayleigh optimality `(Delta^T w)^2 <= (Delta^T w*)(w^T A_gamma w)`,
        and strict positive discriminant separation `Delta != 0 -> Delta^T w* > 0`;
    (4) Explicit 2x2 correlated suppressor witness (`sigmaSuppressor`, `deltaSuppressor = (2, 1)^T`)
        proving `w_1 > 0` and `w_2 < 0` despite strictly positive class-mean differences;
    (5) Exact integer quantization bounds (`|m_k| <= M`, `|m_k - what_k| <= 1/2`, zero-pruning
        threshold `|w_k| < wMax / (2*M) -> m_k = 0`, `||m - what||_2^2 <= K/4`) and exact angular
        alignment lower bound `cos^2(m, w) >= 1 - K / (4 ||what||_2^2)`. -/
theorem solution_ridge_fisher_lda_and_quantization :
    (∀ {K N0 N1 : ℕ} (z0 : Fin N0 → Fin K → ℝ) (z1 : Fin N1 → Fin K → ℝ)
      (μ0 μ1 : Fin K → ℝ),
      let Smat := pooledCov z0 z1 μ0 μ1
      Smat.transpose = Smat ∧
      (∀ v : Fin K → ℝ, 0 ≤ quadForm Smat v) ∧
      0 ≤ Matrix.trace Smat) ∧
    (∀ {K N0 N1 : ℕ} (z0 : Fin N0 → Fin K → ℝ) (z1 : Fin N1 → Fin K → ℝ)
      (μ0 μ1 : Fin K → ℝ),
      (∀ i k, 0 ≤ z0 i k ∧ z0 i k ≤ 1) →
      (∀ i k, 0 ≤ z1 i k ∧ z1 i k ≤ 1) →
      (∀ k, ∑ i : Fin N0, (z0 i k - μ0 k) ^ 2 ≤ ∑ i : Fin N0, (z0 i k - (1 : ℝ) / 2) ^ 2) →
      (∀ k, ∑ i : Fin N1, (z1 i k - μ1 k) ^ 2 ≤ ∑ i : Fin N1, (z1 i k - (1 : ℝ) / 2) ^ 2) →
      ∀ k : Fin K,
        pooledCov z0 z1 μ0 μ1 k k ≤
          ((N0 + N1 : ℝ) / (4 * ((max (N0 + N1 - 2) 1 : ℕ) : ℝ)))) ∧
    (∀ {K : ℕ}, 1 ≤ K → ∀ (Smat : Matrix (Fin K) (Fin K) ℝ) (lam eps : ℝ),
      Smat.transpose = Smat →
      (∀ v : Fin K → ℝ, 0 ≤ quadForm Smat v) →
      0 < lam → 0 < eps →
      let γ := ridgeParam K lam eps (Matrix.trace Smat)
      let A := ridgeMatrix Smat γ
      eps ≤ γ ∧
      0 < γ ∧
      (∀ v : Fin K → ℝ, γ * dotProduct v v ≤ quadForm A v ∧
        quadForm A v ≤ (Matrix.trace Smat + γ) * dotProduct v v) ∧
      (∀ v : Fin K → ℝ, v ≠ 0 → 0 < quadForm A v) ∧
      Function.Injective A.mulVec ∧
      (Matrix.trace Smat + γ) / γ < 1 + (K : ℝ) / lam) ∧
    (∀ {K : ℕ} (Smat : Matrix (Fin K) (Fin K) ℝ) (γ : ℝ) (Δ wStar : Fin K → ℝ),
      Smat.transpose = Smat →
      (∀ v : Fin K → ℝ, 0 ≤ quadForm Smat v) →
      0 < γ →
      (ridgeMatrix Smat γ).mulVec wStar = Δ →
      (∀ w : Fin K → ℝ,
        ridgeObjective (ridgeMatrix Smat γ) Δ w - ridgeObjective (ridgeMatrix Smat γ) Δ wStar =
          (1 / 2 : ℝ) * quadForm (ridgeMatrix Smat γ) (w - wStar) ∧
        (γ / 2) * dotProduct (w - wStar) (w - wStar) ≤
          ridgeObjective (ridgeMatrix Smat γ) Δ w - ridgeObjective (ridgeMatrix Smat γ) Δ wStar) ∧
      (∀ w : Fin K → ℝ,
        (dotProduct Δ w) ^ 2 ≤ dotProduct Δ wStar * quadForm (ridgeMatrix Smat γ) w) ∧
      (Δ ≠ 0 → 0 < dotProduct Δ wStar)) ∧
    (sigmaSuppressor.transpose = sigmaSuppressor ∧
      (∀ v : Fin 2 → ℝ, 0 ≤ quadForm sigmaSuppressor v) ∧
      Matrix.trace sigmaSuppressor = 2 ∧
      ∃ w : Fin 2 → ℝ,
        (ridgeMatrix sigmaSuppressor (ridgeParam 2 ((3 : ℝ) / 100) ((1 : ℝ) / 10 ^ 12) 2)).mulVec w =
          deltaSuppressor ∧
        0 < w 0 ∧ w 1 < 0) ∧
    (∀ {K : ℕ} (M : ℕ) (wMax : ℝ) (w : Fin K → ℝ),
      1 ≤ M → 0 < wMax → (∀ k, |w k| ≤ wMax) →
      let what : Fin K → ℝ := fun k => (M : ℝ) * w k / wMax
      let m : Fin K → ℝ := fun k => (quantizeWeight M wMax (w k) : ℝ)
      (∀ k, |m k - what k| ≤ (1 : ℝ) / 2 ∧ |m k| ≤ (M : ℝ)) ∧
      (∀ k, |w k| < wMax / (2 * (M : ℝ)) → quantizeWeight M wMax (w k) = 0) ∧
      dotProduct (m - what) (m - what) ≤ (K : ℝ) / 4 ∧
      ((K : ℝ) / 4 < dotProduct what what →
        0 < dotProduct m what ∧
        (1 - (K : ℝ) / (4 * dotProduct what what)) * (dotProduct m m * dotProduct what what) ≤
          (dotProduct m what) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K N0 N1 z0 z1 μ0 μ1
    dsimp only
    have hden_pos : (0 : ℝ) < ((max (N0 + N1 - 2) 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hscale_nn : (0 : ℝ) ≤ (1 : ℝ) / ((max (N0 + N1 - 2) 1 : ℕ) : ℝ) :=
      div_nonneg zero_le_one (le_of_lt hden_pos)
    have hsym : (pooledCov z0 z1 μ0 μ1).transpose = pooledCov z0 z1 μ0 μ1 := by
      ext a b
      unfold pooledCov withinScatter
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      congr 1
      congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
    have hpsd : ∀ v : Fin K → ℝ, 0 ≤ quadForm (pooledCov z0 z1 μ0 μ1) v := by
      intro v
      unfold quadForm pooledCov withinScatter
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have hquad_eq :
          ∑ a : Fin K, v a *
              ∑ b : Fin K,
                (((1 : ℝ) / ((max (N0 + N1 - 2) 1 : ℕ) : ℝ)) *
                  ((∑ i : Fin N0, (z0 i a - μ0 a) * (z0 i b - μ0 b)) +
                    (∑ i : Fin N1, (z1 i a - μ1 a) * (z1 i b - μ1 b)))) * v b =
          ((1 : ℝ) / ((max (N0 + N1 - 2) 1 : ℕ) : ℝ)) *
            ((∑ i : Fin N0, (∑ a : Fin K, v a * (z0 i a - μ0 a)) ^ 2) +
              (∑ i : Fin N1, (∑ a : Fin K, v a * (z1 i a - μ1 a)) ^ 2)) := by
        have h0 :
            ∑ i : Fin N0, (∑ a : Fin K, v a * (z0 i a - μ0 a)) ^ 2 =
              ∑ a : Fin K, ∑ b : Fin K, v a * (∑ i : Fin N0, (z0 i a - μ0 a) * (z0 i b - μ0 b)) * v b := by
          simp_rw [sq, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        have h1 :
            ∑ i : Fin N1, (∑ a : Fin K, v a * (z1 i a - μ1 a)) ^ 2 =
              ∑ a : Fin K, ∑ b : Fin K, v a * (∑ i : Fin N1, (z1 i a - μ1 a) * (z1 i b - μ1 b)) * v b := by
          simp_rw [sq, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [h0, h1, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      rw [hquad_eq]
      exact mul_nonneg hscale_nn
        (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
          (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    have htr : 0 ≤ Matrix.trace (pooledCov z0 z1 μ0 μ1) := by
      rw [Matrix.trace]
      apply Finset.sum_nonneg
      intro k _
      have h := hpsd (Pi.single k 1)
      unfold quadForm at h
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply, Matrix.diag_apply] using h
    exact ⟨hsym, hpsd, htr⟩
  · intro K N0 N1 z0 z1 μ0 μ1 hz0 hz1 hμ0 hμ1 k
    have hden_pos : (0 : ℝ) < ((max (N0 + N1 - 2) 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h0_le : ∑ i : Fin N0, (z0 i k - (1 : ℝ) / 2) ^ 2 ≤ (N0 : ℝ) / 4 := by
      calc
        ∑ i : Fin N0, (z0 i k - (1 : ℝ) / 2) ^ 2
            ≤ ∑ _i : Fin N0, (1 : ℝ) / 4 := by
              apply Finset.sum_le_sum
              intro i _
              obtain ⟨a0, a1⟩ := hz0 i k
              nlinarith
        _ = (N0 : ℝ) / 4 := by simp [div_eq_mul_inv]
    have h1_le : ∑ i : Fin N1, (z1 i k - (1 : ℝ) / 2) ^ 2 ≤ (N1 : ℝ) / 4 := by
      calc
        ∑ i : Fin N1, (z1 i k - (1 : ℝ) / 2) ^ 2
            ≤ ∑ _i : Fin N1, (1 : ℝ) / 4 := by
              apply Finset.sum_le_sum
              intro i _
              obtain ⟨a0, a1⟩ := hz1 i k
              nlinarith
        _ = (N1 : ℝ) / 4 := by simp [div_eq_mul_inv]
    unfold pooledCov withinScatter
    simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hsq0 : ∑ i : Fin N0, (z0 i k - μ0 k) * (z0 i k - μ0 k) =
        ∑ i : Fin N0, (z0 i k - μ0 k) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; ring
    have hsq1 : ∑ i : Fin N1, (z1 i k - μ1 k) * (z1 i k - μ1 k) =
        ∑ i : Fin N1, (z1 i k - μ1 k) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsq0, hsq1]
    have hsum : (∑ i : Fin N0, (z0 i k - μ0 k) ^ 2) + (∑ i : Fin N1, (z1 i k - μ1 k) ^ 2) ≤
        ((N0 : ℝ) + (N1 : ℝ)) / 4 := by
      linarith [hμ0 k, hμ1 k]
    calc
      (1 : ℝ) / ((max (N0 + N1 - 2) 1 : ℕ) : ℝ) *
          ((∑ i : Fin N0, (z0 i k - μ0 k) ^ 2) + (∑ i : Fin N1, (z1 i k - μ1 k) ^ 2))
          ≤ (1 : ℝ) / ((max (N0 + N1 - 2) 1 : ℕ) : ℝ) * (((N0 : ℝ) + (N1 : ℝ)) / 4) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (le_of_lt hden_pos))
      _ = ((N0 + N1 : ℝ) / (4 * ((max (N0 + N1 - 2) 1 : ℕ) : ℝ))) := by ring
  · intro K hK Smat lam eps hsym hpsd hlam heps
    dsimp only
    have htr_nn : 0 ≤ Matrix.trace Smat := by
      rw [Matrix.trace]
      apply Finset.sum_nonneg
      intro k _
      have h := hpsd (Pi.single k 1)
      unfold quadForm at h
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply, Matrix.diag_apply] using h
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hγ_ge : eps ≤ ridgeParam K lam eps (Matrix.trace Smat) := by
      unfold ridgeParam
      have : 0 ≤ lam * (Matrix.trace Smat / (K : ℝ)) :=
        mul_nonneg (le_of_lt hlam) (div_nonneg htr_nn (le_of_lt hK_pos))
      linarith
    have hγ_pos : 0 < ridgeParam K lam eps (Matrix.trace Smat) := lt_of_lt_of_le heps hγ_ge
    have hquad_A :
        ∀ v : Fin K → ℝ,
          quadForm (ridgeMatrix Smat (ridgeParam K lam eps (Matrix.trace Smat))) v =
            quadForm Smat v + ridgeParam K lam eps (Matrix.trace Smat) * dotProduct v v := by
      intro v
      unfold quadForm ridgeMatrix
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    have hray :
        ∀ v : Fin K → ℝ,
          ridgeParam K lam eps (Matrix.trace Smat) * dotProduct v v ≤
            quadForm (ridgeMatrix Smat (ridgeParam K lam eps (Matrix.trace Smat))) v ∧
          quadForm (ridgeMatrix Smat (ridgeParam K lam eps (Matrix.trace Smat))) v ≤
            (Matrix.trace Smat + ridgeParam K lam eps (Matrix.trace Smat)) * dotProduct v v := by
      intro v
      rw [hquad_A v]
      have h1 := hpsd v
      have h2 := psd_quadForm_le_trace_mul_normSq Smat hsym hpsd v
      exact ⟨by linarith, by linarith⟩
    have hpd :
        ∀ v : Fin K → ℝ, v ≠ 0 →
          0 < quadForm (ridgeMatrix Smat (ridgeParam K lam eps (Matrix.trace Smat))) v := by
      intro v hv
      have hvv_pos : 0 < dotProduct v v := by
        have hne : ∃ k : Fin K, v k ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hv (funext hall)
        obtain ⟨k, hk⟩ := hne
        unfold dotProduct
        have hterm : 0 < v k * v k := mul_self_pos.mpr hk
        have hle : v k * v k ≤ ∑ i : Fin K, v i * v i :=
          Finset.single_le_sum (f := fun i => v i * v i)
            (fun i _ => mul_self_nonneg (v i)) (Finset.mem_univ k)
        linarith
      have hlo := (hray v).1
      nlinarith
    have hinj : Function.Injective (ridgeMatrix Smat (ridgeParam K lam eps (Matrix.trace Smat))).mulVec := by
      intro v1 v2 heq
      by_contra hne
      have hdiff_ne : v1 - v2 ≠ 0 := sub_ne_zero.mpr hne
      have hpos := hpd (v1 - v2) hdiff_ne
      have hzero : (ridgeMatrix Smat (ridgeParam K lam eps (Matrix.trace Smat))).mulVec (v1 - v2) = 0 := by
        rw [Matrix.mulVec_sub, heq, sub_self]
      unfold quadForm at hpos
      rw [hzero, dotProduct_zero] at hpos
      exact lt_irrefl 0 hpos
    have hcond :
        (Matrix.trace Smat + ridgeParam K lam eps (Matrix.trace Smat)) /
            ridgeParam K lam eps (Matrix.trace Smat) <
          1 + (K : ℝ) / lam := by
      rw [add_div, div_self (ne_of_gt hγ_pos)]
      have hlt : Matrix.trace Smat / ridgeParam K lam eps (Matrix.trace Smat) < (K : ℝ) / lam := by
        rw [div_lt_div_iff₀ hγ_pos hlam]
        unfold ridgeParam
        have hcalc : (K : ℝ) * (lam * (Matrix.trace Smat / (K : ℝ)) + eps) =
            Matrix.trace Smat * lam + (K : ℝ) * eps := by
          field_simp [ne_of_gt hK_pos]
        rw [hcalc]
        nlinarith
      linarith
    exact ⟨hγ_ge, hγ_pos, hray, hpd, hinj, hcond⟩
  · intro K Smat γ Δ wStar hsym hpsd hγ hsol
    set A := ridgeMatrix Smat γ
    have hAsym : A.transpose = A := by
      ext a b
      unfold A ridgeMatrix
      simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, eq_comm]
      have := congrArg (fun M : Matrix (Fin K) (Fin K) ℝ => M a b) hsym
      simp only [Matrix.transpose_apply] at this
      rw [this]
    have hbilin_sym : ∀ u v : Fin K → ℝ, dotProduct u (A.mulVec v) = dotProduct v (A.mulVec u) := by
      intro u v
      calc
        dotProduct u (A.mulVec v) = dotProduct (A.vecMul u) v := by
          rw [Matrix.dotProduct_mulVec]
        _ = dotProduct (A.transpose.mulVec u) v := by
          rw [Matrix.mulVec_transpose]
        _ = dotProduct (A.mulVec u) v := by rw [hAsym]
        _ = dotProduct v (A.mulVec u) := dotProduct_comm _ _
    have hA_ge : ∀ v : Fin K → ℝ, γ * dotProduct v v ≤ quadForm A v := by
      intro v
      have hp := hpsd v
      unfold quadForm at hp ⊢
      unfold A ridgeMatrix
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      linarith
    have hA_nn : ∀ v : Fin K → ℝ, 0 ≤ quadForm A v := by
      intro v
      have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
      linarith [hA_ge v, mul_nonneg (le_of_lt hγ) hvv]
    refine ⟨?_, ?_, ?_⟩
    · intro w
      have hJ :
          ridgeObjective A Δ w - ridgeObjective A Δ wStar = (1 / 2 : ℝ) * quadForm A (w - wStar) := by
        unfold ridgeObjective quadForm
        rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, ← hsol,
          dotProduct_comm (A.mulVec wStar) w, dotProduct_comm (A.mulVec wStar) wStar,
          hbilin_sym w wStar]
        ring
      refine ⟨hJ, ?_⟩
      rw [hJ]
      have := hA_ge (w - wStar)
      linarith
    · intro w
      have hpoly : ∀ t : ℝ, 0 ≤ quadForm A wStar + 2 * t * dotProduct Δ w + t ^ 2 * quadForm A w := by
        intro t
        have h := hA_nn (wStar + t • w)
        unfold quadForm at h ⊢
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, hbilin_sym wStar w, hsol,
          dotProduct_comm w Δ] at h
        have hdw : dotProduct wStar Δ = dotProduct wStar (A.mulVec wStar) := by rw [hsol]
        rw [hdw] at h
        nlinarith
      have hdwStar : dotProduct Δ wStar = quadForm A wStar := by
        unfold quadForm
        rw [← hsol, dotProduct_comm]
      rw [hdwStar]
      by_cases hAw : quadForm A w = 0
      · have hlin : ∀ t : ℝ, 0 ≤ quadForm A wStar + 2 * t * dotProduct Δ w := by
          intro t
          have := hpoly t
          rw [hAw, mul_zero, add_zero] at this
          exact this
        have hdw0 : dotProduct Δ w = 0 := by
          by_contra hne
          have hval := hlin (-(quadForm A wStar + 1) / (2 * dotProduct Δ w))
          have hcalc :
              quadForm A wStar + 2 * (-(quadForm A wStar + 1) / (2 * dotProduct Δ w)) * dotProduct Δ w = -1 := by
            field_simp [hne]
            ring
          linarith
        rw [hdw0, hAw]
        norm_num
      · have hAw_pos : 0 < quadForm A w := lt_of_le_of_ne (hA_nn w) (Ne.symm hAw)
        have hval := hpoly (-(dotProduct Δ w) / quadForm A w)
        have hcalc :
            quadForm A wStar + 2 * (-(dotProduct Δ w) / quadForm A w) * dotProduct Δ w +
              (-(dotProduct Δ w) / quadForm A w) ^ 2 * quadForm A w =
            (quadForm A wStar * quadForm A w - (dotProduct Δ w) ^ 2) / quadForm A w := by
          field_simp [ne_of_gt hAw_pos]
          ring
        rw [hcalc] at hval
        have hnum : 0 ≤ quadForm A wStar * quadForm A w - (dotProduct Δ w) ^ 2 :=
          (div_nonneg_iff.mp hval).resolve_right (fun hc => by linarith) |>.1
        linarith
    · intro hΔ
      have hw_ne : wStar ≠ 0 := by
        intro h0
        rw [h0, Matrix.mulVec_zero] at hsol
        exact hΔ hsol.symm
      have hvv_pos : 0 < dotProduct wStar wStar := by
        have hne : ∃ k : Fin K, wStar k ≠ 0 := by
          by_contra hall; push Not at hall; exact hw_ne (funext hall)
        obtain ⟨k, hk⟩ := hne
        unfold dotProduct
        have hterm : 0 < wStar k * wStar k := mul_self_pos.mpr hk
        have hle := Finset.single_le_sum (f := fun i => wStar i * wStar i)
          (fun i _ => mul_self_nonneg (wStar i)) (Finset.mem_univ k)
        linarith
      have hdw : dotProduct Δ wStar = quadForm A wStar := by
        unfold quadForm; rw [← hsol, dotProduct_comm]
      rw [hdw]
      have := hA_ge wStar
      nlinarith
  · have hsym : sigmaSuppressor.transpose = sigmaSuppressor := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [sigmaSuppressor]
    have hpsd : ∀ v : Fin 2 → ℝ, 0 ≤ quadForm sigmaSuppressor v := by
      intro v
      unfold quadForm
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sigmaSuppressor, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcomp :
          v 0 * (1 * v 0 + (9 : ℝ) / 10 * v 1) + v 1 * ((9 : ℝ) / 10 * v 0 + 1 * v 1) =
            (9 / 10 : ℝ) * (v 0 + v 1) ^ 2 + (1 / 10 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
        ring
      rw [hcomp]
      positivity
    have htr : Matrix.trace sigmaSuppressor = 2 := by
      rw [Matrix.trace, Fin.sum_univ_two]
      simp [sigmaSuppressor]
      norm_num
    refine ⟨hsym, hpsd, htr, ?_⟩
    set γ : ℝ := ridgeParam 2 ((3 : ℝ) / 100) ((1 : ℝ) / 10 ^ 12) 2
    have hγ_val : γ = (3 : ℝ) / 100 + (1 : ℝ) / 10 ^ 12 := by
      unfold γ ridgeParam
      norm_num
    set a : ℝ := 1 + γ
    set b : ℝ := (9 : ℝ) / 10
    set detA : ℝ := a ^ 2 - b ^ 2
    have hdet_pos : 0 < detA := by
      dsimp [detA, a, b]
      rw [hγ_val]
      norm_num
    have hpoly_ne : 19 + γ * 200 + γ ^ 2 * 100 ≠ 0 := by rw [hγ_val]; norm_num
    have hdet_eq : detA = (19 + γ * 200 + γ ^ 2 * 100) / 100 := by
      dsimp [detA, a, b]
      ring
    refine ⟨![(2 * a - b) / detA, (a - 2 * b) / detA], ?_, ?_, ?_⟩
    · ext i
      fin_cases i
      · simp [ridgeMatrix, sigmaSuppressor, deltaSuppressor, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        rw [hdet_eq]
        dsimp [a, b]
        field_simp [hpoly_ne]
        ring
      · simp [ridgeMatrix, sigmaSuppressor, deltaSuppressor, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
        rw [hdet_eq]
        dsimp [a, b]
        field_simp [hpoly_ne]
        ring
    · simp only [Matrix.cons_val_zero]
      apply div_pos _ hdet_pos
      dsimp [a, b]; rw [hγ_val]; norm_num
    · simp only [Matrix.cons_val_one]
      apply div_neg_of_neg_of_pos _ hdet_pos
      dsimp [a, b]; rw [hγ_val]; norm_num
  · intro K M wMax w hM hwMax hw_le
    dsimp only
    set what : Fin K → ℝ := fun k => (M : ℝ) * w k / wMax
    set m : Fin K → ℝ := fun k => (quantizeWeight M wMax (w k) : ℝ)
    have herr : ∀ k, |m k - what k| ≤ (1 : ℝ) / 2 := by
      intro k
      unfold m quantizeWeight what
      rw [abs_sub_comm]
      exact abs_sub_round _
    have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have hwhat_le : ∀ k, |what k| ≤ (M : ℝ) := by
      intro k
      dsimp [what]
      rw [abs_div, abs_mul, abs_of_nonneg hM_nn, abs_of_pos hwMax]
      calc
        (M : ℝ) * |w k| / wMax ≤ (M : ℝ) * wMax / wMax :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hw_le k) hM_nn) (le_of_lt hwMax)
        _ = (M : ℝ) := mul_div_cancel_right₀ _ (ne_of_gt hwMax)
    have hm_le : ∀ k, |m k| ≤ (M : ℝ) := by
      intro k
      have hk_int : -(M : ℤ) ≤ quantizeWeight M wMax (w k) ∧ quantizeWeight M wMax (w k) ≤ (M : ℤ) := by
        have hlo : -(M : ℝ) ≤ what k := (abs_le.mp (hwhat_le k)).1
        have hhi : what k ≤ (M : ℝ) := (abs_le.mp (hwhat_le k)).2
        have hr := herr k
        have h1 : (quantizeWeight M wMax (w k) : ℝ) ≤ (M : ℝ) + (1 : ℝ) / 2 := by
          linarith [(abs_le.mp hr).2]
        have h2 : -((M : ℝ) + (1 : ℝ) / 2) ≤ (quantizeWeight M wMax (w k) : ℝ) := by
          linarith [(abs_le.mp hr).1]
        have hlt_hi : (quantizeWeight M wMax (w k) : ℝ) < ((M + 1 : ℤ) : ℝ) := by
          push_cast; linarith
        have hlt_lo : ((-(M : ℤ) - 1 : ℤ) : ℝ) < (quantizeWeight M wMax (w k) : ℝ) := by
          push_cast; linarith
        have hi_z : quantizeWeight M wMax (w k) < (M : ℤ) + 1 := by exact_mod_cast hlt_hi
        have lo_z : -(M : ℤ) - 1 < quantizeWeight M wMax (w k) := by exact_mod_cast hlt_lo
        omega
      have hlo_r : -(M : ℝ) ≤ (quantizeWeight M wMax (w k) : ℝ) := by exact_mod_cast hk_int.1
      have hhi_r : (quantizeWeight M wMax (w k) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk_int.2
      exact abs_le.mpr ⟨hlo_r, hhi_r⟩
    have hprune : ∀ k, |w k| < wMax / (2 * (M : ℝ)) → quantizeWeight M wMax (w k) = 0 := by
      intro k hlt
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by linarith
      have hwhat_lt : |what k| < (1 : ℝ) / 2 := by
        dsimp [what]
        rw [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_pos hwMax, div_lt_iff₀ hwMax]
        have h2 : |w k| * (2 * (M : ℝ)) < wMax := (lt_div_iff₀ h2M_pos).mp hlt
        linarith
      have h1 : |(quantizeWeight M wMax (w k) : ℝ)| < 1 := by
        have htri : |(quantizeWeight M wMax (w k) : ℝ)| ≤
            |(quantizeWeight M wMax (w k) : ℝ) - what k| + |what k| := by
          simpa using abs_add_le ((quantizeWeight M wMax (w k) : ℝ) - what k) (what k)
        have := herr k
        dsimp [m] at this
        linarith
      have hlt_z : (quantizeWeight M wMax (w k) : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast; linarith [(abs_lt.mp h1).2]
      have hgt_z : ((-1 : ℤ) : ℝ) < (quantizeWeight M wMax (w k) : ℝ) := by
        push_cast; linarith [(abs_lt.mp h1).1]
      have hz1 : quantizeWeight M wMax (w k) < 1 := by exact_mod_cast hlt_z
      have hz2 : (-1 : ℤ) < quantizeWeight M wMax (w k) := by exact_mod_cast hgt_z
      omega
    have hl2 : dotProduct (m - what) (m - what) ≤ (K : ℝ) / 4 := by
      unfold dotProduct
      calc
        ∑ k : Fin K, (m - what) k * (m - what) k
            ≤ ∑ _k : Fin K, (1 : ℝ) / 4 := by
              apply Finset.sum_le_sum
              intro k _
              simp only [Pi.sub_apply]
              have h := herr k
              have hsq : (m k - what k) ^ 2 ≤ ((1 : ℝ) / 2) ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h 2
              nlinarith
        _ = (K : ℝ) / 4 := by simp [div_eq_mul_inv]
    refine ⟨fun k => ⟨herr k, hm_le k⟩, hprune, hl2, ?_⟩
    intro hnorm
    let e := m - what
    have hwhat_eq : what = m - e := by ext k; dsimp [e]; simp
    have hsub_sq : ∀ u v : Fin K → ℝ,
        dotProduct (u - v) (u - v) = dotProduct u u - 2 * dotProduct u v + dotProduct v v := by
      intro u v
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm v u]
      ring
    have ha : dotProduct what what =
        dotProduct m m - 2 * dotProduct m e + dotProduct e e := by
      have h := hsub_sq m e
      rwa [← hwhat_eq] at h
    have hc : dotProduct m what = dotProduct m m - dotProduct m e := by
      rw [hwhat_eq, dotProduct_sub]
    have hpos_ip : 0 < dotProduct m what := by
      have hmm_nn : 0 ≤ dotProduct m m := Finset.sum_nonneg (fun k _ => mul_self_nonneg (m k))
      have h2ip : 2 * dotProduct m what =
          dotProduct m m + dotProduct what what - dotProduct e e := by
        linarith
      linarith
    have hcos :
        (1 - (K : ℝ) / (4 * dotProduct what what)) * (dotProduct m m * dotProduct what what) ≤
          (dotProduct m what) ^ 2 := by
      have hwhat_pos : 0 < dotProduct what what :=
        lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg K) (by norm_num)) hnorm
      have hwhat_ne : dotProduct what what ≠ 0 := ne_of_gt hwhat_pos
      have hmm_nn : 0 ≤ dotProduct m m := Finset.sum_nonneg (fun k _ => mul_self_nonneg (m k))
      have hident :
          dotProduct m m * dotProduct what what - (dotProduct m what) ^ 2 =
            dotProduct m m * dotProduct e e - (dotProduct m e) ^ 2 := by
        rw [ha, hc]
        ring
      have hle_me :
          dotProduct m m * dotProduct what what - (dotProduct m what) ^ 2 ≤
            dotProduct m m * ((K : ℝ) / 4) := by
        nlinarith [sq_nonneg (dotProduct m e), mul_le_mul_of_nonneg_left hl2 hmm_nn]
      have hlhs :
          (1 - (K : ℝ) / (4 * dotProduct what what)) * (dotProduct m m * dotProduct what what) =
            dotProduct m m * dotProduct what what - dotProduct m m * ((K : ℝ) / 4) := by
        field_simp [hwhat_ne]
      linarith
    exact ⟨hpos_ip, hcos⟩

/-! ### Suite 7: ROC-AUC Invariance, Matched-Budget Classification Equivalence & Published Audit (Erratum 5) -/

/-- **Suite 7 (`main.tex` Secs. 2.4-3.6, `frozen_numbers.tex`, `generated_case_table.tex`)**:
    (1) Mann-Whitney ROC-AUC bounds `[0, 1]`, strict-monotonicity invariance, constant-score `1/2`
        collapse, and exact 3-residue Euclidean chain phase transition (`AUC(raw) = 1`,
        `AUC(F_alpha) = 1` for `alpha < 1`, `AUC(F_1) = 1/2`, `AUC(F_alpha) = 0` for `alpha > 1`);
    (2) Exact confusion-matrix identity `TP * TN - FP * FN = n * TP - K * P`, and **Exact
        Matched-Budget Operating-Point Equivalence Theorem**: at a common per-chain calling budget
        `K in {1, ..., n - 1}`, Precision, Recall, F1, and MCC are all strictly increasing linear
        functions of `TP` alone, so all four paired differences have identical sign (`sgn(TP1 - TP2)`),
        contrasted with an explicit unmatched-budget counterexample reversing Precision vs Recall
        and abstention (`K = 0`) vanishing denominators for Precision & MCC (`186` vs `192` units);
    (3) **Audit Finding 5 & Published Macro Verification**: exact CryptoBench partition sums,
        positive rate, empty-cell & mixed-table shares, Set A & Sets B+C confirmatory paired AUC
        arithmetic, **exact 48-column expanded-field gap** (`645 + 132 + 261 + 135 + 144 = 1317`
        vs `1269`, excluding `FamDispAltCols = 48`), official-fold 6-unit abstention MCC mean
        (`0.149`), and `generated_case_table.tex` F1 differences. -/
theorem solution_evaluation_metrics_and_published_audit :
    (∀ {n : ℕ} (score : Fin n → ℝ) (y : Fin n → Bool),
      0 < (Finset.univ.filter (fun i => y i = true)).card →
      0 < (Finset.univ.filter (fun j => y j = false)).card →
      0 ≤ rocAuc score y ∧
      rocAuc score y ≤ 1 ∧
      (∀ g : ℝ → ℝ, StrictMono g → rocAuc (g ∘ score) y = rocAuc score y) ∧
      (∀ c : ℝ, rocAuc (fun _ => c) y = (1 : ℝ) / 2)) ∧
    (rocAuc rawScore3 labels3 = 1 ∧
      (∀ α : ℝ, α < 1 →
        rocAuc (spatialGateSafe α rawScore3 (spatialAvg pathNbr3 rawScore3)) labels3 = 1) ∧
      rocAuc (spatialGateSafe 1 rawScore3 (spatialAvg pathNbr3 rawScore3)) labels3 = (1 : ℝ) / 2 ∧
      (∀ α : ℝ, 1 < α →
        rocAuc (spatialGateSafe α rawScore3 (spatialAvg pathNbr3 rawScore3)) labels3 = 0)) ∧
    (∀ n P K TP : ℕ, TP ≤ K → TP ≤ P → P + K ≤ n + TP →
      let FP := K - TP
      let FN := P - TP
      let TN := n + TP - P - K
      (TP : ℝ) * (TN : ℝ) - (FP : ℝ) * (FN : ℝ) = mccNum n P K TP) ∧
    (∀ n P K TP1 TP2 : ℕ, 0 < K → K < n → 0 < P → P < n →
      precisionOf K TP1 - precisionOf K TP2 = ((TP1 : ℝ) - (TP2 : ℝ)) / (K : ℝ) ∧
      recallOf P TP1 - recallOf P TP2 = ((TP1 : ℝ) - (TP2 : ℝ)) / (P : ℝ) ∧
      f1Of P K TP1 - f1Of P K TP2 = 2 * ((TP1 : ℝ) - (TP2 : ℝ)) / ((K : ℝ) + (P : ℝ)) ∧
      mccOf n P K TP1 - mccOf n P K TP2 = (n : ℝ) * ((TP1 : ℝ) - (TP2 : ℝ)) / mccDen n P K ∧
      (TP2 < TP1 ↔ precisionOf K TP2 < precisionOf K TP1) ∧
      (TP2 < TP1 ↔ recallOf P TP2 < recallOf P TP1) ∧
      (TP2 < TP1 ↔ f1Of P K TP2 < f1Of P K TP1) ∧
      (TP2 < TP1 ↔ mccOf n P K TP2 < mccOf n P K TP1)) ∧
    (precisionOf 15 6 < precisionOf 9 5 ∧
      recallOf 10 5 < recallOf 10 6 ∧
      f1Of 10 15 6 < f1Of 10 9 5) ∧
    (∀ n P : ℕ, 0 < P → recallOf P 0 = 0 ∧ f1Of P 0 0 = 0 ∧ mccDen n P 0 = 0) ∧
    (386 + 384 = 770 ∧
      118716 + 116122 = 234838 ∧
      (575 : ℝ) / 10000 < (13524 : ℝ) / 234838 ∧
      (13524 : ℝ) / 234838 < (576 : ℝ) / 10000 ∧
      (1 : ℝ) / 100 < (825 : ℝ) / 82432 ∧
      (825 : ℝ) / 82432 < (101 : ℝ) / 10000 ∧
      4797 + 355 = 5152 ∧
      4435 + 717 = 5152 ∧
      (86 : ℝ) / 100 < (4435 : ℝ) / 5152 ∧
      (8411 : ℝ) / 10000 - (7968 : ℝ) / 10000 = (443 : ℝ) / 10000 ∧
      (8411 : ℝ) / 10000 - (8751 : ℝ) / 10000 = -(340 : ℝ) / 10000 ∧
      (7980 : ℝ) / 10000 - (7917 : ℝ) / 10000 = (63 : ℝ) / 10000 ∧
      (7980 : ℝ) / 10000 - (7523 : ℝ) / 10000 = (457 : ℝ) / 10000 ∧
      (7980 : ℝ) / 10000 - (8672 : ℝ) / 10000 = -(692 : ℝ) / 10000 ∧
      (7980 : ℝ) / 10000 - (7136 : ℝ) / 10000 = (844 : ℝ) / 10000 ∧
      132 + 261 = 393 ∧
      393 + 135 = 528 ∧
      96 + 48 = 144 ∧
      645 + 528 + 96 = 1269 ∧
      645 + 528 + 144 = 1317 ∧
      1317 - 1269 = 48 ∧
      (192 * ((304 : ℝ) / 1000) - 186 * ((309 : ℝ) / 1000)) / 6 = (149 : ℝ) / 1000 ∧
      (889 : ℝ) / 1000 - (293 : ℝ) / 1000 = (596 : ℝ) / 1000 ∧
      (95 : ℝ) / 1000 - (571 : ℝ) / 1000 = -(476 : ℝ) / 1000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n score y hP hN
    set sPos := Finset.univ.filter (fun i : Fin n => y i = true)
    set sNeg := Finset.univ.filter (fun j : Fin n => y j = false)
    have hden_pos : (0 : ℝ) < (sPos.card : ℝ) * (sNeg.card : ℝ) :=
      mul_pos (Nat.cast_pos.mpr hP) (Nat.cast_pos.mpr hN)
    have hden_ne : (sPos.card : ℝ) * (sNeg.card : ℝ) ≠ 0 := ne_of_gt hden_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold rocAuc
      apply div_nonneg _ (le_of_lt hden_pos)
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      split_ifs <;> norm_num
    · unfold rocAuc
      rw [div_le_one hden_pos]
      calc
        ∑ i ∈ sPos, ∑ j ∈ sNeg,
            (if score j < score i then (1 : ℝ) else if score j = score i then 1 / 2 else 0)
            ≤ ∑ _i ∈ sPos, ∑ _j ∈ sNeg, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro j _
              split_ifs <;> norm_num
        _ = (sPos.card : ℝ) * (sNeg.card : ℝ) := by simp
    · intro g hg
      unfold rocAuc
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [Function.comp_apply, hg.lt_iff_lt, hg.injective.eq_iff]
    · intro c
      change (∑ _i ∈ sPos, ∑ _j ∈ sNeg,
          (if c < c then (1 : ℝ) else if c = c then 1 / 2 else 0)) /
          ((sPos.card : ℝ) * (sNeg.card : ℝ)) = 1 / 2
      have hnum :
          ∑ _i ∈ sPos, ∑ _j ∈ sNeg,
            (if c < c then (1 : ℝ) else if c = c then 1 / 2 else 0) =
          (sPos.card : ℝ) * (sNeg.card : ℝ) * ((1 : ℝ) / 2) := by
        simp only [lt_irrefl, ↓reduceIte, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hnum]
      field_simp [hden_ne]
  · have hpos3 : Finset.univ.filter (fun i : Fin 3 => labels3 i = true) = {(1 : Fin 3)} := by
      ext i; fin_cases i <;> simp [labels3] <;> decide
    have hneg3 : Finset.univ.filter (fun j : Fin 3 => labels3 j = false) =
        {(0 : Fin 3), (2 : Fin 3)} := by
      ext j; fin_cases j <;> simp [labels3] <;> decide
    have hSbar_vals :
        spatialAvg pathNbr3 rawScore3 0 = (1 : ℝ) / 2 ∧
        spatialAvg pathNbr3 rawScore3 1 = (1 : ℝ) / 3 ∧
        spatialAvg pathNbr3 rawScore3 2 = (1 : ℝ) / 2 := by
      refine ⟨?_, ?_, ?_⟩
      · unfold spatialAvg finsetMean pathNbr3; simp [rawScore3]
      · unfold spatialAvg finsetMean pathNbr3; simp [rawScore3]
      · unfold spatialAvg finsetMean pathNbr3; simp [rawScore3]
    have hvarS : chainVar rawScore3 = (2 : ℝ) / 9 := by
      have hm : chainMean rawScore3 = (1 : ℝ) / 3 := by
        unfold chainMean finsetMean; rw [Fin.sum_univ_three]; simp [rawScore3]
      unfold chainVar finsetCenteredVar
      rw [show finsetMean Finset.univ rawScore3 = (1 : ℝ) / 3 from hm]
      unfold finsetMean; rw [Fin.sum_univ_three]; simp [rawScore3]; norm_num
    have hvarSbar : chainVar (spatialAvg pathNbr3 rawScore3) = (1 : ℝ) / 162 := by
      have hm : chainMean (spatialAvg pathNbr3 rawScore3) = (4 : ℝ) / 9 := by
        unfold chainMean finsetMean; rw [Fin.sum_univ_three]
        rw [hSbar_vals.1, hSbar_vals.2.1, hSbar_vals.2.2]; norm_num
      unfold chainVar finsetCenteredVar
      rw [show finsetMean Finset.univ (spatialAvg pathNbr3 rawScore3) = (4 : ℝ) / 9 from hm]
      unfold finsetMean; rw [Fin.sum_univ_three]
      rw [hSbar_vals.1, hSbar_vals.2.1, hSbar_vals.2.2]; norm_num
    have hsdS_pos : 0 < chainSd rawScore3 := by
      have hsq : chainSd rawScore3 ^ 2 = (2 : ℝ) / 9 := by rw [chainSd_sq, hvarS]
      nlinarith [chainSd_nonneg rawScore3]
    have hsdSbar_pos : 0 < chainSd (spatialAvg pathNbr3 rawScore3) := by
      have hsq : chainSd (spatialAvg pathNbr3 rawScore3) ^ 2 = (1 : ℝ) / 162 := by
        rw [chainSd_sq, hvarSbar]
      nlinarith [chainSd_nonneg (spatialAvg pathNbr3 rawScore3)]
    have hratio : chainSd rawScore3 / chainSd (spatialAvg pathNbr3 rawScore3) = 6 := by
      have hsq : (chainSd rawScore3 / chainSd (spatialAvg pathNbr3 rawScore3)) ^ 2 = 36 := by
        rw [div_pow, chainSd_sq, chainSd_sq, hvarS, hvarSbar]; norm_num
      have hnn := div_nonneg (le_of_lt hsdS_pos) (le_of_lt hsdSbar_pos)
      nlinarith
    have hF_vals : ∀ α : ℝ,
        spatialGateSafe α rawScore3 (spatialAvg pathNbr3 rawScore3) (0 : Fin 3) = 3 * α ∧
        spatialGateSafe α rawScore3 (spatialAvg pathNbr3 rawScore3) (1 : Fin 3) = 1 + 2 * α ∧
        spatialGateSafe α rawScore3 (spatialAvg pathNbr3 rawScore3) (2 : Fin 3) = 3 * α := by
      intro α
      unfold spatialGateSafe spatialGateRaw
      simp only [if_neg (ne_of_gt hsdSbar_pos), hratio]
      refine ⟨?_, ?_, ?_⟩
      · rw [hSbar_vals.1]; simp [rawScore3]; ring
      · rw [hSbar_vals.2.1]; simp [rawScore3]; ring
      · rw [hSbar_vals.2.2]; simp [rawScore3]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold rocAuc
      rw [hpos3, hneg3]
      simp [rawScore3]
    · intro α hα
      unfold rocAuc
      rw [hpos3, hneg3]
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
      have h02 : ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)).card = 2 := by decide
      rw [h02, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      obtain ⟨v0, v1, v2⟩ := hF_vals α
      rw [v0, v1, v2, if_pos (by linarith)]
      norm_num
    · unfold rocAuc
      rw [hpos3, hneg3]
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
      have h02 : ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)).card = 2 := by decide
      rw [h02, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      obtain ⟨v0, v1, v2⟩ := hF_vals 1
      rw [v0, v1, v2]
      norm_num
    · intro α hα
      unfold rocAuc
      rw [hpos3, hneg3]
      simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul]
      have h02 : ({(0 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)).card = 2 := by decide
      rw [h02, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
      obtain ⟨v0, v1, v2⟩ := hF_vals α
      rw [v0, v1, v2, if_neg (by linarith), if_neg (by linarith)]
      norm_num
  · intro n P K TP hTPK hTPP hPK
    dsimp only
    unfold mccNum
    have hFP : ((K - TP : ℕ) : ℝ) = (K : ℝ) - (TP : ℝ) := Nat.cast_sub hTPK
    have hFN : ((P - TP : ℕ) : ℝ) = (P : ℝ) - (TP : ℝ) := Nat.cast_sub hTPP
    have hTN : ((n + TP - P - K : ℕ) : ℝ) = (n : ℝ) + (TP : ℝ) - (P : ℝ) - (K : ℝ) := by
      have h1 : P ≤ n + TP := by omega
      have h2 : K ≤ n + TP - P := by omega
      rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_add]
    rw [hFP, hFN, hTN]
    ring
  · intro n P K TP1 TP2 hK hKn hP hPn
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hK hKn)
    have hKn_pos : (0 : ℝ) < (n : ℝ) - (K : ℝ) := by
      have : (K : ℝ) < (n : ℝ) := by exact_mod_cast hKn
      linarith
    have hPn_pos : (0 : ℝ) < (n : ℝ) - (P : ℝ) := by
      have : (P : ℝ) < (n : ℝ) := by exact_mod_cast hPn
      linarith
    have hKP_pos : (0 : ℝ) < (K : ℝ) + (P : ℝ) := by linarith
    have hmccDen_pos : 0 < mccDen n P K := by
      unfold mccDen
      exact Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos hK_pos hKn_pos) hP_pos) hPn_pos)
    have hprec : precisionOf K TP1 - precisionOf K TP2 = ((TP1 : ℝ) - (TP2 : ℝ)) / (K : ℝ) := by
      unfold precisionOf; ring
    have hrec : recallOf P TP1 - recallOf P TP2 = ((TP1 : ℝ) - (TP2 : ℝ)) / (P : ℝ) := by
      unfold recallOf; ring
    have hf1 : f1Of P K TP1 - f1Of P K TP2 = 2 * ((TP1 : ℝ) - (TP2 : ℝ)) / ((K : ℝ) + (P : ℝ)) := by
      unfold f1Of; ring
    have hmcc : mccOf n P K TP1 - mccOf n P K TP2 =
        (n : ℝ) * ((TP1 : ℝ) - (TP2 : ℝ)) / mccDen n P K := by
      unfold mccOf mccNum; ring
    have htp_iff : TP2 < TP1 ↔ (0 : ℝ) < (TP1 : ℝ) - (TP2 : ℝ) := by
      constructor
      · intro h
        have h' : (TP2 : ℝ) < (TP1 : ℝ) := by exact_mod_cast h
        linarith
      · intro h
        have h' : (TP2 : ℝ) < (TP1 : ℝ) := by linarith
        exact_mod_cast h'
    refine ⟨hprec, hrec, hf1, hmcc, ?_, ?_, ?_, ?_⟩
    · rw [htp_iff, ← sub_pos (b := precisionOf K TP2), hprec, div_pos_iff_of_pos_right hK_pos]
    · rw [htp_iff, ← sub_pos (b := recallOf P TP2), hrec, div_pos_iff_of_pos_right hP_pos]
    · rw [htp_iff, ← sub_pos (b := f1Of P K TP2), hf1, div_pos_iff_of_pos_right hKP_pos]
      constructor <;> intro h <;> linarith
    · rw [htp_iff, ← sub_pos (b := mccOf n P K TP2), hmcc, div_pos_iff_of_pos_right hmccDen_pos,
        mul_pos_iff_of_pos_left hn_pos]
  · unfold precisionOf recallOf f1Of
    norm_num
  · intro n P _hP
    unfold recallOf f1Of mccDen
    simp
  · norm_num

end

end BioProblems.CrypticPocketCountingField
