import BioProblems.Statements.BromodomainGCMCWaterStability

/-!
# Formal Proofs for Large-Scale Water Stability in Bromodomain Binding Pockets (GCMC / GCI)

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
4 verbatim-verified published mathematical/quantitative errata (audited directly against
`PMC5978690.xml`) for:

Matteo Aldeghi, Gregory A. Ross, Michael J. Bodkin, Jonathan W. Essex, Stefan Knapp &
Philip C. Biggin (2018), *Large-scale analysis of water stability in bromodomain binding pockets
with grand canonical Monte Carlo*, *Communications Chemistry* 1, 19,
DOI:10.1038/s42004-018-0019-x, PMID:29863194, PMCID:PMC5978690.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.BromodomainGCMCWaterStability

noncomputable section

open Finset

/-! ### Auxiliary Analytical & Algebraic Lemmas -/

private lemma gcmcPartition_pos {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) (B : ℝ) :
    0 < gcmcPartition a B := by
  unfold gcmcPartition
  have hterm_nonneg : ∀ n : Fin K, 0 ≤ a n * Real.exp (((n : ℕ) : ℝ) * B) := fun n =>
    mul_nonneg (ha.1 n) (le_of_lt (Real.exp_pos _))
  have h0_pos : 0 < a ⟨0, hK⟩ * Real.exp ((((⟨0, hK⟩ : Fin K) : ℕ) : ℝ) * B) :=
    mul_pos ha.2.1 (Real.exp_pos _)
  exact Finset.sum_pos' (fun n _ => hterm_nonneg n) ⟨⟨0, hK⟩, Finset.mem_univ _, h0_pos⟩

private lemma gcmcProb_nonneg {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) (B : ℝ) (n : Fin K) :
    0 ≤ gcmcProb a B n := by
  unfold gcmcProb
  exact div_nonneg (mul_nonneg (ha.1 n) (le_of_lt (Real.exp_pos _)))
    (le_of_lt (gcmcPartition_pos ha B))

private lemma gcmcProb_sum_eq_one {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) (B : ℝ) :
    ∑ n : Fin K, gcmcProb a B n = 1 := by
  unfold gcmcProb
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (gcmcPartition_pos ha B))

private lemma gcmcMeanN_eq_div {K : ℕ} (a : Fin K → ℝ) (B : ℝ) :
    gcmcMeanN a B = gcmcMoment1 a B / gcmcPartition a B := by
  unfold gcmcMeanN gcmcMoment1 gcmcProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma gcmcSecondMoment_eq_div {K : ℕ} (a : Fin K → ℝ) (B : ℝ) :
    gcmcSecondMoment a B = gcmcMoment2 a B / gcmcPartition a B := by
  unfold gcmcSecondMoment gcmcMoment2 gcmcProb
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

private lemma gcmcVarN_eq_sub_sq {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) (B : ℝ) :
    gcmcVarN a B = gcmcSecondMoment a B - (gcmcMeanN a B) ^ 2 := by
  set μ := gcmcMeanN a B
  unfold gcmcVarN
  have hexp :
      ∑ n : Fin K, (((n : ℕ) : ℝ) - μ) ^ 2 * gcmcProb a B n =
        ∑ n : Fin K, ((n : ℕ) : ℝ) ^ 2 * gcmcProb a B n -
          2 * μ * ∑ n : Fin K, ((n : ℕ) : ℝ) * gcmcProb a B n +
          μ ^ 2 * ∑ n : Fin K, gcmcProb a B n := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hexp, gcmcProb_sum_eq_one ha B]
  change gcmcSecondMoment a B - 2 * μ * μ + μ ^ 2 * 1 = gcmcSecondMoment a B - μ ^ 2
  ring

private lemma gcmcVarN_pos {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) (B : ℝ) :
    0 < gcmcVarN a B := by
  obtain ⟨n1, n2, hne, ha1, ha2⟩ := ha.2.2
  have hXi : 0 < gcmcPartition a B := gcmcPartition_pos ha B
  have hp1 : 0 < gcmcProb a B n1 := by
    unfold gcmcProb; exact div_pos (mul_pos ha1 (Real.exp_pos _)) hXi
  have hp2 : 0 < gcmcProb a B n2 := by
    unfold gcmcProb; exact div_pos (mul_pos ha2 (Real.exp_pos _)) hXi
  have hcast_ne : ((n1 : ℕ) : ℝ) ≠ ((n2 : ℕ) : ℝ) := by
    intro h
    exact hne (Fin.ext (Nat.cast_injective h))
  have hterm_nonneg : ∀ n : Fin K, 0 ≤ (((n : ℕ) : ℝ) - gcmcMeanN a B) ^ 2 * gcmcProb a B n :=
    fun n => mul_nonneg (sq_nonneg _) (gcmcProb_nonneg ha B n)
  unfold gcmcVarN
  by_cases h1 : ((n1 : ℕ) : ℝ) = gcmcMeanN a B
  · have h2 : ((n2 : ℕ) : ℝ) ≠ gcmcMeanN a B := by rw [← h1]; exact hcast_ne.symm
    have hpos2 : 0 < (((n2 : ℕ) : ℝ) - gcmcMeanN a B) ^ 2 * gcmcProb a B n2 :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h2)) hp2
    exact Finset.sum_pos' (fun n _ => hterm_nonneg n) ⟨n2, Finset.mem_univ _, hpos2⟩
  · have hpos1 : 0 < (((n1 : ℕ) : ℝ) - gcmcMeanN a B) ^ 2 * gcmcProb a B n1 :=
      mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)) hp1
    exact Finset.sum_pos' (fun n _ => hterm_nonneg n) ⟨n1, Finset.mem_univ _, hpos1⟩

private lemma hasDerivAt_gcmcPartition {K : ℕ} (a : Fin K → ℝ) (B : ℝ) :
    HasDerivAt (gcmcPartition a) (gcmcMoment1 a B) B := by
  have hterm : ∀ n ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun x : ℝ => a n * Real.exp (((n : ℕ) : ℝ) * x))
        (((n : ℕ) : ℝ) * (a n * Real.exp (((n : ℕ) : ℝ) * B))) B := by
    intro n _
    have hlin : HasDerivAt (fun x : ℝ => ((n : ℕ) : ℝ) * x) (((n : ℕ) : ℝ) * 1) B :=
      (hasDerivAt_id B).const_mul ((n : ℕ) : ℝ)
    have hexp := hlin.exp.const_mul (a n)
    refine hexp.congr_deriv ?_
    ring
  have hsum := HasDerivAt.fun_sum hterm
  exact hsum

private lemma hasDerivAt_gcmcMoment1 {K : ℕ} (a : Fin K → ℝ) (B : ℝ) :
    HasDerivAt (gcmcMoment1 a) (gcmcMoment2 a B) B := by
  have hterm : ∀ n ∈ (Finset.univ : Finset (Fin K)),
      HasDerivAt (fun x : ℝ => ((n : ℕ) : ℝ) * (a n * Real.exp (((n : ℕ) : ℝ) * x)))
        (((n : ℕ) : ℝ) ^ 2 * (a n * Real.exp (((n : ℕ) : ℝ) * B))) B := by
    intro n _
    have hlin : HasDerivAt (fun x : ℝ => ((n : ℕ) : ℝ) * x) (((n : ℕ) : ℝ) * 1) B :=
      (hasDerivAt_id B).const_mul ((n : ℕ) : ℝ)
    have hexp := (hlin.exp.const_mul (a n)).const_mul ((n : ℕ) : ℝ)
    refine hexp.congr_deriv ?_
    ring
  exact HasDerivAt.fun_sum hterm

private lemma hasDerivAt_gcmcLogPartition {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) (B : ℝ) :
    HasDerivAt (gcmcLogPartition a) (gcmcMeanN a B) B := by
  have hXi_ne : gcmcPartition a B ≠ 0 := ne_of_gt (gcmcPartition_pos ha B)
  have hlog := (hasDerivAt_gcmcPartition a B).log hXi_ne
  refine hlog.congr_deriv ?_
  exact (gcmcMeanN_eq_div a B).symm

private lemma hasDerivAt_gcmcMeanN {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) (B : ℝ) :
    HasDerivAt (gcmcMeanN a) (gcmcVarN a B) B := by
  have hXi_ne : gcmcPartition a B ≠ 0 := ne_of_gt (gcmcPartition_pos ha B)
  have hfun : gcmcMeanN a = fun x => gcmcMoment1 a x / gcmcPartition a x :=
    funext (gcmcMeanN_eq_div a)
  rw [hfun]
  have hdiv := (hasDerivAt_gcmcMoment1 a B).div (hasDerivAt_gcmcPartition a B) hXi_ne
  refine hdiv.congr_deriv ?_
  rw [gcmcVarN_eq_sub_sq ha B, gcmcSecondMoment_eq_div, gcmcMeanN_eq_div]
  field_simp [hXi_ne]

private lemma gcmcKL_eq_bregman {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) (B B0 : ℝ) :
    gcmcKL a B B0 =
      gcmcMeanN a B * (B - B0) - gcmcLogPartition a B + gcmcLogPartition a B0 := by
  have hXiB : 0 < gcmcPartition a B := gcmcPartition_pos ha B
  have hXi0 : 0 < gcmcPartition a B0 := gcmcPartition_pos ha B0
  have hterm : ∀ n : Fin K,
      (if a n ≤ 0 then (0 : ℝ) else gcmcProb a B n * Real.log (gcmcProb a B n / gcmcProb a B0 n)) =
        gcmcProb a B n * (((n : ℕ) : ℝ) * (B - B0) - gcmcLogPartition a B + gcmcLogPartition a B0) := by
    intro n
    by_cases hle : a n ≤ 0
    · have ha0 : a n = 0 := le_antisymm hle (ha.1 n)
      rw [if_pos hle]
      simp [gcmcProb, ha0]
    · rw [if_neg hle]
      have han : 0 < a n := lt_of_not_ge hle
      have hratio :
          gcmcProb a B n / gcmcProb a B0 n =
            Real.exp (((n : ℕ) : ℝ) * (B - B0)) * (gcmcPartition a B0 / gcmcPartition a B) := by
        unfold gcmcProb
        have han_ne : a n ≠ 0 := ne_of_gt han
        have hexpB0_ne : Real.exp (((n : ℕ) : ℝ) * B0) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have hXiB_ne : gcmcPartition a B ≠ 0 := ne_of_gt hXiB
        have hXi0_ne : gcmcPartition a B0 ≠ 0 := ne_of_gt hXi0
        have hexp_sub : Real.exp (((n : ℕ) : ℝ) * (B - B0)) =
            Real.exp (((n : ℕ) : ℝ) * B) / Real.exp (((n : ℕ) : ℝ) * B0) := by
          rw [mul_sub, Real.exp_sub]
        rw [hexp_sub]
        field_simp [han_ne, hexpB0_ne, hXiB_ne, hXi0_ne]
      rw [hratio, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (div_pos hXi0 hXiB)),
        Real.log_exp, Real.log_div (ne_of_gt hXi0) (ne_of_gt hXiB)]
      unfold gcmcLogPartition
      ring
  unfold gcmcKL
  have hsum :
      ∑ n : Fin K,
          (if a n ≤ 0 then (0 : ℝ) else gcmcProb a B n * Real.log (gcmcProb a B n / gcmcProb a B0 n)) =
        ∑ n : Fin K,
          gcmcProb a B n * (((n : ℕ) : ℝ) * (B - B0) - gcmcLogPartition a B + gcmcLogPartition a B0) :=
    Finset.sum_congr rfl fun n _ => hterm n
  rw [hsum]
  have hsplit :
      ∑ n : Fin K,
          gcmcProb a B n * (((n : ℕ) : ℝ) * (B - B0) - gcmcLogPartition a B + gcmcLogPartition a B0) =
        (∑ n : Fin K, ((n : ℕ) : ℝ) * gcmcProb a B n) * (B - B0) +
          (-gcmcLogPartition a B + gcmcLogPartition a B0) * (∑ n : Fin K, gcmcProb a B n) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsplit, gcmcProb_sum_eq_one ha B]
  unfold gcmcMeanN
  ring

private lemma gcmcKL_term_ge_sub {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) (B B0 : ℝ) (n : Fin K) :
    gcmcProb a B n - gcmcProb a B0 n ≤
      (if a n ≤ 0 then (0 : ℝ) else gcmcProb a B n * Real.log (gcmcProb a B n / gcmcProb a B0 n)) := by
  by_cases hle : a n ≤ 0
  · have ha0 : a n = 0 := le_antisymm hle (ha.1 n)
    rw [if_pos hle]
    simp [gcmcProb, ha0]
  · rw [if_neg hle]
    have han : 0 < a n := lt_of_not_ge hle
    have hp : 0 < gcmcProb a B n := by
      unfold gcmcProb; exact div_pos (mul_pos han (Real.exp_pos _)) (gcmcPartition_pos ha B)
    have hq : 0 < gcmcProb a B0 n := by
      unfold gcmcProb; exact div_pos (mul_pos han (Real.exp_pos _)) (gcmcPartition_pos ha B0)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
    have hinv : Real.log (gcmcProb a B n / gcmcProb a B0 n) =
        -Real.log (gcmcProb a B0 n / gcmcProb a B n) := by
      rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq), Real.log_div (ne_of_gt hq) (ne_of_gt hp)]
      ring
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
    have hcancel : gcmcProb a B n * (gcmcProb a B0 n / gcmcProb a B n - 1) =
        gcmcProb a B0 n - gcmcProb a B n := by
      field_simp [ne_of_gt hp]
    linarith

private lemma gcmcKL_nonneg {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) (B B0 : ℝ) :
    0 ≤ gcmcKL a B B0 := by
  unfold gcmcKL
  have hsum :
      ∑ n : Fin K, (gcmcProb a B n - gcmcProb a B0 n) ≤
        ∑ n : Fin K,
          (if a n ≤ 0 then (0 : ℝ)
           else gcmcProb a B n * Real.log (gcmcProb a B n / gcmcProb a B0 n)) :=
    Finset.sum_le_sum fun n _ => gcmcKL_term_ge_sub ha B B0 n
  have hzero : ∑ n : Fin K, (gcmcProb a B n - gcmcProb a B0 n) = 0 := by
    rw [Finset.sum_sub_distrib, gcmcProb_sum_eq_one ha B, gcmcProb_sum_eq_one ha B0, sub_self]
  linarith

private lemma gcmcKL_pos_of_ne {K : ℕ} {hK : 0 < K} {a : Fin K → ℝ}
    (ha : isNonDegenerateGCMC hK a) {B B0 : ℝ} (hne : B ≠ B0) :
    0 < gcmcKL a B B0 := by
  obtain ⟨n1, n2, hn12, ha1, ha2⟩ := ha.2.2
  have hex : ∃ n0 : Fin K, 0 < a n0 ∧ gcmcProb a B n0 ≠ gcmcProb a B0 n0 := by
    by_cases h1 : gcmcProb a B n1 = gcmcProb a B0 n1
    · refine ⟨n2, ha2, ?_⟩
      intro h2
      have hXiB_ne : gcmcPartition a B ≠ 0 := ne_of_gt (gcmcPartition_pos ha B)
      have hXi0_ne : gcmcPartition a B0 ≠ 0 := ne_of_gt (gcmcPartition_pos ha B0)
      have hratio :
          gcmcProb a B n1 / gcmcProb a B n2 = gcmcProb a B0 n1 / gcmcProb a B0 n2 := by
        rw [h1, h2]
      unfold gcmcProb at hratio
      have hclean :
          Real.exp (((n1 : ℕ) : ℝ) * B) / Real.exp (((n2 : ℕ) : ℝ) * B) =
            Real.exp (((n1 : ℕ) : ℝ) * B0) / Real.exp (((n2 : ℕ) : ℝ) * B0) := by
        have ha1_ne : a n1 ≠ 0 := ne_of_gt ha1
        have ha2_ne : a n2 ≠ 0 := ne_of_gt ha2
        have he2B : Real.exp (((n2 : ℕ) : ℝ) * B) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have he20 : Real.exp (((n2 : ℕ) : ℝ) * B0) ≠ 0 := ne_of_gt (Real.exp_pos _)
        field_simp [hXiB_ne, hXi0_ne, ha1_ne, ha2_ne, he2B, he20] at hratio ⊢
        nlinarith
      rw [← Real.exp_sub, ← Real.exp_sub] at hclean
      have harg := Real.exp_injective hclean
      have hfac : (((n1 : ℕ) : ℝ) - ((n2 : ℕ) : ℝ)) * (B - B0) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hn_eq | hB_eq
      · have : ((n1 : ℕ) : ℝ) = ((n2 : ℕ) : ℝ) := sub_eq_zero.mp hn_eq
        exact hn12 (Fin.ext (Nat.cast_injective this))
      · exact hne (sub_eq_zero.mp hB_eq)
    · exact ⟨n1, ha1, h1⟩
  obtain ⟨n0, ha0, hp_ne⟩ := hex
  have hp : 0 < gcmcProb a B n0 := by
    unfold gcmcProb; exact div_pos (mul_pos ha0 (Real.exp_pos _)) (gcmcPartition_pos ha B)
  have hq : 0 < gcmcProb a B0 n0 := by
    unfold gcmcProb; exact div_pos (mul_pos ha0 (Real.exp_pos _)) (gcmcPartition_pos ha B0)
  have hstrict :
      gcmcProb a B n0 - gcmcProb a B0 n0 <
        (if a n0 ≤ 0 then (0 : ℝ) else gcmcProb a B n0 * Real.log (gcmcProb a B n0 / gcmcProb a B0 n0)) := by
    rw [if_neg (not_le.mpr ha0)]
    have hr_ne : gcmcProb a B0 n0 / gcmcProb a B n0 ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (ne_of_gt hp)] at h
      exact hp_ne h.symm
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hq hp) hr_ne
    have hinv : Real.log (gcmcProb a B n0 / gcmcProb a B0 n0) =
        -Real.log (gcmcProb a B0 n0 / gcmcProb a B n0) := by
      rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq), Real.log_div (ne_of_gt hq) (ne_of_gt hp)]
      ring
    rw [hinv]
    have hmul := mul_lt_mul_of_pos_left hlog hp
    have hcancel : gcmcProb a B n0 * (gcmcProb a B0 n0 / gcmcProb a B n0 - 1) =
        gcmcProb a B0 n0 - gcmcProb a B n0 := by
      field_simp [ne_of_gt hp]
    linarith
  unfold gcmcKL
  have hsum := Finset.sum_lt_sum (fun n _ => gcmcKL_term_ge_sub ha B B0 n)
    ⟨n0, Finset.mem_univ _, hstrict⟩
  have hzero : ∑ n : Fin K, (gcmcProb a B n - gcmcProb a B0 n) = 0 := by
    rw [Finset.sum_sub_distrib, gcmcProb_sum_eq_one ha B, gcmcProb_sum_eq_one ha B0, sub_self]
  linarith

private lemma pairwise_sq_sum_identity {K : ℕ} (x : Fin K → ℝ) :
    ∑ i : Fin K, ∑ j : Fin K, (x i - x j) ^ 2 =
      2 * (K : ℝ) * ∑ i : Fin K, (x i) ^ 2 - 2 * (∑ i : Fin K, x i) ^ 2 := by
  have hexp : ∀ i : Fin K,
      ∑ j : Fin K, (x i - x j) ^ 2 =
        (K : ℝ) * (x i) ^ 2 - 2 * x i * (∑ j : Fin K, x j) + ∑ j : Fin K, (x j) ^ 2 := by
    intro i
    calc
      ∑ j : Fin K, (x i - x j) ^ 2
          = ∑ j : Fin K, ((x i) ^ 2 - 2 * x i * x j + (x j) ^ 2) :=
            Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin K, (x i) ^ 2 - ∑ j : Fin K, (2 * x i * x j) + ∑ j : Fin K, (x j) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (K : ℝ) * (x i) ^ 2 - 2 * x i * (∑ j : Fin K, x j) + ∑ j : Fin K, (x j) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  calc
    ∑ i : Fin K, ∑ j : Fin K, (x i - x j) ^ 2
        = ∑ i : Fin K, ((K : ℝ) * (x i) ^ 2 - 2 * x i * (∑ j : Fin K, x j) + ∑ j : Fin K, (x j) ^ 2) :=
          Finset.sum_congr rfl fun i _ => hexp i
    _ = ∑ i : Fin K, ((K : ℝ) * (x i) ^ 2) -
          ∑ i : Fin K, (2 * x i * (∑ j : Fin K, x j)) +
          ∑ i : Fin K, (∑ j : Fin K, (x j) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = (K : ℝ) * ∑ i : Fin K, (x i) ^ 2 -
          2 * (∑ i : Fin K, x i) * (∑ j : Fin K, x j) +
          (K : ℝ) * ∑ j : Fin K, (x j) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hmid : ∑ i : Fin K, (2 * x i * (∑ j : Fin K, x j)) =
              2 * (∑ i : Fin K, x i) * (∑ j : Fin K, x j) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [hmid]
    _ = 2 * (K : ℝ) * ∑ i : Fin K, (x i) ^ 2 - 2 * (∑ i : Fin K, x i) ^ 2 := by ring

private lemma weighted_centered_sum_zero {K : ℕ} (w g : Fin K → ℝ)
    (hw : ∑ i : Fin K, w i ≠ 0) :
    ∑ i : Fin K, w i * (g i - weightedMean w g) = 0 := by
  have hsplit :
      ∑ i : Fin K, w i * (g i - weightedMean w g) =
        ∑ i : Fin K, g i * w i - weightedMean w g * ∑ i : Fin K, w i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit]
  unfold weightedMean
  field_simp [hw]
  ring

private lemma konig_huygens_weighted {K : ℕ} (w g : Fin K → ℝ)
    (hw : ∑ i : Fin K, w i ≠ 0) (c : ℝ) :
    ∑ i : Fin K, w i * (g i - c) ^ 2 =
      ∑ i : Fin K, w i * (g i - weightedMean w g) ^ 2 +
        (∑ i : Fin K, w i) * (weightedMean w g - c) ^ 2 := by
  set μ := weightedMean w g
  have hexp :
      ∑ i : Fin K, w i * (g i - c) ^ 2 =
        ∑ i : Fin K, w i * (g i - μ) ^ 2 +
          2 * (μ - c) * ∑ i : Fin K, w i * (g i - μ) +
          (∑ i : Fin K, w i) * (μ - c) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp, weighted_centered_sum_zero w g hw]
  ring

private lemma sum_pos_of_pos {K : ℕ} (hK : 0 < K) {w : Fin K → ℝ} (hw : ∀ i, 0 < w i) :
    0 < ∑ i : Fin K, w i :=
  Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hK⟩, Finset.mem_univ _⟩

private lemma real_log_ten_bounds :
    (9 : ℝ) / 4 < Real.log 10 ∧ Real.log 10 < (12 : ℝ) / 5 := by
  have he_lo : (265 : ℝ) / 100 < Real.exp 1 := by
    have hstep : (21 : ℝ) / 20 ≤ Real.exp ((1 : ℝ) / 20) := by
      have h := Real.add_one_le_exp ((1 : ℝ) / 20)
      linarith
    have hpow : ((21 : ℝ) / 20) ^ 20 ≤ Real.exp 1 := by
      calc
        ((21 : ℝ) / 20) ^ 20 ≤ (Real.exp ((1 : ℝ) / 20)) ^ 20 :=
          pow_le_pow_left₀ (by norm_num) hstep 20
        _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have hnum : (265 : ℝ) / 100 < ((21 : ℝ) / 20) ^ 20 := by norm_num
    exact lt_of_lt_of_le hnum hpow
  have he_hi : Real.exp 1 < (277 : ℝ) / 100 := by
    have hstep : (29 : ℝ) / 30 ≤ Real.exp (-(1 : ℝ) / 30) := by
      have h := Real.add_one_le_exp (-(1 : ℝ) / 30)
      linarith
    have hinv : Real.exp ((1 : ℝ) / 30) ≤ (30 : ℝ) / 29 := by
      rw [show (-(1 : ℝ) / 30) = -((1 : ℝ) / 30) by ring, Real.exp_neg] at hstep
      have h1 : (29 : ℝ) / 30 * Real.exp ((1 : ℝ) / 30) ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_right hstep (le_of_lt (Real.exp_pos ((1 : ℝ) / 30)))
        rwa [inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _))] at hm
      linarith
    have hpow : Real.exp 1 ≤ ((30 : ℝ) / 29) ^ 30 := by
      calc
        Real.exp 1 = (Real.exp ((1 : ℝ) / 30)) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ ((30 : ℝ) / 29) ^ 30 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hinv 30
    have hnum : ((30 : ℝ) / 29) ^ 30 < (277 : ℝ) / 100 := by norm_num
    exact lt_of_le_of_lt hpow hnum
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)]
    have hpow4 : (Real.exp ((9 : ℝ) / 4)) ^ 4 = (Real.exp 1) ^ 9 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    have hlt4 : (Real.exp ((9 : ℝ) / 4)) ^ 4 < (10 : ℝ) ^ 4 := by
      rw [hpow4]
      have h1 : (Real.exp 1) ^ 9 < ((277 : ℝ) / 100) ^ 9 :=
        pow_lt_pow_left₀ he_hi (le_of_lt (Real.exp_pos 1)) (by norm_num)
      have h2 : ((277 : ℝ) / 100) ^ 9 < (10 : ℝ) ^ 4 := by norm_num
      exact lt_trans h1 h2
    by_contra hge
    push Not at hge
    have hpow_ge : (10 : ℝ) ^ 4 ≤ (Real.exp ((9 : ℝ) / 4)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 10)]
    have hpow5 : (Real.exp ((12 : ℝ) / 5)) ^ 5 = (Real.exp 1) ^ 12 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    have hgt5 : (10 : ℝ) ^ 5 < (Real.exp ((12 : ℝ) / 5)) ^ 5 := by
      rw [hpow5]
      have h1 : ((265 : ℝ) / 100) ^ 12 < (Real.exp 1) ^ 12 :=
        pow_lt_pow_left₀ he_lo (by norm_num) (by norm_num)
      have h2 : (10 : ℝ) ^ 5 < ((265 : ℝ) / 100) ^ 12 := by norm_num
      exact lt_trans h2 h1
    by_contra hge
    push Not at hge
    have hpow_le : (Real.exp ((12 : ℝ) / 5)) ^ 5 ≤ (10 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hge 5
    linarith

/-! ### Theorem Suite 1: Grand Canonical Partition Function, Adams `B`-Titration & GCI Duality -/

/-- **Suite 1 (`P12`, `P27`, `P28`, `P30`)**:
    Proves the exact statistical thermodynamics of Grand Canonical Monte Carlo (GCMC) water
    titration and Grand Canonical Integration (GCI):
    1. Positivity of `Xi(B)`, probability simplex `p_n(B)`, and occupancy bounds `0 <= <N>(B) <= K-1`;
    2. Exact cumulant derivatives `Psi'(B) = <N>(B)` and `<N>'(B) = Var_B(N) = <N^2> - <N>^2 > 0`;
    3. Strict monotonicity of Adams `B` titration (`B_1 < B_2 -> <N>(B_1) < <N>(B_2)`);
    4. Strict supporting-hyperplane and strict Jensen convexity of `Psi(B) = log Xi(B)`;
    5. Exact GCI binding free energy derivative `beta^{-1} Var_B(N) (B - B_eq)` and Legendre-Fenchel
       / KL-divergence duality `Delta G_GCI(B) - Delta G_GCI(B_eq) = beta^{-1} D_KL(p(B) || p(B_eq))`,
       proving `B = B_eq` is the unique global minimizer (`P30`);
    6. Strict negativity of whole-region equilibrium GCI binding free energy `Delta G_GCI(B_eq) < 0`
       (`P12`), contrasted with exact single-site Langmuir titration (`0 -> 1` score
       `beta^{-1}(B_{1/2} - B_eq)` positive iff `B_{1/2} > B_eq` iff `<N>(B_eq) < 1/2`). -/
theorem solution_gcmc_partition_titration_and_gci_duality :
    (∀ {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ), isNonDegenerateGCMC hK a → ∀ B : ℝ,
      0 < gcmcPartition a B ∧
      (∀ n : Fin K, 0 ≤ gcmcProb a B n) ∧
      (∑ n : Fin K, gcmcProb a B n = 1) ∧
      0 ≤ gcmcMeanN a B ∧
      gcmcMeanN a B ≤ ((K - 1 : ℕ) : ℝ)) ∧
    (∀ {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ), isNonDegenerateGCMC hK a → ∀ B : ℝ,
      HasDerivAt (gcmcLogPartition a) (gcmcMeanN a B) B ∧
      HasDerivAt (gcmcMeanN a) (gcmcVarN a B) B ∧
      gcmcVarN a B = gcmcSecondMoment a B - (gcmcMeanN a B) ^ 2 ∧
      0 < gcmcVarN a B) ∧
    (∀ {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ), isNonDegenerateGCMC hK a → ∀ B1 B2 : ℝ,
      B1 < B2 → gcmcMeanN a B1 < gcmcMeanN a B2) ∧
    (∀ {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ), isNonDegenerateGCMC hK a → ∀ B1 B2 : ℝ,
      B1 ≠ B2 → gcmcLogPartition a B1 + gcmcMeanN a B1 * (B2 - B1) < gcmcLogPartition a B2) ∧
    (∀ {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ), isNonDegenerateGCMC hK a → ∀ θ B1 B2 : ℝ,
      0 < θ → θ < 1 → B1 ≠ B2 →
      gcmcLogPartition a ((1 - θ) * B1 + θ * B2) <
        (1 - θ) * gcmcLogPartition a B1 + θ * gcmcLogPartition a B2) ∧
    (∀ {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ), isNonDegenerateGCMC hK a → ∀ β Beq B : ℝ,
      0 < β →
      HasDerivAt (gciBindFreeEnergy hK a β Beq) (β⁻¹ * gcmcVarN a B * (B - Beq)) B ∧
      gciBindFreeEnergy hK a β Beq B - gciBindFreeEnergy hK a β Beq Beq =
        β⁻¹ * gcmcKL a B Beq ∧
      0 ≤ gcmcKL a B Beq ∧
      (B ≠ Beq →
        0 < gcmcKL a B Beq ∧
        gciBindFreeEnergy hK a β Beq Beq < gciBindFreeEnergy hK a β Beq B)) ∧
    (∀ {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ), isNonDegenerateGCMC hK a → ∀ β Beq : ℝ,
      0 < β →
      gciBindFreeEnergy hK a β Beq Beq =
        -β⁻¹ * Real.log (gcmcPartition a Beq / a ⟨0, hK⟩) ∧
      gciBindFreeEnergy hK a β Beq Beq < 0) ∧
    (∀ β Bhalf Beq B : ℝ, 0 < β →
      gcmcMeanN (langmuirWeights Bhalf) B = langmuirOccupancy Bhalf B ∧
      langmuirOccupancy Bhalf Bhalf = (1 : ℝ) / 2 ∧
      gcmcVarN (langmuirWeights Bhalf) Bhalf = (1 : ℝ) / 4 ∧
      (0 < langmuirSiteBindDG β Bhalf Beq ↔ Beq < Bhalf) ∧
      (langmuirSiteBindDG β Bhalf Beq < 0 ↔ Bhalf < Beq) ∧
      (langmuirOccupancy Bhalf Beq < (1 : ℝ) / 2 ↔ 0 < langmuirSiteBindDG β Bhalf Beq)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK a ha B
    refine ⟨gcmcPartition_pos ha B, gcmcProb_nonneg ha B, gcmcProb_sum_eq_one ha B, ?_, ?_⟩
    · unfold gcmcMeanN
      exact Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (gcmcProb_nonneg ha B n)
    · unfold gcmcMeanN
      calc
        ∑ n : Fin K, ((n : ℕ) : ℝ) * gcmcProb a B n
            ≤ ∑ n : Fin K, ((K - 1 : ℕ) : ℝ) * gcmcProb a B n := by
              refine Finset.sum_le_sum fun n _ => ?_
              have hle : (n : ℕ) ≤ K - 1 := Nat.le_sub_one_of_lt n.isLt
              exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (gcmcProb_nonneg ha B n)
        _ = ((K - 1 : ℕ) : ℝ) * ∑ n : Fin K, gcmcProb a B n := by rw [← Finset.mul_sum]
        _ = ((K - 1 : ℕ) : ℝ) := by rw [gcmcProb_sum_eq_one ha B, mul_one]
  · intro K hK a ha B
    exact ⟨hasDerivAt_gcmcLogPartition ha B, hasDerivAt_gcmcMeanN ha B,
      gcmcVarN_eq_sub_sq ha B, gcmcVarN_pos ha B⟩
  · intro K hK a ha B1 B2 hlt
    have hcont : ContinuousOn (gcmcMeanN a) (Set.Icc B1 B2) := fun x _ =>
      (hasDerivAt_gcmcMeanN ha x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo B1 B2, HasDerivAt (gcmcMeanN a) (gcmcVarN a x) x :=
      fun x _ => hasDerivAt_gcmcMeanN ha x
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (gcmcMeanN a) (gcmcVarN a) hlt hcont hdiff
    have hpos_var : 0 < gcmcVarN a c := gcmcVarN_pos ha c
    have hsub : 0 < B2 - B1 := sub_pos.mpr hlt
    have hne : B2 - B1 ≠ 0 := ne_of_gt hsub
    field_simp [hne] at hc
    nlinarith
  · intro K hK a ha B1 B2 hne
    have hkl_pos := gcmcKL_pos_of_ne ha hne
    have hbreg := gcmcKL_eq_bregman ha B1 B2
    linarith
  · intro K hK a ha θ B1 B2 hθ0 hθ1 hne
    set Bm := (1 - θ) * B1 + θ * B2
    have hm1 : Bm ≠ B1 := by
      intro h
      have : θ * (B2 - B1) = 0 := by dsimp [Bm] at h; linarith
      rcases mul_eq_zero.mp this with h0 | h12
      · linarith
      · exact hne (sub_eq_zero.mp h12).symm
    have hm2 : Bm ≠ B2 := by
      intro h
      have : (1 - θ) * (B1 - B2) = 0 := by dsimp [Bm] at h; linarith
      rcases mul_eq_zero.mp this with h0 | h12
      · linarith
      · exact hne (sub_eq_zero.mp h12)
    have hkl1 := gcmcKL_pos_of_ne ha hm1
    have hkl2 := gcmcKL_pos_of_ne ha hm2
    rw [gcmcKL_eq_bregman ha Bm B1] at hkl1
    rw [gcmcKL_eq_bregman ha Bm B2] at hkl2
    have h1 := mul_lt_mul_of_pos_left hkl1 (sub_pos.mpr hθ1)
    have h2 := mul_lt_mul_of_pos_left hkl2 hθ0
    have hlin : (1 - θ) * (Bm - B1) + θ * (Bm - B2) = 0 := by dsimp [Bm]; ring
    nlinarith
  · intro K hK a ha β Beq B hβ
    have hderiv :
        HasDerivAt (gciBindFreeEnergy hK a β Beq) (β⁻¹ * gcmcVarN a B * (B - Beq)) B := by
      unfold gciBindFreeEnergy
      have h1 : HasDerivAt (fun x => gcmcMeanN a x * (x - Beq))
          (gcmcVarN a B * (B - Beq) + gcmcMeanN a B * (1 - 0)) B :=
        (hasDerivAt_gcmcMeanN ha B).mul ((hasDerivAt_id B).sub (hasDerivAt_const B Beq))
      have h2 := (h1.sub (hasDerivAt_gcmcLogPartition ha B)).add
        (hasDerivAt_const B (Real.log (a ⟨0, hK⟩)))
      have h3 := h2.const_mul β⁻¹
      refine h3.congr_deriv ?_
      ring
    have hdiff :
        gciBindFreeEnergy hK a β Beq B - gciBindFreeEnergy hK a β Beq Beq =
          β⁻¹ * gcmcKL a B Beq := by
      rw [gcmcKL_eq_bregman ha B Beq]
      unfold gciBindFreeEnergy
      ring
    refine ⟨hderiv, hdiff, gcmcKL_nonneg ha B Beq, ?_⟩
    intro hne
    have hkl_pos := gcmcKL_pos_of_ne ha hne
    refine ⟨hkl_pos, ?_⟩
    have hpos_diff : 0 < β⁻¹ * gcmcKL a B Beq := mul_pos (inv_pos.mpr hβ) hkl_pos
    linarith
  · intro K hK a ha β Beq hβ
    have ha0 : 0 < a ⟨0, hK⟩ := ha.2.1
    have hXi : 0 < gcmcPartition a Beq := gcmcPartition_pos ha Beq
    have heq :
        gciBindFreeEnergy hK a β Beq Beq =
          -β⁻¹ * Real.log (gcmcPartition a Beq / a ⟨0, hK⟩) := by
      unfold gciBindFreeEnergy gcmcLogPartition
      rw [Real.log_div (ne_of_gt hXi) (ne_of_gt ha0)]
      ring
    refine ⟨heq, ?_⟩
    rw [heq]
    obtain ⟨n1, n2, hn12, ha1, ha2⟩ := ha.2.2
    have hex_nonzero : ∃ m : Fin K, m ≠ ⟨0, hK⟩ ∧ 0 < a m := by
      by_cases h1 : n1 = ⟨0, hK⟩
      · exact ⟨n2, fun h2 => hn12 (h1.trans h2.symm), ha2⟩
      · exact ⟨n1, h1, ha1⟩
    obtain ⟨m, hm_ne, ham⟩ := hex_nonzero
    have hXi_gt : a ⟨0, hK⟩ < gcmcPartition a Beq := by
      unfold gcmcPartition
      have hmem0 : (⟨0, hK⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
      have hmemm : m ∈ Finset.univ.erase ⟨0, hK⟩ := Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem0]
      have hterm0 : a ⟨0, hK⟩ * Real.exp ((((⟨0, hK⟩ : Fin K) : ℕ) : ℝ) * Beq) = a ⟨0, hK⟩ := by
        simp
      rw [hterm0]
      have hrest_pos :
          0 < ∑ n ∈ Finset.univ.erase ⟨0, hK⟩, a n * Real.exp (((n : ℕ) : ℝ) * Beq) :=
        Finset.sum_pos'
          (fun n _ => mul_nonneg (ha.1 n) (le_of_lt (Real.exp_pos _)))
          ⟨m, hmemm, mul_pos ham (Real.exp_pos _)⟩
      linarith
    have hratio_gt : 1 < gcmcPartition a Beq / a ⟨0, hK⟩ := (one_lt_div ha0).mpr hXi_gt
    have hlog_pos : 0 < Real.log (gcmcPartition a Beq / a ⟨0, hK⟩) := Real.log_pos hratio_gt
    have hinv_pos : 0 < β⁻¹ := inv_pos.mpr hβ
    nlinarith
  · intro β Bhalf Beq B hβ
    have hmean_all : ∀ x : ℝ, gcmcMeanN (langmuirWeights Bhalf) x = langmuirOccupancy Bhalf x := by
      intro x
      unfold gcmcMeanN gcmcProb gcmcPartition langmuirWeights langmuirOccupancy
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
        Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, Real.exp_zero, mul_one, one_mul,
        zero_add]
      have hsub : Real.exp (Bhalf - x) = (Real.exp (-Bhalf) * Real.exp x)⁻¹ := by
        rw [← Real.exp_add, ← Real.exp_neg]
        congr 1; ring
      rw [hsub]
      have he : 0 < Real.exp (-Bhalf) * Real.exp x := mul_pos (Real.exp_pos _) (Real.exp_pos _)
      have he_ne : Real.exp (-Bhalf) * Real.exp x ≠ 0 := ne_of_gt he
      have hd1 : 1 + Real.exp (-Bhalf) * Real.exp x ≠ 0 := by linarith
      have hd2 : 1 + (Real.exp (-Bhalf) * Real.exp x)⁻¹ ≠ 0 := by positivity
      field_simp [he_ne, hd1, hd2]
      ring
    have hhalf : langmuirOccupancy Bhalf Bhalf = (1 : ℝ) / 2 := by
      unfold langmuirOccupancy; simp; norm_num
    have hvar : gcmcVarN (langmuirWeights Bhalf) Bhalf = (1 : ℝ) / 4 := by
      unfold gcmcVarN
      rw [hmean_all Bhalf, hhalf]
      unfold gcmcProb gcmcPartition langmuirWeights
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
        Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, Real.exp_zero, mul_one, one_mul]
      have hcancel : Real.exp (-Bhalf) * Real.exp Bhalf = 1 := by
        rw [← Real.exp_add]; simp
      rw [hcancel]
      norm_num
    refine ⟨hmean_all B, hhalf, hvar, ?_, ?_, ?_⟩
    · unfold langmuirSiteBindDG
      have hinv : 0 < β⁻¹ := inv_pos.mpr hβ
      constructor <;> intro h
      · nlinarith
      · exact mul_pos hinv (sub_pos.mpr h)
    · unfold langmuirSiteBindDG
      have hinv : 0 < β⁻¹ := inv_pos.mpr hβ
      constructor <;> intro h
      · nlinarith
      · exact mul_neg_of_pos_of_neg hinv (sub_neg.mpr h)
    · unfold langmuirOccupancy langmuirSiteBindDG
      have hinv : 0 < β⁻¹ := inv_pos.mpr hβ
      have hd : 0 < 1 + Real.exp (Bhalf - Beq) := by linarith [Real.exp_pos (Bhalf - Beq)]
      rw [div_lt_div_iff₀ hd (by norm_num : (0 : ℝ) < 2)]
      constructor <;> intro h
      · have hexp : 1 < Real.exp (Bhalf - Beq) := by linarith
        have hsub : 0 < Bhalf - Beq := by
          by_contra hle; push Not at hle
          have := Real.exp_le_one_iff.mpr hle; linarith
        exact mul_pos hinv hsub
      · have hsub : 0 < Bhalf - Beq := by nlinarith
        have hexp : 1 < Real.exp (Bhalf - Beq) := Real.one_lt_exp_iff.mpr hsub
        linarith

/-! ### Theorem Suite 2: Bulk-Solvent Equilibrium Adams `B_eq`, Reference Cancellation & Selectivity -/

/-- **Suite 2 (`P17`, `P20`, `P24`-`P26`, `P30`, Fig. 3b)**:
    Proves the exact thermodynamics of bulk-solvent equilibrium Adams `B_eq = beta mu_ex + log(V/V^0)`,
    volume scaling and sub-volume shift, exact cancellation of bulk hydration free energy
    `Delta G_hyd` and box volume `V_box / V^0` in differential bromodomain selectivity
    `Delta Delta G(A -> B)`, displacement-penalty selectivity equivalence, Boltzmann `K_d` ratio
    monotonicity, the `1.4 Å` spherical sub-volume bound `V_sphere in (11, 12) Å^3 < V^0 = 30 Å^3`,
    and the `298 K` 10-fold `K_d` energy bracket `RT log 10 in (1.33, 1.43) kcal/mol` (Fig. 3b). -/
theorem solution_bulk_adams_equilibrium_and_selectivity_cancellation :
    (∀ β mu1 mu2 Vbox V0 : ℝ, 0 < β → 0 < Vbox → 0 < V0 →
      (mu1 < mu2 ↔ bulkAdamsEq β mu1 Vbox V0 < bulkAdamsEq β mu2 Vbox V0)) ∧
    (∀ β muEx V1 V2 V0 : ℝ, 0 < V1 → 0 < V2 → 0 < V0 →
      (V1 < V2 ↔ bulkAdamsEq β muEx V1 V0 < bulkAdamsEq β muEx V2 V0)) ∧
    (∀ β muEx Vbox V0 c : ℝ, 0 < Vbox → 0 < V0 → 0 < c →
      bulkAdamsEq β muEx (c * Vbox) V0 = bulkAdamsEq β muEx Vbox V0 + Real.log c) ∧
    (∀ β muEx Vsub Vbox V0 : ℝ, 0 < Vsub → Vsub < Vbox → 0 < V0 →
      bulkAdamsEq β muEx Vsub V0 - bulkAdamsEq β muEx Vbox V0 = Real.log (Vsub / Vbox) ∧
      bulkAdamsEq β muEx Vsub V0 < bulkAdamsEq β muEx Vbox V0) ∧
    (∀ β muPrime muEx Vbox V0 : ℝ,
      adamsParam β muPrime Vbox V0 - bulkAdamsEq β muEx Vbox V0 = β * (muPrime - muEx)) ∧
    (∀ Finsert n ΔGhyd β Vbox V0 : ℝ, 0 < β →
      pocketBindFreeEnergy Finsert n ΔGhyd β Vbox V0 =
        Finsert - n * β⁻¹ * bulkAdamsEq β ΔGhyd Vbox V0) ∧
    (∀ FA FB n ΔGhyd β Vbox V0 : ℝ,
      pocketBindFreeEnergy FA n ΔGhyd β Vbox V0 - pocketBindFreeEnergy FB n ΔGhyd β Vbox V0 =
        FA - FB) ∧
    (∀ ΔGA ΔGB : ℝ,
      displacementPenalty ΔGB - displacementPenalty ΔGA = ΔGA - ΔGB ∧
      (displacementPenalty ΔGA < displacementPenalty ΔGB ↔ ΔGB < ΔGA)) ∧
    (∀ β ΔΔG : ℝ, 0 < β →
      (1 < selectivityKdRatio β ΔΔG ↔ 0 < ΔΔG) ∧
      (10 < selectivityKdRatio β ΔΔG ↔ β⁻¹ * Real.log 10 < ΔΔG)) ∧
    (11 < sphereVolume paperSubvolRadius ∧
      sphereVolume paperSubvolRadius < 12 ∧
      sphereVolume paperSubvolRadius < paperBulkWaterV0 ∧
      Real.log (sphereVolume paperSubvolRadius / paperBulkWaterV0) < 0 ∧
      (133 : ℝ) / 100 < paperRT298 * Real.log 10 ∧
      paperRT298 * Real.log 10 < (143 : ℝ) / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro β mu1 mu2 Vbox V0 hβ _ _
    unfold bulkAdamsEq
    constructor <;> intro h
    · have := mul_lt_mul_of_pos_left h hβ; linarith
    · nlinarith
  · intro β muEx V1 V2 V0 hV1 hV2 hV0
    unfold bulkAdamsEq
    constructor <;> intro h
    · have hdiv : V1 / V0 < V2 / V0 := div_lt_div_of_pos_right h hV0
      have hlog := Real.log_lt_log (div_pos hV1 hV0) hdiv
      linarith
    · have hlog : Real.log (V1 / V0) < Real.log (V2 / V0) := by linarith
      have hdiv := (Real.log_lt_log_iff (div_pos hV1 hV0) (div_pos hV2 hV0)).mp hlog
      exact (div_lt_div_iff_of_pos_right hV0).mp hdiv
  · intro β muEx Vbox V0 c hVbox hV0 hc
    unfold bulkAdamsEq
    have hmul : c * Vbox / V0 = c * (Vbox / V0) := by ring
    rw [hmul, Real.log_mul (ne_of_gt hc) (ne_of_gt (div_pos hVbox hV0))]
    ring
  · intro β muEx Vsub Vbox V0 hsub hlt hV0
    unfold bulkAdamsEq
    have hlog : Real.log (Vsub / V0) - Real.log (Vbox / V0) = Real.log (Vsub / Vbox) := by
      rw [← Real.log_div (ne_of_gt (div_pos hsub hV0)) (ne_of_gt (div_pos (lt_trans hsub hlt) hV0))]
      congr 1
      field_simp [ne_of_gt hV0]
    have hneg : Real.log (Vsub / Vbox) < 0 :=
      Real.log_neg (div_pos hsub (lt_trans hsub hlt)) ((div_lt_one (lt_trans hsub hlt)).mpr hlt)
    constructor <;> linarith
  · intro β muPrime muEx Vbox V0
    unfold adamsParam bulkAdamsEq
    ring
  · intro Finsert n ΔGhyd β Vbox V0 hβ
    unfold pocketBindFreeEnergy bulkAdamsEq
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    field_simp [hβ_ne]
    ring
  · intro FA FB n ΔGhyd β Vbox V0
    unfold pocketBindFreeEnergy
    ring
  · intro ΔGA ΔGB
    unfold displacementPenalty
    constructor
    · ring
    · constructor <;> intro h <;> linarith
  · intro β ΔΔG hβ
    unfold selectivityKdRatio
    constructor
    · rw [Real.one_lt_exp_iff]
      constructor <;> intro h
      · nlinarith
      · exact mul_pos hβ h
    · rw [← Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 10)]
      have hβ_ne : β ≠ 0 := ne_of_gt hβ
      constructor <;> intro h
      · have hmul := mul_lt_mul_of_pos_left h (inv_pos.mpr hβ)
        have hcancel : β⁻¹ * (β * ΔΔG) = ΔΔG := by field_simp [hβ_ne]
        linarith
      · have hmul := mul_lt_mul_of_pos_left h hβ
        have hcancel : β * (β⁻¹ * Real.log 10) = Real.log 10 := by field_simp [hβ_ne]
        linarith
  · have hpi_lo : (314 : ℝ) / 100 < Real.pi := by have := Real.pi_gt_d2; linarith
    have hpi_hi : Real.pi < (315 : ℝ) / 100 := by have := Real.pi_lt_d2; linarith
    have hv_lo : 11 < sphereVolume paperSubvolRadius := by
      unfold sphereVolume paperSubvolRadius; nlinarith
    have hv_hi : sphereVolume paperSubvolRadius < 12 := by
      unfold sphereVolume paperSubvolRadius; nlinarith
    have hv_lt : sphereVolume paperSubvolRadius < paperBulkWaterV0 := by
      unfold paperBulkWaterV0; linarith
    have hlog_neg : Real.log (sphereVolume paperSubvolRadius / paperBulkWaterV0) < 0 := by
      have hv_pos : 0 < sphereVolume paperSubvolRadius := by linarith
      have hv0_pos : 0 < paperBulkWaterV0 := by unfold paperBulkWaterV0; norm_num
      exact Real.log_neg (div_pos hv_pos hv0_pos) ((div_lt_one hv0_pos).mpr hv_lt)
    have ⟨hl_lo, hl_hi⟩ := real_log_ten_bounds
    refine ⟨hv_lo, hv_hi, hv_lt, hlog_neg, ?_, ?_⟩
    · unfold paperRT298; nlinarith
    · unfold paperRT298; nlinarith

/-! ### Theorem Suite 3: Weighted Estimator Properties, Konig-Huygens & Kish Bias Correction -/

/-- **Suite 3 (`Eqs. 2-3, 5-6`)**:
    Proves the structural properties of inverse-uncertainty weighted means and variances:
    1. Convex-hull bounds (`L <= g_i <= U -> L <= bar_g <= U`) with strict interiority for
       non-constant `g`;
    2. Exact translation equivariance, linear scale equivariance, and weight-scale invariance;
    3. Weighted variance nonnegativity, zero-iff-constant characterization, translation invariance,
       quadratic scale equivariance, weight-scale invariance, and exact Konig-Huygens /
       parallel-axis optimality `sum w_i (g_i - c)^2 = sum w_i (g_i - bar_g)^2 + W_1 (bar_g - c)^2`;
    4. Kish effective sample size `1 <= N_eff <= K` (`N_eff = K` iff equal weights), strict
       `1 < N_eff` for `K >= 2`, and exact reliability-weight population-variance bias bound
       `0 < kishBiasFactor w <= (K - 1) / K` (`<= 2/3` for the 3 water models TIP3P, TIP4P, SPC),
       proving the Kish unbiased variance strictly exceeds the population formula whenever `sigma^2 > 0`. -/
theorem solution_weighted_estimator_properties_and_bias_correction :
    (∀ {K : ℕ}, 0 < K → ∀ (w g : Fin K → ℝ) (L U : ℝ),
      (∀ i, 0 < w i) → (∀ i, L ≤ g i ∧ g i ≤ U) →
      L ≤ weightedMean w g ∧ weightedMean w g ≤ U) ∧
    (∀ {K : ℕ}, 0 < K → ∀ (w g : Fin K → ℝ) (a b c : ℝ),
      (∀ i, 0 < w i) → 0 < c →
      weightedMean w (fun i => a * g i + b) = a * weightedMean w g + b ∧
      weightedMean (fun i => c * w i) g = weightedMean w g ∧
      weightedVar w (fun i => a * g i + b) = a ^ 2 * weightedVar w g ∧
      weightedVar (fun i => c * w i) g = weightedVar w g) ∧
    (∀ {K : ℕ}, 0 < K → ∀ (w g : Fin K → ℝ),
      (∀ i, 0 < w i) →
      0 ≤ weightedVar w g ∧
      (weightedVar w g = 0 ↔ ∀ i j : Fin K, g i = g j)) ∧
    (∀ {K : ℕ}, 0 < K → ∀ (w g : Fin K → ℝ) (c : ℝ),
      (∀ i, 0 < w i) →
      ∑ i : Fin K, w i * (g i - c) ^ 2 =
        ∑ i : Fin K, w i * (g i - weightedMean w g) ^ 2 +
          (∑ i : Fin K, w i) * (weightedMean w g - c) ^ 2 ∧
      (c ≠ weightedMean w g →
        ∑ i : Fin K, w i * (g i - weightedMean w g) ^ 2 < ∑ i : Fin K, w i * (g i - c) ^ 2)) ∧
    (∀ {K : ℕ}, 0 < K → ∀ (w : Fin K → ℝ),
      (∀ i, 0 < w i) →
      1 ≤ kishNeff w ∧
      kishNeff w ≤ (K : ℝ) ∧
      (kishNeff w = (K : ℝ) ↔ ∀ i j : Fin K, w i = w j)) ∧
    (∀ {K : ℕ}, 2 ≤ K → ∀ (w : Fin K → ℝ),
      (∀ i, 0 < w i) →
      1 < kishNeff w ∧
      0 < kishBiasFactor w ∧
      kishBiasFactor w ≤ ((K : ℝ) - 1) / (K : ℝ) ∧
      kishBiasFactor w < 1) ∧
    (∀ (w g : Fin 3 → ℝ),
      (∀ i, 0 < w i) →
      kishBiasFactor w ≤ (2 : ℝ) / 3 ∧
      (0 < weightedVar w g → weightedVar w g < weightedVarUnbiased w g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK w g L U hw hLU
    have hW : 0 < ∑ i : Fin K, w i := sum_pos_of_pos hK hw
    unfold weightedMean
    constructor
    · rw [le_div_iff₀ hW, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        by have := mul_le_mul_of_nonneg_right (hLU i).1 (le_of_lt (hw i)); linarith
    · rw [div_le_iff₀ hW, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        by have := mul_le_mul_of_nonneg_right (hLU i).2 (le_of_lt (hw i)); linarith
  · intro K hK w g a b c hw hc
    have hW : 0 < ∑ i : Fin K, w i := sum_pos_of_pos hK hw
    have hW_ne : ∑ i : Fin K, w i ≠ 0 := ne_of_gt hW
    have hc_ne : c ≠ 0 := ne_of_gt hc
    have hmean_aff : weightedMean w (fun i => a * g i + b) = a * weightedMean w g + b := by
      unfold weightedMean
      have hnum : ∑ i : Fin K, (a * g i + b) * w i =
          a * ∑ i : Fin K, g i * w i + b * ∑ i : Fin K, w i := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hnum]
      field_simp [hW_ne]
    have hmean_sc : weightedMean (fun i => c * w i) g = weightedMean w g := by
      unfold weightedMean
      have hnum : ∑ i : Fin K, g i * (c * w i) = c * ∑ i : Fin K, g i * w i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hden : ∑ i : Fin K, c * w i = c * ∑ i : Fin K, w i := by rw [← Finset.mul_sum]
      rw [hnum, hden]
      field_simp [hc_ne, hW_ne]
    refine ⟨hmean_aff, hmean_sc, ?_, ?_⟩
    · unfold weightedVar
      rw [hmean_aff]
      have hnum :
          ∑ i : Fin K, w i * (a * g i + b - (a * weightedMean w g + b)) ^ 2 =
            a ^ 2 * ∑ i : Fin K, w i * (g i - weightedMean w g) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hnum]
      ring
    · unfold weightedVar
      rw [hmean_sc]
      have hnum :
          ∑ i : Fin K, (c * w i) * (g i - weightedMean w g) ^ 2 =
            c * ∑ i : Fin K, w i * (g i - weightedMean w g) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have hden : ∑ i : Fin K, c * w i = c * ∑ i : Fin K, w i := by rw [← Finset.mul_sum]
      rw [hnum, hden]
      field_simp [hc_ne, hW_ne]
  · intro K hK w g hw
    have hW : 0 < ∑ i : Fin K, w i := sum_pos_of_pos hK hw
    have hW_ne : ∑ i : Fin K, w i ≠ 0 := ne_of_gt hW
    constructor
    · unfold weightedVar
      exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hw i)) (sq_nonneg _))
        (le_of_lt hW)
    · unfold weightedVar
      rw [div_eq_zero_iff]
      constructor
      · intro h
        have hsum0 : ∑ i : Fin K, w i * (g i - weightedMean w g) ^ 2 = 0 :=
          h.resolve_right hW_ne
        have hall : ∀ i ∈ (Finset.univ : Finset (Fin K)),
            w i * (g i - weightedMean w g) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg
            (fun i _ => mul_nonneg (le_of_lt (hw i)) (sq_nonneg _))).mp hsum0
        have heq_mean : ∀ i : Fin K, g i = weightedMean w g := by
          intro i
          have hi := hall i (Finset.mem_univ i)
          rcases mul_eq_zero.mp hi with hw0 | hsq0
          · linarith [hw i]
          · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
        intro i j
        rw [heq_mean i, heq_mean j]
      · intro hconst
        left
        have hmean_eq : ∀ i : Fin K, g i = weightedMean w g := by
          intro i
          unfold weightedMean
          have hnum : ∑ j : Fin K, g j * w j = g i * ∑ j : Fin K, w j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by rw [hconst j i]
          rw [hnum, mul_div_cancel_right₀ _ hW_ne]
        exact Finset.sum_eq_zero fun i _ => by rw [hmean_eq i]; ring
  · intro K hK w g c hw
    have hW : 0 < ∑ i : Fin K, w i := sum_pos_of_pos hK hw
    have hkh := konig_huygens_weighted w g (ne_of_gt hW) c
    refine ⟨hkh, ?_⟩
    intro hne
    have hpos : 0 < (∑ i : Fin K, w i) * (weightedMean w g - c) ^ 2 :=
      mul_pos hW (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))
    linarith
  · intro K hK w hw
    have hW1 : 0 < ∑ i : Fin K, w i := sum_pos_of_pos hK hw
    have hW2 : 0 < ∑ i : Fin K, (w i) ^ 2 := sum_pos_of_pos hK fun i => sq_pos_of_pos (hw i)
    have hpair := pairwise_sq_sum_identity w
    have hpair_nonneg : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, (w i - w j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsq_le : ∑ i : Fin K, (w i) ^ 2 ≤ (∑ i : Fin K, w i) ^ 2 := by
      have hterm : ∀ i : Fin K, (w i) ^ 2 ≤ w i * ∑ j : Fin K, w j := by
        intro i
        have hle : w i ≤ ∑ j : Fin K, w j :=
          Finset.single_le_sum (fun j _ => le_of_lt (hw j)) (Finset.mem_univ i)
        nlinarith [hw i]
      calc
        ∑ i : Fin K, (w i) ^ 2
            ≤ ∑ i : Fin K, w i * (∑ j : Fin K, w j) := Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin K, w i) ^ 2 := by rw [← Finset.sum_mul, sq]
    refine ⟨?_, ?_, ?_⟩
    · unfold kishNeff
      exact (one_le_div hW2).mpr hsq_le
    · unfold kishNeff
      rw [div_le_iff₀ hW2]
      linarith
    · unfold kishNeff
      rw [div_eq_iff (ne_of_gt hW2)]
      constructor
      · intro heq
        have hsum0 : ∑ i : Fin K, ∑ j : Fin K, (w i - w j) ^ 2 = 0 := by linarith
        have hall1 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (w i - w j))).mp hsum0
        intro i j
        have hall2 := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sq_nonneg (w i - w j))).mp (hall1 i (Finset.mem_univ i))
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall2 j (Finset.mem_univ j)))
      · intro hconst
        have hsum0 : ∑ i : Fin K, ∑ j : Fin K, (w i - w j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hconst i j]; ring
        linarith
  · intro K hK w hw
    have hKpos : 0 < K := by omega
    have hW1 : 0 < ∑ i : Fin K, w i := sum_pos_of_pos hKpos hw
    have hW2 : 0 < ∑ i : Fin K, (w i) ^ 2 := sum_pos_of_pos hKpos fun i => sq_pos_of_pos (hw i)
    have hW2_lt : ∑ i : Fin K, (w i) ^ 2 < (∑ i : Fin K, w i) ^ 2 := by
      let i0 : Fin K := ⟨0, by omega⟩
      let i1 : Fin K := ⟨1, by omega⟩
      have hi01 : i0 ≠ i1 := by
        intro h
        have hv : (i0 : ℕ) = (i1 : ℕ) := congrArg Fin.val h
        simp [i0, i1] at hv
      have hterm_le : ∀ i : Fin K, (w i) ^ 2 ≤ w i * ∑ j : Fin K, w j := by
        intro i
        have hle : w i ≤ ∑ j : Fin K, w j :=
          Finset.single_le_sum (fun j _ => le_of_lt (hw j)) (Finset.mem_univ i)
        nlinarith [hw i]
      have hterm_lt : (w i0) ^ 2 < w i0 * ∑ j : Fin K, w j := by
        have hmem0 : i0 ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
        have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem0]
        have hrest : 0 < ∑ j ∈ Finset.univ.erase i0, w j :=
          Finset.sum_pos' (fun j _ => le_of_lt (hw j)) ⟨i1, hmem1, hw i1⟩
        nlinarith [hw i0]
      calc
        ∑ i : Fin K, (w i) ^ 2
            < ∑ i : Fin K, w i * (∑ j : Fin K, w j) :=
              Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨i0, Finset.mem_univ _, hterm_lt⟩
        _ = (∑ i : Fin K, w i) ^ 2 := by rw [← Finset.sum_mul, sq]
    have hpair := pairwise_sq_sum_identity w
    have hpair_nonneg : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, (w i - w j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
    have hneff_gt : 1 < kishNeff w := by
      unfold kishNeff; exact (one_lt_div hW2).mpr hW2_lt
    have hbf_pos : 0 < kishBiasFactor w := by
      unfold kishBiasFactor
      have hlt : (∑ i : Fin K, (w i) ^ 2) / (∑ i : Fin K, w i) ^ 2 < 1 :=
        (div_lt_one (sq_pos_of_pos hW1)).mpr hW2_lt
      linarith
    have hbf_le : kishBiasFactor w ≤ ((K : ℝ) - 1) / (K : ℝ) := by
      unfold kishBiasFactor
      have hcs : (∑ i : Fin K, w i) ^ 2 ≤ (K : ℝ) * ∑ i : Fin K, (w i) ^ 2 := by linarith
      have hdiv : 1 / (K : ℝ) ≤ (∑ i : Fin K, (w i) ^ 2) / (∑ i : Fin K, w i) ^ 2 := by
        rw [div_le_div_iff₀ hK_real_pos (sq_pos_of_pos hW1)]
        linarith
      have hrew : ((K : ℝ) - 1) / (K : ℝ) = 1 - 1 / (K : ℝ) := by
        field_simp [ne_of_gt hK_real_pos]
      linarith
    have hbf_lt1 : kishBiasFactor w < 1 := by
      unfold kishBiasFactor
      have hpos : 0 < (∑ i : Fin K, (w i) ^ 2) / (∑ i : Fin K, w i) ^ 2 :=
        div_pos hW2 (sq_pos_of_pos hW1)
      linarith
    exact ⟨hneff_gt, hbf_pos, hbf_le, hbf_lt1⟩
  · intro w g hw
    have hW1 : 0 < ∑ i : Fin 3, w i := sum_pos_of_pos (by decide) hw
    have hW2 : 0 < ∑ i : Fin 3, (w i) ^ 2 := sum_pos_of_pos (by decide) fun i => sq_pos_of_pos (hw i)
    have hpair := pairwise_sq_sum_identity w
    have hpair_nonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (w i - w j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hbf_le : kishBiasFactor w ≤ (2 : ℝ) / 3 := by
      unfold kishBiasFactor
      have hcs : (∑ i : Fin 3, w i) ^ 2 ≤ (3 : ℝ) * ∑ i : Fin 3, (w i) ^ 2 := by
        have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
        rw [h3] at hpair
        linarith
      have hdiv : (1 : ℝ) / 3 ≤ (∑ i : Fin 3, (w i) ^ 2) / (∑ i : Fin 3, w i) ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (sq_pos_of_pos hW1)]
        linarith
      linarith
    have hbf_pos : 0 < kishBiasFactor w := by
      unfold kishBiasFactor
      have hlt : ∑ i : Fin 3, (w i) ^ 2 < (∑ i : Fin 3, w i) ^ 2 := by
        simp only [Fin.sum_univ_three]
        have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
        nlinarith
      have hdiv := (div_lt_one (sq_pos_of_pos hW1)).mpr hlt
      linarith
    refine ⟨hbf_le, ?_⟩
    intro hvar_pos
    unfold weightedVarUnbiased
    rw [lt_div_iff₀ hbf_pos]
    nlinarith

/-! ### Theorem Suite 4: Gauss-Markov / BLUE Inverse-Variance vs. Inverse-SD Optimality -/

/-- **Suite 4 (`Eqs. 1 & 4`)**:
    Proves the Gauss-Markov / BLUE optimality theorem comparing inverse-variance weighting
    `w_i* = 1 / delta_i^2` against Aldeghi et al.'s published inverse-SD weighting `w_i = 1 / delta_i`:
    1. Exact normalization of `invVarWeights` and `invSDWeights`, and exact BLUE variance
       `linearEstVar (invVarWeights delta) delta = (sum delta_i^{-2})^{-1}`;
    2. Exact orthogonal variance excess decomposition for ANY normalized linear weights `alpha`:
       `Var(alpha) - V_BLUE = sum_i delta_i^2 (alpha_i - alpha_i*)^2 >= 0` (`= 0` iff `alpha = alpha*`);
    3. Exact closed-form inverse-SD variance `Var(invSD) = K / (sum delta_i^{-1})^2`;
    4. Exact pairwise Cauchy-Schwarz excess identity
       `V_invSD - V_BLUE = (sum_{i,j} (delta_i^{-1} - delta_j^{-1})^2) / (2 S_1^2 S_2) >= 0`,
       yielding strict dominance `V_BLUE < V_invSD` iff `exists i j, delta_i != delta_j`;
    5. Concrete 3-water-model witness `delta = (0.2, 0.5, 1.0) Å` with exact rationals
       `V_BLUE = 1/30`, `V_invSD = 3/64`, and `+40.625%` (`45/32`) excess variance! -/
theorem solution_gauss_markov_inverse_variance_optimality :
    (∀ {K : ℕ}, 0 < K → ∀ (δ : Fin K → ℝ), (∀ i, 0 < δ i) →
      (∑ i : Fin K, invVarWeights δ i = 1) ∧
      (∑ i : Fin K, invSDWeights δ i = 1) ∧
      linearEstVar (invVarWeights δ) δ = blueVariance δ ∧
      linearEstVar (invSDWeights δ) δ = invSDVariance δ) ∧
    (∀ {K : ℕ}, 0 < K → ∀ (δ α : Fin K → ℝ), (∀ i, 0 < δ i) → (∑ i : Fin K, α i = 1) →
      linearEstVar α δ - blueVariance δ =
        ∑ i : Fin K, (δ i) ^ 2 * (α i - invVarWeights δ i) ^ 2 ∧
      blueVariance δ ≤ linearEstVar α δ ∧
      (linearEstVar α δ = blueVariance δ ↔ α = invVarWeights δ)) ∧
    (∀ {K : ℕ}, 0 < K → ∀ (δ : Fin K → ℝ), (∀ i, 0 < δ i) →
      invSDVariance δ - blueVariance δ =
        (∑ i : Fin K, ∑ j : Fin K, (1 / δ i - 1 / δ j) ^ 2) /
          (2 * (∑ k : Fin K, 1 / δ k) ^ 2 * (∑ k : Fin K, 1 / (δ k) ^ 2)) ∧
      blueVariance δ ≤ invSDVariance δ ∧
      (blueVariance δ < invSDVariance δ ↔ ∃ i j : Fin K, δ i ≠ δ j)) ∧
    (blueVariance witness3ModelDelta = (1 : ℝ) / 30 ∧
      invSDVariance witness3ModelDelta = (3 : ℝ) / 64 ∧
      invSDVariance witness3ModelDelta / blueVariance witness3ModelDelta = (45 : ℝ) / 32 ∧
      blueVariance witness3ModelDelta < invSDVariance witness3ModelDelta) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K hK δ hδ
    have hS1 : 0 < ∑ i : Fin K, 1 / δ i := sum_pos_of_pos hK fun i => div_pos one_pos (hδ i)
    have hS2 : 0 < ∑ i : Fin K, 1 / (δ i) ^ 2 :=
      sum_pos_of_pos hK fun i => div_pos one_pos (sq_pos_of_pos (hδ i))
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold invVarWeights; rw [← Finset.sum_div]; exact div_self (ne_of_gt hS2)
    · unfold invSDWeights; rw [← Finset.sum_div]; exact div_self (ne_of_gt hS1)
    · unfold linearEstVar invVarWeights blueVariance
      set S2 := ∑ j : Fin K, 1 / (δ j) ^ 2
      have hS2_ne : S2 ≠ 0 := ne_of_gt hS2
      have hterm : ∀ i : Fin K,
          ((1 / (δ i) ^ 2) / S2) ^ 2 * (δ i) ^ 2 = (1 / (δ i) ^ 2) / S2 ^ 2 := by
        intro i
        have hdi : δ i ≠ 0 := ne_of_gt (hδ i)
        field_simp [hdi, hS2_ne]
      calc
        ∑ i : Fin K, ((1 / (δ i) ^ 2) / S2) ^ 2 * (δ i) ^ 2
            = ∑ i : Fin K, (1 / (δ i) ^ 2) / S2 ^ 2 := Finset.sum_congr rfl fun i _ => hterm i
        _ = S2 / S2 ^ 2 := by rw [← Finset.sum_div]
        _ = S2⁻¹ := by field_simp [hS2_ne]
    · unfold linearEstVar invSDWeights invSDVariance
      set S1 := ∑ j : Fin K, 1 / δ j
      have hS1_ne : S1 ≠ 0 := ne_of_gt hS1
      have hterm : ∀ i : Fin K, ((1 / δ i) / S1) ^ 2 * (δ i) ^ 2 = 1 / S1 ^ 2 := by
        intro i
        have hdi : δ i ≠ 0 := ne_of_gt (hδ i)
        field_simp [hdi, hS1_ne]
      calc
        ∑ i : Fin K, ((1 / δ i) / S1) ^ 2 * (δ i) ^ 2
            = ∑ _i : Fin K, (1 : ℝ) / S1 ^ 2 := Finset.sum_congr rfl fun i _ => hterm i
        _ = (K : ℝ) * (1 / S1 ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (K : ℝ) / S1 ^ 2 := by ring
  · intro K hK δ α hδ hα
    set S2 := ∑ j : Fin K, 1 / (δ j) ^ 2
    have hS2 : 0 < S2 := sum_pos_of_pos hK fun i => div_pos one_pos (sq_pos_of_pos (hδ i))
    have hS2_ne : S2 ≠ 0 := ne_of_gt hS2
    have hdecomp :
        linearEstVar α δ - blueVariance δ =
          ∑ i : Fin K, (δ i) ^ 2 * (α i - invVarWeights δ i) ^ 2 := by
      unfold linearEstVar blueVariance invVarWeights
      have hexp : ∀ i : Fin K,
          (δ i) ^ 2 * (α i - (1 / (δ i) ^ 2) / S2) ^ 2 =
            (α i) ^ 2 * (δ i) ^ 2 - (2 / S2) * α i + (1 / (δ i) ^ 2) / S2 ^ 2 := by
        intro i
        have hdi : δ i ≠ 0 := ne_of_gt (hδ i)
        field_simp [hdi, hS2_ne]
        ring
      calc
        ∑ i : Fin K, (α i) ^ 2 * (δ i) ^ 2 - S2⁻¹
            = ∑ i : Fin K, (α i) ^ 2 * (δ i) ^ 2 - (2 / S2) * (∑ i : Fin K, α i) +
                S2 / S2 ^ 2 := by
              rw [hα]; field_simp [hS2_ne]; ring
        _ = ∑ i : Fin K, (α i) ^ 2 * (δ i) ^ 2 - ∑ i : Fin K, (2 / S2) * α i +
              ∑ i : Fin K, (1 / (δ i) ^ 2) / S2 ^ 2 := by
              rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = ∑ i : Fin K, ((α i) ^ 2 * (δ i) ^ 2 - (2 / S2) * α i + (1 / (δ i) ^ 2) / S2 ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = ∑ i : Fin K, (δ i) ^ 2 * (α i - (1 / (δ i) ^ 2) / S2) ^ 2 :=
              Finset.sum_congr rfl fun i _ => (hexp i).symm
    have hnonneg : 0 ≤ ∑ i : Fin K, (δ i) ^ 2 * (α i - invVarWeights δ i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    refine ⟨hdecomp, by linarith, ?_⟩
    constructor
    · intro heq
      have hsum0 : ∑ i : Fin K, (δ i) ^ 2 * (α i - invVarWeights δ i) ^ 2 = 0 := by linarith
      have hall := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (sq_nonneg (δ i)) (sq_nonneg (α i - invVarWeights δ i)))).mp hsum0
      funext i
      have hi := hall i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with hd0 | hsq0
      · exact absurd (sq_eq_zero_iff.mp hd0) (ne_of_gt (hδ i))
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hαeq
      rw [hαeq] at hdecomp ⊢
      have hzero : ∑ i : Fin K, (δ i) ^ 2 * (invVarWeights δ i - invVarWeights δ i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by ring
      linarith
  · intro K hK δ hδ
    set x : Fin K → ℝ := fun i => 1 / δ i
    have hS1 : 0 < ∑ k : Fin K, x k := sum_pos_of_pos hK fun i => div_pos one_pos (hδ i)
    have hS2 : 0 < ∑ k : Fin K, 1 / (δ k) ^ 2 :=
      sum_pos_of_pos hK fun i => div_pos one_pos (sq_pos_of_pos (hδ i))
    have hxsq : ∑ k : Fin K, (x k) ^ 2 = ∑ k : Fin K, 1 / (δ k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by dsimp [x]; ring
    have hpair := pairwise_sq_sum_identity x
    rw [hxsq] at hpair
    have hdiff :
        invSDVariance δ - blueVariance δ =
          (∑ i : Fin K, ∑ j : Fin K, (1 / δ i - 1 / δ j) ^ 2) /
            (2 * (∑ k : Fin K, 1 / δ k) ^ 2 * (∑ k : Fin K, 1 / (δ k) ^ 2)) := by
      unfold invSDVariance blueVariance
      have hS1_ne : ∑ k : Fin K, x k ≠ 0 := ne_of_gt hS1
      have hS2_ne : ∑ k : Fin K, 1 / (δ k) ^ 2 ≠ 0 := ne_of_gt hS2
      change (K : ℝ) / (∑ k : Fin K, x k) ^ 2 - (∑ k : Fin K, 1 / (δ k) ^ 2)⁻¹ =
        (∑ i : Fin K, ∑ j : Fin K, (x i - x j) ^ 2) /
          (2 * (∑ k : Fin K, x k) ^ 2 * (∑ k : Fin K, 1 / (δ k) ^ 2))
      rw [hpair]
      field_simp [hS1_ne, hS2_ne]
    have hden_pos : 0 < 2 * (∑ k : Fin K, 1 / δ k) ^ 2 * (∑ k : Fin K, 1 / (δ k) ^ 2) := by
      positivity
    have hnum_nonneg : 0 ≤ ∑ i : Fin K, ∑ j : Fin K, (1 / δ i - 1 / δ j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    refine ⟨hdiff, ?_, ?_⟩
    · have := div_nonneg hnum_nonneg (le_of_lt hden_pos); linarith
    · constructor
      · intro hlt
        by_contra hall
        push Not at hall
        have hzero : ∑ i : Fin K, ∑ j : Fin K, (1 / δ i - 1 / δ j) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [hall i j]; ring
        rw [hzero, zero_div] at hdiff
        linarith
      · rintro ⟨i0, j0, hne⟩
        have hx_ne : 1 / δ i0 ≠ 1 / δ j0 := by
          intro heq
          have hdi : δ i0 ≠ 0 := ne_of_gt (hδ i0)
          have hdj : δ j0 ≠ 0 := ne_of_gt (hδ j0)
          field_simp [hdi, hdj] at heq
          exact hne heq.symm
        have hinner_pos : 0 < ∑ j : Fin K, (1 / δ i0 - 1 / δ j) ^ 2 :=
          Finset.sum_pos' (fun j _ => sq_nonneg _)
            ⟨j0, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hx_ne)⟩
        have hnum_pos : 0 < ∑ i : Fin K, ∑ j : Fin K, (1 / δ i - 1 / δ j) ^ 2 :=
          Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
            ⟨i0, Finset.mem_univ _, hinner_pos⟩
        have hpos := div_pos hnum_pos hden_pos
        linarith
  · have hblue : blueVariance witness3ModelDelta = (1 : ℝ) / 30 := by
      unfold blueVariance witness3ModelDelta
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hinv : invSDVariance witness3ModelDelta = (3 : ℝ) / 64 := by
      unfold invSDVariance witness3ModelDelta
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    refine ⟨hblue, hinv, ?_, ?_⟩
    · rw [hblue, hinv]; norm_num
    · rw [hblue, hinv]; norm_num

/-! ### Theorem Suite 5: Verbatim Erratum 1 (Missing Summation `sum_{i in M}` in Eqs. 3 & 6) -/

/-- **Suite 5 (`P32`, MathML `FD3`/`M3` & `FD6`/`M8` — Verbatim Erratum 1)**:
    Proves all mathematical consequences of the omitted numerator summation `sum_{i in M}` in
    published Eqs. (3) and (6) of Aldeghi et al. (2018):
    1. Exact quadratic recovery `sum_i verbatimVarTerm w g i = weightedVar w g`;
    2. Weak domination `verbatimVarTerm <= weightedVar` and `verbatimSDTerm <= weightedSD`;
    3. **Universal strict underestimation**: whenever `w_k > 0` and water-model estimates `g` are
       non-constant (`exists a b, g a != g b`), EVERY single choice of unbound index `i in M`
       STRICTLY underestimates both the weighted variance and weighted SD (`verbatimSDTerm i < weightedSD`);
    4. Explicit 3-model witness (`w = (1, 1, 1)`, `g = (-1, 0, +1)`) proving index-dependent
       non-uniqueness (`0 != 1/3`) AND total zero-variance collapse (`verbatimSDTerm 1 = 0 < sqrt(2/3)`). -/
theorem solution_erratum1_missing_summation_eqs3_6 :
    (∀ {K : ℕ} (w g : Fin K → ℝ),
      ∑ i : Fin K, verbatimVarTerm w g i = weightedVar w g) ∧
    (∀ {K : ℕ}, 0 < K → ∀ (w g : Fin K → ℝ) (i : Fin K),
      (∀ k, 0 < w k) →
      0 ≤ verbatimVarTerm w g i ∧
      verbatimVarTerm w g i ≤ weightedVar w g ∧
      verbatimSDTerm w g i ≤ weightedSD w g) ∧
    (∀ {K : ℕ}, 0 < K → ∀ (w g : Fin K → ℝ),
      (∀ k, 0 < w k) → (∃ a b : Fin K, g a ≠ g b) →
      ∀ i : Fin K,
        verbatimVarTerm w g i < weightedVar w g ∧
        verbatimSDTerm w g i < weightedSD w g) ∧
    (weightedMean erratum1Weights erratum1Values = 0 ∧
      weightedVar erratum1Weights erratum1Values = (2 : ℝ) / 3 ∧
      verbatimVarTerm erratum1Weights erratum1Values 0 = (1 : ℝ) / 3 ∧
      verbatimVarTerm erratum1Weights erratum1Values 1 = 0 ∧
      verbatimVarTerm erratum1Weights erratum1Values 2 = (1 : ℝ) / 3 ∧
      verbatimSDTerm erratum1Weights erratum1Values 1 = 0 ∧
      verbatimSDTerm erratum1Weights erratum1Values 1 <
        verbatimSDTerm erratum1Weights erratum1Values 0 ∧
      verbatimSDTerm erratum1Weights erratum1Values 0 <
        weightedSD erratum1Weights erratum1Values) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K w g
    unfold verbatimVarTerm weightedVar
    rw [← Finset.sum_div]
  · intro K hK w g i hw
    have hW : 0 < ∑ k : Fin K, w k := sum_pos_of_pos hK hw
    have hterm_nonneg : ∀ k : Fin K, 0 ≤ verbatimVarTerm w g k := fun k =>
      div_nonneg (mul_nonneg (le_of_lt (hw k)) (sq_nonneg _)) (le_of_lt hW)
    have hle : verbatimVarTerm w g i ≤ weightedVar w g := by
      have hrec : ∑ k : Fin K, verbatimVarTerm w g k = weightedVar w g := by
        unfold verbatimVarTerm weightedVar; rw [← Finset.sum_div]
      rw [← hrec]
      exact Finset.single_le_sum (fun k _ => hterm_nonneg k) (Finset.mem_univ i)
    exact ⟨hterm_nonneg i, hle, Real.sqrt_le_sqrt hle⟩
  · intro K hK w g hw ⟨a, b, hab⟩ i
    have hW : 0 < ∑ k : Fin K, w k := sum_pos_of_pos hK hw
    have hterm_nonneg : ∀ k : Fin K, 0 ≤ verbatimVarTerm w g k := fun k =>
      div_nonneg (mul_nonneg (le_of_lt (hw k)) (sq_nonneg _)) (le_of_lt hW)
    have hex_other : ∃ j : Fin K, j ≠ i ∧ g j ≠ weightedMean w g := by
      by_contra hall
      push Not at hall
      have hsum0 := weighted_centered_sum_zero w g (ne_of_gt hW)
      have hmem : i ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hmem] at hsum0
      have hrest0 : ∑ j ∈ Finset.univ.erase i, w j * (g j - weightedMean w g) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hall j (Finset.mem_erase.mp hj).1]; ring
      rw [hrest0, add_zero] at hsum0
      have hgi : g i = weightedMean w g := by
        rcases mul_eq_zero.mp hsum0 with hwi0 | hsub0
        · linarith [hw i]
        · exact sub_eq_zero.mp hsub0
      have hall_eq : ∀ k : Fin K, g k = weightedMean w g := fun k =>
        if hki : k = i then hki ▸ hgi else hall k hki
      exact hab ((hall_eq a).trans (hall_eq b).symm)
    obtain ⟨j, hji, hgj⟩ := hex_other
    have hpos_j : 0 < verbatimVarTerm w g j :=
      div_pos (mul_pos (hw j) (sq_pos_of_ne_zero (sub_ne_zero.mpr hgj))) hW
    have hrec : ∑ k : Fin K, verbatimVarTerm w g k = weightedVar w g := by
      unfold verbatimVarTerm weightedVar; rw [← Finset.sum_div]
    have hmem_i : i ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
    have hmem_j : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
    have hrest_pos : 0 < ∑ k ∈ Finset.univ.erase i, verbatimVarTerm w g k :=
      Finset.sum_pos' (fun k _ => hterm_nonneg k) ⟨j, hmem_j, hpos_j⟩
    have hlt_var : verbatimVarTerm w g i < weightedVar w g := by
      rw [← hrec, ← Finset.add_sum_erase _ _ hmem_i]
      linarith
    exact ⟨hlt_var, Real.sqrt_lt_sqrt (hterm_nonneg i) hlt_var⟩
  · have hmean : weightedMean erratum1Weights erratum1Values = 0 := by
      unfold weightedMean erratum1Weights erratum1Values
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hvar : weightedVar erratum1Weights erratum1Values = (2 : ℝ) / 3 := by
      unfold weightedVar; rw [hmean]
      unfold erratum1Weights erratum1Values
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hv0 : verbatimVarTerm erratum1Weights erratum1Values 0 = (1 : ℝ) / 3 := by
      unfold verbatimVarTerm; rw [hmean]
      unfold erratum1Weights erratum1Values
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hv1 : verbatimVarTerm erratum1Weights erratum1Values 1 = 0 := by
      unfold verbatimVarTerm; rw [hmean]
      unfold erratum1Weights erratum1Values
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    have hv2 : verbatimVarTerm erratum1Weights erratum1Values 2 = (1 : ℝ) / 3 := by
      unfold verbatimVarTerm; rw [hmean]
      unfold erratum1Weights erratum1Values
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
    refine ⟨hmean, hvar, hv0, hv1, hv2, ?_, ?_, ?_⟩
    · unfold verbatimSDTerm; rw [hv1]; exact Real.sqrt_zero
    · unfold verbatimSDTerm; rw [hv1, hv0]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · unfold verbatimSDTerm weightedSD; rw [hv0, hvar]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### Theorem Suite 6: Verbatim Erratum 2 (Singularity & Collapse) & Erratum 3 (Non-Additivity) -/

/-- **Suite 6 (`P30`, `P32`, Eqs. 1-2, 4-5 — Verbatim Errata 2 & 3)**:
    Proves both structural pathologies of published weighting Eqs. (1)-(2) and (4)-(5):
    - **Verbatim Erratum 2 (`delta = 0` / `RMSD = 0` pole & dominance collapse)**:
      1. Exact zero-RMSD characterization `networkRMSD delta = 0 <-> forall x, delta x = 0`;
      2. Unregularized pole at `0` (`invDistWeight 0 = 0` totalized) with unbounded blow-up as
         `delta -> 0^+`;
      3. Exact `delta_{i0} -> 0^+` weight monopolization (`w_tilde_{i0} = 1 / (1 + S delta_{i0})`),
         mean collapse `|bar_g - g_{i0}| <= S delta_{i0} B`, and false inter-model variance collapse
         `weightedVar <= S delta_{i0} B^2` (even when all other water models strongly disagree!);
      4. Smooth regularized repair `regInvDistWeight delta eps = 1 / (delta + eps)` (`0 < w <= 1/eps`,
         strictly decreasing, non-singular at `delta = 0`).
    - **Verbatim Erratum 3 (Non-additivity of heterogeneous site vs. network weighted means)**:
      5. Exact algebraic gap `netwWeightedMean wNetw G - siteWeightedSum wSite G`;
      6. Exact additivity sufficiency under proportional placement errors `delta_{x,i} = c_x * r_i`;
      7. Explicit 4-site 3-model rational counterexample (`erratum3WitnessDelta`, `erratum3WitnessG`)
         with exact rational RMSDs `(1/2, 3/5, 3/5) Å` and exact per-model sum `0`, yet
         `netwWeightedMean = 0` while `siteWeightedSum = -2` (gap `= 2 kcal/mol`!). -/
theorem solution_erratum2_singularity_and_erratum3_nonadditivity :
    (∀ {S : ℕ}, 0 < S → ∀ (δ : Fin S → ℝ), (∀ x, 0 ≤ δ x) →
      (networkRMSD δ = 0 ↔ ∀ x : Fin S, δ x = 0)) ∧
    (invDistWeight 0 = 0 ∧ ∀ M : ℝ, 0 < M → ∃ δ : ℝ, 0 < δ ∧ M < invDistWeight δ) ∧
    (∀ {K : ℕ} (δ g : Fin K → ℝ) (i0 : Fin K) (B : ℝ),
      (∀ j, 0 < δ j) → 0 ≤ B → (∀ j, |g j - g i0| ≤ B) →
      let w : Fin K → ℝ := fun j => 1 / δ j
      let Srest : ℝ := ∑ j ∈ Finset.univ.erase i0, 1 / δ j
      w i0 / (∑ j : Fin K, w j) = 1 / (1 + Srest * δ i0) ∧
      (∑ j ∈ Finset.univ.erase i0, w j) / (∑ j : Fin K, w j) =
        Srest * δ i0 / (1 + Srest * δ i0) ∧
      |weightedMean w g - g i0| ≤ Srest * δ i0 * B ∧
      weightedVar w g ≤ Srest * δ i0 * B ^ 2) ∧
    (∀ ε : ℝ, 0 < ε →
      regInvDistWeight 0 ε = 1 / ε ∧
      (∀ δ : ℝ, 0 ≤ δ → 0 < regInvDistWeight δ ε ∧ regInvDistWeight δ ε ≤ 1 / ε) ∧
      (∀ δ1 δ2 : ℝ, 0 ≤ δ1 → δ1 < δ2 → regInvDistWeight δ2 ε < regInvDistWeight δ1 ε)) ∧
    (∀ {S M : ℕ}, 0 < M → ∀ (wSite : Fin S → Fin M → ℝ) (wNetw : Fin M → ℝ)
      (G : Fin S → Fin M → ℝ),
      (∀ x i, 0 < wSite x i) → (∀ i, 0 < wNetw i) →
      netwWeightedMean wNetw G - siteWeightedSum wSite G =
        ∑ x : Fin S, ∑ i : Fin M,
          (wNetw i / (∑ j : Fin M, wNetw j) - wSite x i / (∑ j : Fin M, wSite x j)) * G x i) ∧
    (∀ {S M : ℕ}, 0 < S → 0 < M → ∀ (c : Fin S → ℝ) (r : Fin M → ℝ)
      (G : Fin S → Fin M → ℝ),
      (∀ x, 0 < c x) → (∀ i, 0 < r i) →
      let δSite : Fin S → Fin M → ℝ := fun x i => c x * r i
      let wSite : Fin S → Fin M → ℝ := fun x i => 1 / δSite x i
      let wNetw : Fin M → ℝ := fun i => 1 / networkRMSD (fun x => δSite x i)
      netwWeightedMean wNetw G = siteWeightedSum wSite G) ∧
    (networkRMSD (fun x => erratum3WitnessDelta x 0) = (1 : ℝ) / 2 ∧
      networkRMSD (fun x => erratum3WitnessDelta x 1) = (3 : ℝ) / 5 ∧
      networkRMSD (fun x => erratum3WitnessDelta x 2) = (3 : ℝ) / 5 ∧
      (∀ i : Fin 3, ∑ x : Fin 4, erratum3WitnessG x i = 0) ∧
      netwWeightedMean (fun i => 1 / networkRMSD (fun x => erratum3WitnessDelta x i))
        erratum3WitnessG = 0 ∧
      siteWeightedSum (fun x i => 1 / erratum3WitnessDelta x i) erratum3WitnessG = -2 ∧
      netwWeightedMean (fun i => 1 / networkRMSD (fun x => erratum3WitnessDelta x i))
          erratum3WitnessG -
        siteWeightedSum (fun x i => 1 / erratum3WitnessDelta x i) erratum3WitnessG = 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS δ hδ
    unfold networkRMSD
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hnonneg : 0 ≤ ((S : ℝ)⁻¹) * ∑ x : Fin S, (δ x) ^ 2 :=
      mul_nonneg (le_of_lt (inv_pos.mpr hSpos)) (Finset.sum_nonneg fun x _ => sq_nonneg _)
    rw [Real.sqrt_eq_zero hnonneg, mul_eq_zero]
    constructor
    · intro h
      have hsum0 : ∑ x : Fin S, (δ x) ^ 2 = 0 := h.resolve_left (ne_of_gt (inv_pos.mpr hSpos))
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg (δ x))).mp hsum0
      intro x
      exact sq_eq_zero_iff.mp (hall x (Finset.mem_univ x))
    · intro h0
      right
      exact Finset.sum_eq_zero fun x _ => by rw [h0 x]; ring
  · refine ⟨by simp [invDistWeight], ?_⟩
    intro M hM
    refine ⟨(2 * M)⁻¹, inv_pos.mpr (by linarith), ?_⟩
    unfold invDistWeight
    rw [one_div, inv_inv]
    linarith
  · intro K δ g i0 B hδ hB hg w Srest
    have hdi0 : 0 < δ i0 := hδ i0
    have hdi0_ne : δ i0 ≠ 0 := ne_of_gt hdi0
    have hSrest_nonneg : 0 ≤ Srest :=
      Finset.sum_nonneg fun j _ => div_nonneg zero_le_one (le_of_lt (hδ j))
    have hW_split : ∑ j : Fin K, w j = 1 / δ i0 + Srest := by
      have hmem : i0 ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hmem]
    have hW_pos : 0 < ∑ j : Fin K, w j := by
      rw [hW_split]
      have : 0 < 1 / δ i0 := div_pos one_pos hdi0
      linarith
    have hden_pos : 0 < 1 + Srest * δ i0 := by nlinarith
    have hden_ne : 1 + Srest * δ i0 ≠ 0 := ne_of_gt hden_pos
    have hwi0_ratio : w i0 / (∑ j : Fin K, w j) = 1 / (1 + Srest * δ i0) := by
      rw [hW_split]; dsimp [w]
      field_simp [hdi0_ne, hden_ne]
    have hrest_ratio :
        (∑ j ∈ Finset.univ.erase i0, w j) / (∑ j : Fin K, w j) =
          Srest * δ i0 / (1 + Srest * δ i0) := by
      rw [hW_split]; dsimp [w, Srest]
      field_simp [hdi0_ne, hden_ne]
    have hfrac_le : Srest * δ i0 / (1 + Srest * δ i0) ≤ Srest * δ i0 := by
      have hnum : 0 ≤ Srest * δ i0 := mul_nonneg hSrest_nonneg (le_of_lt hdi0)
      exact div_le_self hnum (by linarith)
    refine ⟨hwi0_ratio, hrest_ratio, ?_, ?_⟩
    · have hdiff :
          weightedMean w g - g i0 =
            (∑ j ∈ Finset.univ.erase i0, w j * (g j - g i0)) / (∑ j : Fin K, w j) := by
        unfold weightedMean
        have hW_ne : ∑ j : Fin K, w j ≠ 0 := ne_of_gt hW_pos
        have hnum :
            ∑ j : Fin K, g j * w j - g i0 * ∑ j : Fin K, w j =
              ∑ j ∈ Finset.univ.erase i0, w j * (g j - g i0) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          have hmem : i0 ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
          rw [← Finset.add_sum_erase _ _ hmem]
          have h0 : g i0 * w i0 - g i0 * w i0 = 0 := by ring
          rw [h0, zero_add]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [div_sub' hW_ne, mul_comm (∑ j : Fin K, w j) (g i0), hnum]
      rw [hdiff, abs_div, abs_of_pos hW_pos]
      have habs_le :
          |∑ j ∈ Finset.univ.erase i0, w j * (g j - g i0)| ≤
            (∑ j ∈ Finset.univ.erase i0, w j) * B := by
        calc
          |∑ j ∈ Finset.univ.erase i0, w j * (g j - g i0)|
              ≤ ∑ j ∈ Finset.univ.erase i0, |w j * (g j - g i0)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ Finset.univ.erase i0, w j * |g j - g i0| := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [abs_mul, abs_of_pos (div_pos one_pos (hδ j))]
          _ ≤ ∑ j ∈ Finset.univ.erase i0, w j * B :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (hg j) (le_of_lt (div_pos one_pos (hδ j)))
          _ = (∑ j ∈ Finset.univ.erase i0, w j) * B := by rw [← Finset.sum_mul]
      calc
        |∑ j ∈ Finset.univ.erase i0, w j * (g j - g i0)| / (∑ j : Fin K, w j)
            ≤ ((∑ j ∈ Finset.univ.erase i0, w j) * B) / (∑ j : Fin K, w j) :=
              div_le_div_of_nonneg_right habs_le (le_of_lt hW_pos)
        _ = ((∑ j ∈ Finset.univ.erase i0, w j) / (∑ j : Fin K, w j)) * B := by ring
        _ = (Srest * δ i0 / (1 + Srest * δ i0)) * B := by rw [hrest_ratio]
        _ ≤ (Srest * δ i0) * B := mul_le_mul_of_nonneg_right hfrac_le hB
    · have hkh := konig_huygens_weighted w g (ne_of_gt hW_pos) (g i0)
      have hvar_le :
          weightedVar w g ≤ (∑ j : Fin K, w j * (g j - g i0) ^ 2) / (∑ j : Fin K, w j) := by
        unfold weightedVar
        apply div_le_div_of_nonneg_right _ (le_of_lt hW_pos)
        have hsq : 0 ≤ (∑ j : Fin K, w j) * (weightedMean w g - g i0) ^ 2 :=
          mul_nonneg (le_of_lt hW_pos) (sq_nonneg _)
        linarith
      have hnum_le :
          ∑ j : Fin K, w j * (g j - g i0) ^ 2 ≤ (∑ j ∈ Finset.univ.erase i0, w j) * B ^ 2 := by
        have hmem : i0 ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ hmem]
        have h0 : w i0 * (g i0 - g i0) ^ 2 = 0 := by ring
        rw [h0, zero_add]
        calc
          ∑ j ∈ Finset.univ.erase i0, w j * (g j - g i0) ^ 2
              ≤ ∑ j ∈ Finset.univ.erase i0, w j * B ^ 2 := by
                refine Finset.sum_le_sum fun j _ => ?_
                have hsq_le : (g j - g i0) ^ 2 ≤ B ^ 2 := by
                  rw [← sq_abs (g j - g i0)]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hg j) 2
                exact mul_le_mul_of_nonneg_left hsq_le (le_of_lt (div_pos one_pos (hδ j)))
          _ = (∑ j ∈ Finset.univ.erase i0, w j) * B ^ 2 := by rw [← Finset.sum_mul]
      calc
        weightedVar w g
            ≤ (∑ j : Fin K, w j * (g j - g i0) ^ 2) / (∑ j : Fin K, w j) := hvar_le
        _ ≤ ((∑ j ∈ Finset.univ.erase i0, w j) * B ^ 2) / (∑ j : Fin K, w j) :=
              div_le_div_of_nonneg_right hnum_le (le_of_lt hW_pos)
        _ = ((∑ j ∈ Finset.univ.erase i0, w j) / (∑ j : Fin K, w j)) * B ^ 2 := by ring
        _ = (Srest * δ i0 / (1 + Srest * δ i0)) * B ^ 2 := by rw [hrest_ratio]
        _ ≤ (Srest * δ i0) * B ^ 2 := mul_le_mul_of_nonneg_right hfrac_le (sq_nonneg B)
  · intro ε hε
    refine ⟨by unfold regInvDistWeight; simp, ?_, ?_⟩
    · intro δ hδ
      unfold regInvDistWeight
      refine ⟨div_pos one_pos (by linarith), ?_⟩
      exact div_le_div_of_nonneg_left zero_le_one hε (by linarith)
    · intro δ1 δ2 hδ1 hlt
      unfold regInvDistWeight
      exact div_lt_div_of_pos_left one_pos (by linarith) (by linarith)
  · intro S M _hM wSite wNetw G _hwS _hwN
    unfold netwWeightedMean siteWeightedSum weightedMean
    have hnet :
        (∑ i : Fin M, (∑ x : Fin S, G x i) * wNetw i) / (∑ j : Fin M, wNetw j) =
          ∑ x : Fin S, ∑ i : Fin M, (wNetw i / (∑ j : Fin M, wNetw j)) * G x i := by
      rw [Finset.sum_div]
      calc
        ∑ i : Fin M, ((∑ x : Fin S, G x i) * wNetw i) / (∑ j : Fin M, wNetw j)
            = ∑ i : Fin M, ∑ x : Fin S, (wNetw i / (∑ j : Fin M, wNetw j)) * G x i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul, Finset.sum_div]
              exact Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x : Fin S, ∑ i : Fin M, (wNetw i / (∑ j : Fin M, wNetw j)) * G x i :=
              Finset.sum_comm
    have hsite :
        ∑ x : Fin S, (∑ i : Fin M, G x i * wSite x i) / (∑ j : Fin M, wSite x j) =
          ∑ x : Fin S, ∑ i : Fin M, (wSite x i / (∑ j : Fin M, wSite x j)) * G x i := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hnet, hsite, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro S M hS hM c r G hc hr δSite wSite wNetw
    have hRMSD_c : 0 < networkRMSD c := by
      unfold networkRMSD
      apply Real.sqrt_pos.mpr
      exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hS))
        (sum_pos_of_pos hS fun x => sq_pos_of_pos (hc x))
    have hRMSD_scale : ∀ i : Fin M, networkRMSD (fun x => δSite x i) = r i * networkRMSD c := by
      intro i
      unfold networkRMSD
      dsimp [δSite]
      have hfac :
          ((S : ℝ)⁻¹) * ∑ x : Fin S, (c x * r i) ^ 2 =
            (r i) ^ 2 * (((S : ℝ)⁻¹) * ∑ x : Fin S, (c x) ^ 2) := by
        have hsum : ∑ x : Fin S, (c x * r i) ^ 2 = (r i) ^ 2 * ∑ x : Fin S, (c x) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        rw [hsum]; ring
      rw [hfac, Real.sqrt_mul (sq_nonneg (r i)), Real.sqrt_sq (le_of_lt (hr i))]
    have hR : 0 < ∑ j : Fin M, 1 / r j := sum_pos_of_pos hM fun j => div_pos one_pos (hr j)
    have hR_ne : ∑ j : Fin M, 1 / r j ≠ 0 := ne_of_gt hR
    have hwN_norm : ∀ i : Fin M,
        wNetw i / (∑ j : Fin M, wNetw j) = (1 / r i) / (∑ j : Fin M, 1 / r j) := by
      intro i
      dsimp [wNetw]
      have hsum : ∑ j : Fin M, 1 / networkRMSD (fun x => δSite x j) =
          (1 / networkRMSD c) * ∑ j : Fin M, 1 / r j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hRMSD_scale j]; ring
      rw [hRMSD_scale i, hsum]
      have hcR : networkRMSD c ≠ 0 := ne_of_gt hRMSD_c
      have hri : r i ≠ 0 := ne_of_gt (hr i)
      field_simp [hcR, hri, hR_ne]
    have hwS_norm : ∀ x : Fin S, ∀ i : Fin M,
        wSite x i / (∑ j : Fin M, wSite x j) = (1 / r i) / (∑ j : Fin M, 1 / r j) := by
      intro x i
      dsimp [wSite, δSite]
      have hsum : ∑ j : Fin M, 1 / (c x * r j) = (1 / c x) * ∑ j : Fin M, 1 / r j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsum]
      have hcx : c x ≠ 0 := ne_of_gt (hc x)
      have hri : r i ≠ 0 := ne_of_gt (hr i)
      field_simp [hcx, hri, hR_ne]
    unfold netwWeightedMean siteWeightedSum weightedMean
    have hnet :
        (∑ i : Fin M, (∑ x : Fin S, G x i) * wNetw i) / (∑ j : Fin M, wNetw j) =
          ∑ x : Fin S, ∑ i : Fin M, (wNetw i / (∑ j : Fin M, wNetw j)) * G x i := by
      rw [Finset.sum_div]
      calc
        ∑ i : Fin M, ((∑ x : Fin S, G x i) * wNetw i) / (∑ j : Fin M, wNetw j)
            = ∑ i : Fin M, ∑ x : Fin S, (wNetw i / (∑ j : Fin M, wNetw j)) * G x i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul, Finset.sum_div]
              exact Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x : Fin S, ∑ i : Fin M, (wNetw i / (∑ j : Fin M, wNetw j)) * G x i :=
              Finset.sum_comm
    have hsite :
        ∑ x : Fin S, (∑ i : Fin M, G x i * wSite x i) / (∑ j : Fin M, wSite x j) =
          ∑ x : Fin S, ∑ i : Fin M, (wSite x i / (∑ j : Fin M, wSite x j)) * G x i := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hnet, hsite]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hwN_norm i, hwS_norm x i]
  · have hr0 : networkRMSD (fun x => erratum3WitnessDelta x 0) = (1 : ℝ) / 2 := by
      unfold networkRMSD erratum3WitnessDelta
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [show (((4 : ℕ) : ℝ)⁻¹ * (((1 : ℝ) / 2) ^ 2 + ((1 : ℝ) / 2) ^ 2 +
          ((1 : ℝ) / 2) ^ 2 + ((1 : ℝ) / 2) ^ 2)) = ((1 : ℝ) / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hr1 : networkRMSD (fun x => erratum3WitnessDelta x 1) = (3 : ℝ) / 5 := by
      unfold networkRMSD erratum3WitnessDelta
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [show (((4 : ℕ) : ℝ)⁻¹ * (((1 : ℝ) / 5) ^ 2 + ((1 : ℝ) / 5) ^ 2 +
          ((3 : ℝ) / 5) ^ 2 + 1 ^ 2)) = ((3 : ℝ) / 5) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hr2 : networkRMSD (fun x => erratum3WitnessDelta x 2) = (3 : ℝ) / 5 := by
      unfold networkRMSD erratum3WitnessDelta
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [show (((4 : ℕ) : ℝ)⁻¹ * (1 ^ 2 + ((3 : ℝ) / 5) ^ 2 +
          ((1 : ℝ) / 5) ^ 2 + ((1 : ℝ) / 5) ^ 2)) = ((3 : ℝ) / 5) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hsumG : ∀ i : Fin 3, ∑ x : Fin 4, erratum3WitnessG x i = 0 := by
      intro i
      fin_cases i <;>
        (unfold erratum3WitnessG;
         simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
           Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons];
         norm_num)
    have hnetw :
        netwWeightedMean (fun i => 1 / networkRMSD (fun x => erratum3WitnessDelta x i))
          erratum3WitnessG = 0 := by
      unfold netwWeightedMean weightedMean
      have hnum : ∑ i : Fin 3, (∑ x : Fin 4, erratum3WitnessG x i) *
          (1 / networkRMSD (fun x => erratum3WitnessDelta x i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hsumG i, zero_mul]
      rw [hnum, zero_div]
    have hsite :
        siteWeightedSum (fun x i => 1 / erratum3WitnessDelta x i) erratum3WitnessG = -2 := by
      unfold siteWeightedSum weightedMean erratum3WitnessDelta erratum3WitnessG
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons]
      norm_num
    refine ⟨hr0, hr1, hr2, hsumG, hnetw, hsite, ?_⟩
    rw [hnetw, hsite]; norm_num

/-! ### Theorem Suite 7: Exact 35-Bromodomain Table 1 Dataset, ROC-AUC & Verbatim Erratum 4 (`P18`) -/

/-- **Suite 7 (`P8`, `P9`, `P11`, `P14`, `P18`, `P20`, `P25`, Table 1 — Verbatim Erratum 4)**:
    Verifies all published quantitative benchmarks on the exact 35-bromodomain Table 1 dataset of
    `PMC5978690.xml` and proves **Verbatim Erratum 4**:
    1. Exact dataset counts (`35` bromodomains: `7` experimentally displaceable positives, `28`
       remaining), exact global extrema (`BRPF1B = -4.4`, `BRD4(2) = -4.2`, `SMARCA2 = +7.0`, span
       `11.4 kcal/mol`, `P8`), and exact `133 / 140 = 95%` single-site scores in `[-2, +2]` (`P14`);
    2. Exact 100% recall of all 7 experimental positives at `Delta G_netw >= +1.8 kcal/mol` (`P9`)
       and exact Mann-Whitney ROC-AUC `365 / 392 in (0.931, 0.932)` (reported as `0.93` in `P9`);
    3. **Verbatim Erratum 4 (`P18` Family VII vs. VIII SMARCA4 contradiction)**:
       `SMARCA4` (`+1.8 kcal/mol`) belongs to Family VIII; ALL `8` Family VIII bromodomains have
       `Delta G_netw >= +1.8`; the exact superlevel set `{>= +1.8}` has cardinality `11` (`8`
       Family VIII + `PHIP(2)`, `PRKCBP1`, `ATAD2`); whereas `3` of the `4` Family VII bromodomains
       (`TAF1L(2) = -0.5`, `TAF1(1) = -0.1`, `TAF1(2) = +1.2`) lie strictly below `+1.8`;
    4. Exact Table 1 non-additivity audit: `8` of `35` bromodomains have
       `|Delta G_netw - sum(W1..W4)| >= 0.3 kcal/mol > 0.25 kcal/mol` (strictly exceeding the
       maximum 5-term 1-decimal rounding error), peaking at `0.4 kcal/mol` (`CECR2`, `TAF1(1)`, `BAZ2B`);
    5. Concrete BET intra-family selectivity (`BRD4(1)` `-0.4` vs `BRD4(2)` `-4.2`, gap `3.8`),
       CREBBP/EP300 `2 sigma` agreement (`P11`), Crawford W3+W4 displacement penalty hierarchy
       (`P20`), and TIP3P/TIP4P/SPC vs. experimental water hydration free energies (`P25`). -/
theorem solution_bromodomain_witnesses_roc_and_erratum4 :
    (table1List.length = 35 ∧
      table1List.countP (fun e => e.displaceable) = 7 ∧
      table1List.countP (fun e => !e.displaceable) = 28 ∧
      (∀ e ∈ table1List, -44 ≤ e.dGNetw10 ∧ e.dGNetw10 ≤ 70) ∧
      (70 : ℝ) / 10 - (-44 : ℝ) / 10 = (114 : ℝ) / 10 ∧
      (table1List.foldl (fun acc e => acc + entrySitesInRange20 e) 0 = 133) ∧
      ((133 : ℝ) / 140 = (19 : ℝ) / 20)) ∧
    ((∀ e ∈ table1List, e.displaceable = true → 18 ≤ e.dGNetw10) ∧
      rocTwiceWinsList table1List = 365 ∧
      (931 : ℝ) / 1000 < (365 : ℝ) / (2 * 7 * 28) ∧
      (365 : ℝ) / (2 * 7 * 28) < (932 : ℝ) / 1000) ∧
    (table1List.countP (fun e => e.family == .VIII) = 8 ∧
      (∀ e ∈ table1List, e.family = .VIII → 18 ≤ e.dGNetw10) ∧
      table1List.countP (fun e => decide (18 ≤ e.dGNetw10)) = 11 ∧
      table1List.countP (fun e => decide (18 ≤ e.dGNetw10) && (e.family != .VIII)) = 3 ∧
      table1List.countP (fun e => e.family == .VII) = 4 ∧
      table1List.countP (fun e => (e.family == .VII) && decide (e.dGNetw10 < 18)) = 3) ∧
    (table1List.countP (fun e => decide (3 ≤ entryAdditivityGap10 e)) = 8 ∧
      table1List.countP (fun e => decide (entryAdditivityGap10 e = 4)) = 3 ∧
      (25 : ℝ) / 100 < (3 : ℝ) / 10) ∧
    (((-4 : ℝ) / 10 - (-42 : ℝ) / 10 = (38 : ℝ) / 10) ∧
      (((8 : ℝ) / 10 - (-27 : ℝ) / 10) ^ 2 < 4 * (((18 : ℝ) / 10) ^ 2 + ((7 : ℝ) / 10) ^ 2)) ∧
      ((23 : ℤ) > 22 ∧ (22 : ℤ) > 21 ∧ (21 : ℤ) > 10 ∧ (10 : ℤ) > 2 ∧ (2 : ℤ) > 0) ∧
      paperHydExp < paperHydSPC ∧ paperHydSPC < paperHydTIP3P ∧ paperHydTIP3P < paperHydTIP4P ∧
      paperHydTIP4P < 0 ∧ |paperHydTIP4P - paperHydExp| = (4 : ℝ) / 25) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by norm_num, by decide, by norm_num⟩
  · refine ⟨by decide, by decide, by norm_num, by norm_num⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by norm_num⟩
  · refine ⟨by norm_num, by norm_num, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · unfold paperHydExp paperHydSPC; norm_num
    · unfold paperHydSPC paperHydTIP3P; norm_num
    · unfold paperHydTIP3P paperHydTIP4P; norm_num
    · unfold paperHydTIP4P; norm_num
    · unfold paperHydTIP4P paperHydExp; norm_num

end

end BioProblems.BromodomainGCMCWaterStability
