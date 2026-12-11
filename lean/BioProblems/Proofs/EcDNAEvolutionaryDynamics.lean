import BioProblems.Statements.EcDNAEvolutionaryDynamics

/-!
# Verified Proofs for Extrachromosomal DNA (ecDNA) Evolutionary Dynamics in Cancer

Machine-checked Lean 4 proofs for Lange, Rose, Chen, Pichugin, ..., Werner & Mischel (2022),
*Nature Genetics* 54:1527–1533 (`PMC9534767`, Methods Eqs. 1–15):
1. Exact binomial random segregation moments (`solution_binomial_segregation_moments`).
2. Neutral `1/t` dilution vs positive-selection tumour domination (`solution_neutral_vs_selection_dynamics`).
3. Moment scaling laws under neutral and selective regimes (`solution_moment_scaling_laws`).
-/

namespace BioProblems.Proofs.EcDNAEvolutionaryDynamics

open BioProblems.Statements.EcDNAEvolutionaryDynamics

private lemma sum_choose_eq_two_pow (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ)) = (2 : ℝ) ^ n := by
  have h := Nat.sum_range_choose n
  exact_mod_cast h

private lemma sum_k_choose (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * (Nat.choose n k : ℝ)) =
      (n : ℝ) * (2 : ℝ) ^ (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (k + 1) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (Nat.choose m k : ℝ) := by
      intro k _
      have hnat : (k + 1) * Nat.choose (m + 1) (k + 1) = (m + 1) * Nat.choose m k := by
        have h := Nat.add_one_mul_choose_eq m k
        linarith
      exact_mod_cast hnat
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_eq_two_pow m]
    simp

private lemma sum_k_mul_pred_choose (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * (Nat.choose n k : ℝ)) =
      (n : ℝ) * ((n : ℝ) - 1) * (2 : ℝ) ^ (n - 2) := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.cast_zero, Nat.cast_one]
      ring
    | succ r =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero]
      have hterm : ∀ k ∈ Finset.range (r + 1),
          ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * (Nat.choose (r + 2) (k + 2) : ℝ) =
          ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) * (Nat.choose r k : ℝ) := by
        intro k _
        have h1 : (k + 2) * Nat.choose (r + 2) (k + 2) = (r + 2) * Nat.choose (r + 1) (k + 1) := by
          have := Nat.add_one_mul_choose_eq (r + 1) (k + 1)
          linarith
        have h2 : (k + 1) * Nat.choose (r + 1) (k + 1) = (r + 1) * Nat.choose r k := by
          have := Nat.add_one_mul_choose_eq r k
          linarith
        have hnat : (k + 2) * (k + 1) * Nat.choose (r + 2) (k + 2) =
            (r + 2) * (r + 1) * Nat.choose r k := by
          calc (k + 2) * (k + 1) * Nat.choose (r + 2) (k + 2)
              = (k + 1) * ((k + 2) * Nat.choose (r + 2) (k + 2)) := by ring
            _ = (k + 1) * ((r + 2) * Nat.choose (r + 1) (k + 1)) := by rw [h1]
            _ = (r + 2) * ((k + 1) * Nat.choose (r + 1) (k + 1)) := by ring
            _ = (r + 2) * ((r + 1) * Nat.choose r k) := by rw [h2]
            _ = (r + 2) * (r + 1) * Nat.choose r k := by ring
        have hcast : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (Nat.choose (r + 2) (k + 2) : ℝ) =
            ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (Nat.choose r k : ℝ) := by exact_mod_cast hnat
        have hk : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        have hr : (((r + 2 : ℕ) : ℝ) - 1) = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hk, hr]
        exact hcast
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_choose_eq_two_pow r]
      simp
      ring

theorem solution_binomial_segregation_moments : TargetBinomialSegregationMoments := by
  intro i
  have hnorm : (∑ k ∈ Finset.range (2 * i + 1), binomSegProb i k) = 1 := by
    unfold binomSegProb
    rw [← Finset.sum_mul, sum_choose_eq_two_pow (2 * i)]
    rw [← mul_pow]
    norm_num
  have hmean : (∑ k ∈ Finset.range (2 * i + 1), (k : ℝ) * binomSegProb i k) = (i : ℝ) := by
    unfold binomSegProb
    have hrew : (∑ k ∈ Finset.range (2 * i + 1), (k : ℝ) * ((Nat.choose (2 * i) k : ℝ) * (1 / 2 : ℝ) ^ (2 * i))) =
        (∑ k ∈ Finset.range (2 * i + 1), (k : ℝ) * (Nat.choose (2 * i) k : ℝ)) * (1 / 2 : ℝ) ^ (2 * i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hrew, sum_k_choose (2 * i)]
    cases i with
    | zero => simp
    | succ j =>
      have hpow : (2 : ℝ) ^ (2 * (j + 1) - 1) * (1 / 2 : ℝ) ^ (2 * (j + 1)) = 1 / 2 := by
        have hm1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
        have hm2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        rw [hm1, hm2, pow_succ (1 / 2 : ℝ) (2 * j + 1)]
        have h1 : (2 : ℝ) ^ (2 * j + 1) * (1 / 2 : ℝ) ^ (2 * j + 1) = 1 := by
          rw [← mul_pow]; norm_num
        linarith
      calc ((2 * (j + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (2 * (j + 1) - 1) * (1 / 2 : ℝ) ^ (2 * (j + 1))
          = ((2 * (j + 1) : ℕ) : ℝ) * ((2 : ℝ) ^ (2 * (j + 1) - 1) * (1 / 2 : ℝ) ^ (2 * (j + 1))) := by ring
        _ = ((2 * (j + 1) : ℕ) : ℝ) * (1 / 2) := by rw [hpow]
        _ = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
  have hm2 : (∑ k ∈ Finset.range (2 * i + 1), ((k : ℝ) ^ 2) * binomSegProb i k) =
      (i : ℝ) ^ 2 + (i : ℝ) / 2 := by
    have hsplit : (∑ k ∈ Finset.range (2 * i + 1), ((k : ℝ) ^ 2) * binomSegProb i k) =
        (∑ k ∈ Finset.range (2 * i + 1), (k : ℝ) * ((k : ℝ) - 1) * binomSegProb i k) +
        (∑ k ∈ Finset.range (2 * i + 1), (k : ℝ) * binomSegProb i k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hsplit, hmean]
    unfold binomSegProb
    have hrew : (∑ k ∈ Finset.range (2 * i + 1),
          (k : ℝ) * ((k : ℝ) - 1) * ((Nat.choose (2 * i) k : ℝ) * (1 / 2 : ℝ) ^ (2 * i))) =
        (∑ k ∈ Finset.range (2 * i + 1), (k : ℝ) * ((k : ℝ) - 1) * (Nat.choose (2 * i) k : ℝ)) *
          (1 / 2 : ℝ) ^ (2 * i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hrew, sum_k_mul_pred_choose (2 * i)]
    cases i with
    | zero => simp
    | succ j =>
      have hpow : (2 : ℝ) ^ (2 * (j + 1) - 2) * (1 / 2 : ℝ) ^ (2 * (j + 1)) = 1 / 4 := by
        have hm1 : 2 * (j + 1) - 2 = 2 * j := by omega
        have hm2 : 2 * (j + 1) = 2 * j + 2 := by omega
        rw [hm1, hm2, pow_add]
        have h1 : (2 : ℝ) ^ (2 * j) * (1 / 2 : ℝ) ^ (2 * j) = 1 := by
          rw [← mul_pow]; norm_num
        have h2 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
        rw [h2]
        nlinarith
      have hfact : ((2 * (j + 1) : ℕ) : ℝ) * (((2 * (j + 1) : ℕ) : ℝ) - 1) *
          (2 : ℝ) ^ (2 * (j + 1) - 2) * (1 / 2 : ℝ) ^ (2 * (j + 1)) =
          ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ) / 2 := by
        calc ((2 * (j + 1) : ℕ) : ℝ) * (((2 * (j + 1) : ℕ) : ℝ) - 1) *
              (2 : ℝ) ^ (2 * (j + 1) - 2) * (1 / 2 : ℝ) ^ (2 * (j + 1))
            = ((2 * (j + 1) : ℕ) : ℝ) * (((2 * (j + 1) : ℕ) : ℝ) - 1) *
                ((2 : ℝ) ^ (2 * (j + 1) - 2) * (1 / 2 : ℝ) ^ (2 * (j + 1))) := by ring
          _ = ((2 * (j + 1) : ℕ) : ℝ) * (((2 * (j + 1) : ℕ) : ℝ) - 1) * (1 / 4) := by rw [hpow]
          _ = ((j + 1 : ℕ) : ℝ) ^ 2 - ((j + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
      rw [hfact]
      ring
  have hvar : (∑ k ∈ Finset.range (2 * i + 1), ((k : ℝ) - (i : ℝ)) ^ 2 * binomSegProb i k) =
      (i : ℝ) / 2 := by
    have hexpand : (∑ k ∈ Finset.range (2 * i + 1), ((k : ℝ) - (i : ℝ)) ^ 2 * binomSegProb i k) =
        (∑ k ∈ Finset.range (2 * i + 1), (k : ℝ) ^ 2 * binomSegProb i k) -
        2 * (i : ℝ) * (∑ k ∈ Finset.range (2 * i + 1), (k : ℝ) * binomSegProb i k) +
        (i : ℝ) ^ 2 * (∑ k ∈ Finset.range (2 * i + 1), binomSegProb i k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => by ring)
    rw [hexpand, hm2, hmean, hnorm]
    ring
  refine ⟨hnorm, hmean, hm2, hvar, ?_⟩
  unfold binomSegProb
  simp

theorem solution_neutral_vs_selection_dynamics : TargetNeutralVsSelectionDynamics := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hden_pos : 0 < 2 + t := by linarith
    have hden_ne : 2 + t ≠ 0 := ne_of_gt hden_pos
    refine ⟨by unfold neutralFraction; norm_num, div_pos (by norm_num) hden_pos,
      (div_le_one hden_pos).mpr (by linarith), ?_⟩
    unfold neutralFraction
    have hden : HasDerivAt (fun τ : ℝ => 2 + τ) 1 t := (hasDerivAt_id t).const_add 2
    have hq := (hasDerivAt_const t (2 : ℝ)).div hden hden_ne
    have hval : (0 * (2 + t) - 2 * 1) / (2 + t) ^ 2 = -(2 / (2 + t)) ^ 2 / 2 := by
      field_simp [hden_ne]
      ring
    rwa [hval] at hq
  · intro t1 t2 ht1 h12
    unfold neutralFraction
    exact div_lt_div_of_pos_left (by norm_num) (by linarith) (by linarith)
  · intro s u hs hu0 hu1 hsurv
    have hs1_pos : 0 < s - 1 := by linarith
    have hs1_ne : s - 1 ≠ 0 := ne_of_gt hs1_pos
    have hnum_pos : 0 < s * (1 - u) - 1 := by linarith
    have hlt_den : s * (1 - u) - 1 < s - 1 := by nlinarith
    refine ⟨div_pos hnum_pos hs1_pos, (div_lt_one hs1_pos).mpr hlt_den, ?_, ?_, by linarith⟩
    · unfold selectionFracRHS selectionEquilib
      field_simp [hs1_ne]
      ring
    · have hrew : (fun f : ℝ => selectionFracRHS s u f) =
          (fun f : ℝ => (s * (1 - u) - 1) * f - (s - 1) * f ^ 2) := by
        funext f; unfold selectionFracRHS; ring
      rw [hrew]
      have h1 : HasDerivAt (fun f : ℝ => (s * (1 - u) - 1) * f) (s * (1 - u) - 1) (selectionEquilib s u) := by
        simpa using (hasDerivAt_id (selectionEquilib s u)).const_mul (s * (1 - u) - 1)
      have h2 : HasDerivAt (fun f : ℝ => (s - 1) * f ^ 2) ((s - 1) * (2 * selectionEquilib s u)) (selectionEquilib s u) := by
        simpa using (hasDerivAt_pow 2 (selectionEquilib s u)).const_mul (s - 1)
      have hd := h1.sub h2
      have hval : s * (1 - u) - 1 - (s - 1) * (2 * selectionEquilib s u) = -(s * (1 - u) - 1) := by
        unfold selectionEquilib
        field_simp [hs1_ne]
        ring
      rwa [hval] at hd
  · intro s1 s2 u hs1 h12 hu0
    unfold selectionEquilib
    have h1 : 0 < s1 - 1 := by linarith
    have h2 : 0 < s2 - 1 := by linarith
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith

theorem solution_moment_scaling_laws : TargetMomentScalingLaws := by
  constructor
  · intro m10 m20 t _hm10
    constructor
    · unfold neutralM2
      have h1 : HasDerivAt (fun τ : ℝ => τ * m10) m10 t := by
        simpa using (hasDerivAt_id t).mul_const m10
      exact h1.const_add m20
    · unfold neutralM2; ring
  · intro s m10 Φ ρ0 t hs hm10 hΦ
    have hscaled : HasDerivAt (fun τ => (s - 1) * Φ τ) ((s - 1) * ρ0 t) t :=
      hΦ.const_mul (s - 1)
    have hexp : HasDerivAt (fun τ => Real.exp ((s - 1) * Φ τ))
        (Real.exp ((s - 1) * Φ t) * ((s - 1) * ρ0 t)) t :=
      hscaled.exp
    have hall := hexp.const_mul m10
    have hval : m10 * (Real.exp ((s - 1) * Φ t) * ((s - 1) * ρ0 t)) =
        (s - 1) * ρ0 t * (m10 * Real.exp ((s - 1) * Φ t)) := by ring
    rw [hval] at hall
    refine ⟨hall, ?_⟩
    intro hρ
    exact mul_pos (mul_pos (by linarith) hρ) (mul_pos hm10 (Real.exp_pos _))

end BioProblems.Proofs.EcDNAEvolutionaryDynamics
