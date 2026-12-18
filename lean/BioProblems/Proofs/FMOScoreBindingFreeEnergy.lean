import BioProblems.Statements.FMOScoreBindingFreeEnergy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Formal Proofs for the Fragment Molecular Orbital + Machine Learning Binding Free Energy Framework (FMOScore)

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites auditing and analyzing
Z. Yuan et al. (2024), *Binding Free Energy Calculation Based on the Fragment Molecular Orbital
Method and Its Application in Designing Novel SHP-2 Allosteric Inhibitors*,
*Int. J. Mol. Sci.* 25(1):671, PMC10779950, PMID:38203841, DOI:10.3390/ijms25010671:

1. `solution_eq1_sign_log_and_cheng_prusoff`
2. `solution_thermodynamic_cycle_and_deformation_audit`
3. `solution_fmo2_manybody_and_pieda_additivity`
4. `solution_interaction_entropy_jensen_and_bounds`
5. `solution_ols_ridge_optimality_and_metric_inequalities`
6. `solution_table1_benchmark_and_section21_errata`
7. `solution_shp2_table2_sar_and_regression_errata`
-/

namespace BioProblems.FMOScoreBindingFreeEnergy

noncomputable section

/-! ### Helper Lemmas -/

/-- Exact bound `2 < Real.log 10` proved from `e < 2.7182818286` (`Real.exp_one_lt_d9`). -/
private lemma two_lt_log_ten : (2 : ℝ) < Real.log 10 := by
  have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < 10 := by
    have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h1]
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 10)]
  exact hexp2

/-- Exact bound `Real.log (92 / 10^9) < -16` for SHP099 (`IC_50 = 92 nM`), proved from `e < 2.72`. -/
private lemma log_shp099_lt_neg16 : Real.log ((92 : ℝ) / 10 ^ 9) < -16 := by
  have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp16 : Real.exp 16 < (272 / 100 : ℝ) ^ 16 := by
    have h16 : Real.exp 16 = (Real.exp 1) ^ 16 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h16]
    exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hbound : (272 / 100 : ℝ) ^ 16 < (10 ^ 9 : ℝ) / 92 := by norm_num
  have hlt : Real.exp 16 < (10 ^ 9 : ℝ) / 92 := lt_trans hexp16 hbound
  have hneg : (92 : ℝ) / 10 ^ 9 < Real.exp (-16) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 9) (Real.exp_pos 16)]
    have h92 : (92 : ℝ) * Real.exp 16 < 10 ^ 9 := by
      have := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 92)
      linarith
    linarith
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 92 / 10 ^ 9)]
  exact hneg

/-- Sum of `f p.1 + f p.2` over strict pairs `p.2 < p.1` in `Fin N` equals `(N - 1) * ∑ i, f i`. -/
private lemma sum_strictPairs_add (N : ℕ) (f : Fin N → ℝ) :
    ∑ p ∈ strictPairs N, (f p.1 + f p.2) = ((N : ℝ) - 1) * ∑ i : Fin N, f i := by
  let upper : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2)
  let diag : Finset (Fin N × Fin N) :=
    (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 = p.2)
  have hswap : ∑ p ∈ strictPairs N, f p.2 = ∑ p ∈ upper, f p.1 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [strictPairs, upper, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
    · intro p _ q _ hpq
      exact Prod.swap_injective hpq
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_coe, strictPairs, upper, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact hp
    · intro p _; rfl
  have hdisj1 : Disjoint (strictPairs N) upper := by
    unfold strictPairs
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hdisj2 : Disjoint (strictPairs N ∪ upper) diag := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [strictPairs, upper, diag, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with hlt | hgt
    · exact ne_of_lt hlt hp2.symm
    · exact ne_of_lt hgt hp2
  have hunion : (strictPairs N ∪ upper) ∪ diag = Finset.univ := by
    ext p
    simp only [strictPairs, upper, diag, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h2
    · exact Or.inl (Or.inl h3)
  have htot : ∑ p : Fin N × Fin N, f p.1 = (N : ℝ) * ∑ i : Fin N, f i := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hdiag : ∑ p ∈ diag, f p.1 = ∑ i : Fin N, f i := by
    refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
    · intro p _; exact Finset.mem_coe.mpr (Finset.mem_univ p.1)
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact Prod.ext hpq (hp.symm.trans (hpq.trans hq))
    · intro i _
      refine ⟨(i, i), ?_, rfl⟩
      simp only [Finset.mem_coe, diag, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro p _; rfl
  have hsplit : ∑ p : Fin N × Fin N, f p.1 =
      (∑ p ∈ strictPairs N, f p.1) + (∑ p ∈ upper, f p.1) + ∑ p ∈ diag, f p.1 := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  rw [Finset.sum_add_distrib, hswap]
  linarith

/-- Partition of `strictPairs N` with respect to a fragment subset `P` and its complement `Pᶜ`. -/
private lemma sum_strictPairs_partition {N : ℕ} (P : Finset (Fin N)) (g : Fin N → Fin N → ℝ)
    (hsym : ∀ i j, g i j = g j i) :
    ∑ p ∈ strictPairs N, g p.1 p.2 =
      (∑ p ∈ strictPairsOn P, g p.1 p.2) +
      (∑ p ∈ strictPairsOn Pᶜ, g p.1 p.2) +
      ∑ i ∈ P, ∑ j ∈ Pᶜ, g i j := by
  let S1 := strictPairsOn P
  let S2 := strictPairsOn Pᶜ
  let S3 := (P ×ˢ Pᶜ).filter (fun p => p.2 < p.1)
  let S4 := (Pᶜ ×ˢ P).filter (fun p => p.2 < p.1)
  let S3' := (P ×ˢ Pᶜ).filter (fun p => p.1 < p.2)
  have h12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, strictPairsOn, Finset.mem_filter, Finset.mem_product,
      Finset.mem_compl] at hp1 hp2
    exact hp2.1.1 hp1.1.1
  have h123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, S3, strictPairsOn, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_compl] at hp1 hp2
    rcases hp1 with h1 | h2
    · exact hp2.1.2 h1.1.2
    · exact h2.1.1 hp2.1.1
  have h1234 : Disjoint ((S1 ∪ S2) ∪ S3) S4 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S1, S2, S3, S4, strictPairsOn, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_compl] at hp1 hp2
    rcases hp1 with (h1 | h2) | h3
    · exact hp2.1.1 h1.1.1
    · exact h2.1.2 hp2.1.2
    · exact hp2.1.1 h3.1.1
  have hunion : ((S1 ∪ S2) ∪ S3) ∪ S4 = strictPairs N := by
    ext p
    simp only [S1, S2, S3, S4, strictPairsOn, strictPairs, Finset.mem_union,
      Finset.mem_filter, Finset.mem_product, Finset.mem_compl, Finset.mem_univ, true_and]
    by_cases h1 : p.1 ∈ P <;> by_cases h2 : p.2 ∈ P <;> simp [h1, h2]
  have hswap4 : ∑ p ∈ S4, g p.1 p.2 = ∑ p ∈ S3', g p.1 p.2 := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S4, S3', Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _ q _ hpq; exact Prod.swap_injective hpq
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [Finset.mem_coe, S4, S3', Finset.mem_filter, Finset.mem_product, Finset.mem_compl,
        Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _; exact hsym p.1 p.2
  have hdisj3 : Disjoint S3 S3' := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact lt_asymm h1 h2
  have hunion3 : S3 ∪ S3' = P ×ˢ Pᶜ := by
    ext p
    simp only [S3, S3', Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_compl]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ⟨hp1, hp2⟩
      have hne : p.1 ≠ p.2 := fun heq => hp2 (heq ▸ hp1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨⟨hp1, hp2⟩, hlt⟩
      · exact Or.inl ⟨⟨hp1, hp2⟩, hgt⟩
  have hcross : (∑ p ∈ S3, g p.1 p.2) + ∑ p ∈ S4, g p.1 p.2 = ∑ i ∈ P, ∑ j ∈ Pᶜ, g i j := by
    rw [hswap4, ← Finset.sum_union hdisj3, hunion3, Finset.sum_product]
  rw [← hunion, Finset.sum_union h1234, Finset.sum_union h123, Finset.sum_union h12]
  linarith

/-- Sum of squared deviations is nonnegative and vanishes iff all entries are equal. -/
private lemma sum_fluct_zero {M : ℕ} (hM : 0 < M) (E : Fin M → ℝ) :
    ∑ m : Fin M, fluctEnergy M E m = 0 := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  unfold fluctEnergy meanEnergy
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hMr]
  ring

/-- `4×4` determinant expansion along the first row via `Matrix.det_succ_row_zero`. -/
private lemma det_fin4 (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.det A =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
               A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
               A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.isValue]
  have hs0 : ∀ k : Fin 3, (0 : Fin 4).succAbove k = k.succ := fun k => by fin_cases k <;> rfl
  have hs10 : (1 : Fin 4).succAbove 0 = 0 := by rfl
  have hs11 : (1 : Fin 4).succAbove 1 = 2 := by rfl
  have hs12 : (1 : Fin 4).succAbove 2 = 3 := by rfl
  have hs20 : (2 : Fin 4).succAbove 0 = 0 := by rfl
  have hs21 : (2 : Fin 4).succAbove 1 = 1 := by rfl
  have hs22 : (2 : Fin 4).succAbove 2 = 3 := by rfl
  have hs30 : (3 : Fin 4).succAbove 0 = 0 := by rfl
  have hs31 : (3 : Fin 4).succAbove 1 = 1 := by rfl
  have hs32 : (3 : Fin 4).succAbove 2 = 2 := by rfl
  have h2s : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [hs0, hs10, hs11, hs12, hs20, hs21, hs22, hs30, hs31, hs32, h2s,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, pow_zero, pow_one]
  ring

/-- Expansion of a sum over `Fin 9` into its 9 explicit summands. -/
private lemma sum_univ_nine {α : Type} [AddCommMonoid α] (f : Fin 9 → α) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

/-- Elementary Cauchy-Schwarz inequality `(∑_{i : Fin n} a_i)² ≤ n * ∑_{i : Fin n} a_i²`. -/
private lemma sq_sum_le_card_mul_sum_sq_fin (n : ℕ) (a : Fin n → ℝ) :
    (∑ i : Fin n, a i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (a i) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
      2 * ((n : ℝ) * (∑ i : Fin n, (a i) ^ 2) - (∑ i : Fin n, a i) ^ 2) := by
    have h1 : ∀ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 =
        (n : ℝ) * (a i) ^ 2 - 2 * a i * (∑ j : Fin n, a j) + ∑ j : Fin n, (a j) ^ 2 := by
      intro i
      have hsub : ∀ j : Fin n, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * a i * a j + (a j) ^ 2 :=
        fun j => by ring
      simp_rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : ∑ i : Fin n, 2 * a i = 2 * ∑ i : Fin n, a i := by rw [← Finset.mul_sum]
    rw [h2]
    ring
  linarith

/-! ### Theorem Suite 1: Eq. (1) Sign Reversal, Log Base-10 Ratio & Cheng-Prusoff Discrepancy -/

/-- **Theorem Suite 1 (`solution_eq1_sign_log_and_cheng_prusoff`)**:
    Audits verbatim Eq. (1) (`ΔG_bind = -k_B T log(K_d) ≈ -k_B T log(IC_50)`) against
    thermodynamics and Table 2 Footnote b (`ΔG_exp ≈ +k_B T log IC_50`), proving:
    1. Exact sign reversal (`dGBindEq1Pub = -dGBindTherm`) and dissociation-vs-association
       identity `RT ln(K_d) = -RT ln(1 / K_d)`.
    2. **Published Erratum 1a**: For every sub-molar binder (`0 < K_d < 1 M`), repaired
       `ΔG_bind° < 0` (favorable binding) while Eq. (1) yields `ΔG_bind^{Eq1} > 0`
       (unfavorable), differing by `-2 RT ln(K_d) > 0`.
    3. **Published Erratum 1b**: Base-10 misreading of `log` differs from natural `ln` by
       exact factor `ln 10 > 2`, and `k_B T` differs from molar `R T = N_A k_B T` by `N_A`.
    4. Exact competitive Cheng-Prusoff absolute bias `+RT ln(1 + [S]/K_m) > 0` (flipped to
       negative under Eq. 1) and exact cancellation in relative binding free energy `ΔΔG`.
    5. Strict affinity monotonicity in `K_d` and concrete SHP099 witness (`IC_50 = 92 nM`). -/
theorem solution_eq1_sign_log_and_cheng_prusoff :
    (∀ RT Kd : ℝ, dGBindEq1Pub RT Kd = -dGBindTherm RT Kd) ∧
    (∀ RT Kd : ℝ, 0 < Kd → dGBindTherm RT Kd = -RT * Real.log (1 / Kd)) ∧
    (∀ RT Kd : ℝ, 0 < RT → 0 < Kd → Kd < 1 →
      dGBindTherm RT Kd < 0 ∧
      0 < dGBindEq1Pub RT Kd ∧
      dGBindEq1Pub RT Kd - dGBindTherm RT Kd = -2 * RT * Real.log Kd ∧
      0 < dGBindEq1Pub RT Kd - dGBindTherm RT Kd) ∧
    (∀ RT Kd : ℝ,
      dGBindLog10 RT Kd = dGBindTherm RT Kd / Real.log 10 ∧
      dGBindTherm RT Kd = Real.log 10 * dGBindLog10 RT Kd) ∧
    (2 < Real.log 10) ∧
    (∀ (p : ThermalParams) (Kd : ℝ),
      dGBindTherm (molarRT p) Kd = p.NA * dGBindTherm (kBT p) Kd) ∧
    (∀ RT Ki S Km : ℝ, 0 < RT → 0 < Ki → 0 < S → 0 < Km →
      dGBindTherm RT (chengPrusoffIC50 Ki S Km) - dGBindTherm RT Ki =
        chengPrusoffShift RT S Km ∧
      0 < chengPrusoffShift RT S Km ∧
      dGBindEq1Pub RT (chengPrusoffIC50 Ki S Km) - dGBindEq1Pub RT Ki =
        -chengPrusoffShift RT S Km ∧
      -chengPrusoffShift RT S Km < 0) ∧
    (∀ RT Ki1 Ki2 S Km : ℝ, 0 < Ki1 → 0 < Ki2 → 0 ≤ S → 0 < Km →
      dGBindTherm RT (chengPrusoffIC50 Ki2 S Km) -
        dGBindTherm RT (chengPrusoffIC50 Ki1 S Km) =
        dGBindTherm RT Ki2 - dGBindTherm RT Ki1 ∧
      dGBindTherm RT Ki2 - dGBindTherm RT Ki1 = RT * Real.log (Ki2 / Ki1)) ∧
    (∀ RT Kd1 Kd2 : ℝ, 0 < RT → 0 < Kd1 → Kd1 < Kd2 →
      dGBindTherm RT Kd1 < dGBindTherm RT Kd2) ∧
    (dGBindTherm (molarRT witnessThermal298) (92 / 10 ^ 9) < -(94 / 10) ∧
      94 / 10 < dGBindEq1Pub (molarRT witnessThermal298) (92 / 10 ^ 9)) := by
  have hlog10_pos : 0 < Real.log 10 := lt_trans (by norm_num) two_lt_log_ten
  refine ⟨?_, ?_, ?_, ?_, two_lt_log_ten, ?_, ?_, ?_, ?_, ?_⟩
  · intro RT Kd; unfold dGBindEq1Pub dGBindTherm; ring
  · intro RT Kd hKd
    unfold dGBindTherm
    rw [one_div, Real.log_inv]
    ring
  · intro RT Kd hRT hKd hKd1
    have hlogneg : Real.log Kd < 0 := Real.log_neg hKd hKd1
    unfold dGBindTherm dGBindEq1Pub
    refine ⟨mul_neg_of_pos_of_neg hRT hlogneg, ?_, by ring, ?_⟩
    · nlinarith
    · nlinarith
  · intro RT Kd
    unfold dGBindLog10 dGBindTherm Real.logb
    constructor
    · ring
    · field_simp [hlog10_pos.ne']
  · intro p Kd
    unfold dGBindTherm molarRT kBT
    ring
  · intro RT Ki S Km hRT hKi hS hKm
    have hfac : 0 < 1 + S / Km := by positivity
    have hfac1 : 1 < 1 + S / Km := lt_add_of_pos_right 1 (div_pos hS hKm)
    have hlogpos : 0 < Real.log (1 + S / Km) := Real.log_pos hfac1
    have hprod : Real.log (chengPrusoffIC50 Ki S Km) = Real.log Ki + Real.log (1 + S / Km) := by
      unfold chengPrusoffIC50
      exact Real.log_mul hKi.ne' hfac.ne'
    unfold dGBindTherm dGBindEq1Pub chengPrusoffShift
    rw [hprod]
    refine ⟨by ring, mul_pos hRT hlogpos, by ring, ?_⟩
    nlinarith [mul_pos hRT hlogpos]
  · intro RT Ki1 Ki2 S Km hKi1 hKi2 hS hKm
    have hfac : 0 < 1 + S / Km := by positivity
    have hprod1 : Real.log (chengPrusoffIC50 Ki1 S Km) = Real.log Ki1 + Real.log (1 + S / Km) := by
      unfold chengPrusoffIC50
      exact Real.log_mul hKi1.ne' hfac.ne'
    have hprod2 : Real.log (chengPrusoffIC50 Ki2 S Km) = Real.log Ki2 + Real.log (1 + S / Km) := by
      unfold chengPrusoffIC50
      exact Real.log_mul hKi2.ne' hfac.ne'
    unfold dGBindTherm
    rw [hprod1, hprod2, Real.log_div hKi2.ne' hKi1.ne']
    constructor <;> ring
  · intro RT Kd1 Kd2 hRT hKd1 hlt
    unfold dGBindTherm
    exact mul_lt_mul_of_pos_left (Real.log_lt_log hKd1 hlt) hRT
  · have hRT : molarRT witnessThermal298 = 296063 / 500000 := by
      unfold molarRT witnessThermal298; norm_num
    have hlog := log_shp099_lt_neg16
    unfold dGBindTherm dGBindEq1Pub
    rw [hRT]
    constructor <;> linarith

/-! ### Theorem Suite 2: Gas-Phase Cycle Cancellation, Deformation Optimality & Erratum 2 -/

/-- **Theorem Suite 2 (`solution_thermodynamic_cycle_and_deformation_audit`)**:
    Proves exact algebraic and physical properties of Eqs. (2)–(8):
    1. Exact `E_lig(com)` cancellation `ΔE_int + ΔE_lig^def = ΔH_bind^gas` (Eqs. 4–7) and
       exact equivalence with Eq. (8).
    2. **Published Erratum 2**: Under flexible protein binding (`E_pro(com) ≠ E_pro`), the
       exact gas-phase enthalpy requires the protein deformation penalty `ΔE_pro^def =
       E_pro(com) - E_pro`; Eq. (6) reuses unbound `E_pro`, so Eq. (5) and Eq. (8) omit
       `ΔE_pro^def` (vanishing iff `E_pro(com) = E_pro`, and systematically over-favoring
       binding whenever the unbound receptor is a conformational energy minimum).
    3. Global conformational optimality implies `ΔE_lig^def ≥ 0`, with equality iff the bound
       conformation is itself a global minimum.
    4. All 9 Table 2 SHP-2 complexes have `ΔE_lig^def > 0`, yet their unweighted Eq. (8) sum
       `ΔE_int + ΔE_lig^def + ΔG^sol` exceeds `+50 kcal/mol` (vs. `ΔG_exp < -6 kcal/mol`),
       formally proving why FMOScore requires empirical linear rescaling. -/
theorem solution_thermodynamic_cycle_and_deformation_audit :
    (∀ c : BindingCycleEnergies,
      dHGasEq5 (dEIntEq6 c.E_com c.E_pro c.E_lig_com) (dELigDefEq7 c.E_lig_com c.E_lig) =
        dHGasEq4 c.E_com c.E_pro c.E_lig) ∧
    (∀ c : BindingCycleEnergies,
      dGBindEq2 (dGGasEq3 (dHGasEq4 c.E_com c.E_pro c.E_lig) c.TdS_gas) c.dG_sol =
        dGBindEq8 (dEIntEq6 c.E_com c.E_pro c.E_lig_com)
          (dELigDefEq7 c.E_lig_com c.E_lig) c.TdS_gas c.dG_sol) ∧
    (∀ c : BindingCycleEnergies,
      dHGasInducedFit c = dHGasEq4 c.E_com c.E_pro c.E_lig ∧
      dEIntEq6 c.E_com c.E_pro c.E_lig_com - dEIntBound c.E_com c.E_pro_com c.E_lig_com =
        dEProDef c.E_pro_com c.E_pro ∧
      dHGasEq4 c.E_com c.E_pro c.E_lig -
        dHGasEq5 (dEIntBound c.E_com c.E_pro_com c.E_lig_com)
          (dELigDefEq7 c.E_lig_com c.E_lig) =
        dEProDef c.E_pro_com c.E_pro ∧
      (dHGasEq4 c.E_com c.E_pro c.E_lig =
        dHGasEq5 (dEIntBound c.E_com c.E_pro_com c.E_lig_com)
          (dELigDefEq7 c.E_lig_com c.E_lig) ↔ c.E_pro_com = c.E_pro)) ∧
    (∀ (Conf : Type) (E : Conf → ℝ) (qMin qBound : Conf),
      (∀ q : Conf, E qMin ≤ E q) →
      0 ≤ dELigDefEq7 (E qBound) (E qMin) ∧
      (dELigDefEq7 (E qBound) (E qMin) = 0 ↔ E qBound = E qMin)) ∧
    (∀ i : Fin 9,
      0 < (shp2Table9 i).dE_def ∧
      50 < dGUnweightedFMOScore (shp2Table9 i).dE_int (shp2Table9 i).dE_def
        (shp2Table9 i).dG_sol ∧
      (shp2Table9 i).dG_exp < -6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c; unfold dHGasEq5 dEIntEq6 dELigDefEq7 dHGasEq4; ring
  · intro c; unfold dGBindEq2 dGGasEq3 dHGasEq4 dGBindEq8 dEIntEq6 dELigDefEq7; ring
  · intro c
    unfold dHGasInducedFit dEIntBound dELigDefEq7 dEProDef dHGasEq4 dEIntEq6 dHGasEq5
    refine ⟨by ring, by ring, by ring, ?_⟩
    constructor <;> intro h <;> linarith
  · intro Conf E qMin qBound hmin
    have hle : E qMin ≤ E qBound := hmin qBound
    unfold dELigDefEq7
    exact ⟨sub_nonneg.mpr hle, sub_eq_zero⟩
  · intro i
    fin_cases i <;>
      dsimp [shp2Table9, dGUnweightedFMOScore, shp099, cmp1, cmp2, cmp3, cmp4,
        cmp5, cmp6, cmp7, cmp8] <;>
      norm_num

/-! ### Theorem Suite 3: FMO2 Many-Body Collapse & PIEDA Additive Separability (Eqs. 9–10) -/

/-- **Theorem Suite 3 (`solution_fmo2_manybody_and_pieda_additivity`)**:
    Proves the exact combinatorial and algebraic structure of Eqs. (9)–(10):
    1. Exact Kitaura-Fedorov FMO2 monomer-multiplicity collapse for every `N : ℕ`:
       `E_FMO2 = ∑_{I>J} E_{IJ} - (N - 2) ∑_I E_I`.
    2. Exact two-body completeness for dimers (`N = 2`) and additive separability for
       non-interacting fragments.
    3. Exact protein-ligand partition theorem: for any fragment partition `(P, Pᶜ)` with
       symmetric dimer energies, `E_FMO2(P ∪ L) - E_FMO2(P) - E_FMO2(L) = ∑_{i∈P, j∈L} ΔE_{ij}^int`,
       rigorously justifying the paper's identification of `ΔE_int` with the IFIE sum under
       frozen fragment self-energies.
    4. Exact PIEDA four-component additive separability (`ES + EX + CT+MIX + DI`),
       Hartree-Fock vs. MP2-correlation split, scalar homogeneity, and transparent SHP099
       Section 2.5 integer-rounding accounting (`-140` vs `-141.73 kcal/mol`, gap `1.73 < 2`). -/
theorem solution_fmo2_manybody_and_pieda_additivity :
    (∀ (N : ℕ) (E_mon : Fin N → ℝ) (E_dim : Fin N → Fin N → ℝ),
      fmo2Energy N E_mon E_dim =
        (∑ p ∈ strictPairs N, E_dim p.1 p.2) - ((N : ℝ) - 2) * ∑ i : Fin N, E_mon i) ∧
    (∀ (E_mon : Fin 2 → ℝ) (E_dim : Fin 2 → Fin 2 → ℝ),
      fmo2Energy 2 E_mon E_dim = E_dim 1 0) ∧
    (∀ (N : ℕ) (E_mon : Fin N → ℝ) (E_dim : Fin N → Fin N → ℝ),
      (∀ i j : Fin N, j < i → E_dim i j = E_mon i + E_mon j) →
      fmo2Energy N E_mon E_dim = ∑ i : Fin N, E_mon i) ∧
    (∀ (N : ℕ) (P : Finset (Fin N)) (E_mon : Fin N → ℝ) (E_dim : Fin N → Fin N → ℝ),
      (∀ i j : Fin N, E_dim i j = E_dim j i) →
      fmo2Energy N E_mon E_dim - fmo2SubEnergy P E_mon E_dim - fmo2SubEnergy Pᶜ E_mon E_dim =
        ∑ i ∈ P, ∑ j ∈ Pᶜ, ifie E_mon E_dim i j) ∧
    (∀ (α : Type) (S : Finset α) (f : α → PiedaTerm),
      (∑ r ∈ S, piedaTotal (f r)) =
        (∑ r ∈ S, (f r).es) + (∑ r ∈ S, (f r).ex) +
        (∑ r ∈ S, (f r).ctMix) + (∑ r ∈ S, (f r).di) ∧
      (∑ r ∈ S, piedaTotal (f r)) =
        (∑ r ∈ S, piedaHF (f r)) + (∑ r ∈ S, piedaCorr (f r))) ∧
    (∀ (c : ℝ) (t : PiedaTerm), piedaTotal (piedaScale c t) = c * piedaTotal t) ∧
    (piedaTotal witnessPiedaSHP099 = -140 ∧
      piedaTotal witnessPiedaSHP099 - shp099.dE_int = 173 / 100 ∧
      |piedaTotal witnessPiedaSHP099 - shp099.dE_int| < 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N E_mon E_dim
    unfold fmo2Energy
    have hsplit : ∑ p ∈ strictPairs N, (E_dim p.1 p.2 - E_mon p.1 - E_mon p.2) =
        (∑ p ∈ strictPairs N, E_dim p.1 p.2) - ∑ p ∈ strictPairs N, (E_mon p.1 + E_mon p.2) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro p _; ring
    rw [hsplit, sum_strictPairs_add]
    ring
  · intro E_mon E_dim
    unfold fmo2Energy strictPairs
    have hsp : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.2 < p.1) = {(1, 0)} := by
      decide
    rw [hsp, Finset.sum_singleton, Fin.sum_univ_two]
    ring
  · intro N E_mon E_dim hzero
    unfold fmo2Energy
    have hsum0 : ∑ p ∈ strictPairs N, (E_dim p.1 p.2 - E_mon p.1 - E_mon p.2) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro p hp
      simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hzero p.1 p.2 hp]
      ring
    rw [hsum0, add_zero]
  · intro N P E_mon E_dim hsym
    have hsym_ifie : ∀ i j : Fin N, ifie E_mon E_dim i j = ifie E_mon E_dim j i := by
      intro i j; unfold ifie; rw [hsym i j]; ring
    have hmon : ∑ i : Fin N, E_mon i = (∑ i ∈ P, E_mon i) + ∑ i ∈ Pᶜ, E_mon i := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hpair := sum_strictPairs_partition P (ifie E_mon E_dim) hsym_ifie
    unfold fmo2Energy fmo2SubEnergy
    change ((∑ i : Fin N, E_mon i) + ∑ p ∈ strictPairs N, ifie E_mon E_dim p.1 p.2) -
        ((∑ i ∈ P, E_mon i) + ∑ p ∈ strictPairsOn P, ifie E_mon E_dim p.1 p.2) -
        ((∑ i ∈ Pᶜ, E_mon i) + ∑ p ∈ strictPairsOn Pᶜ, ifie E_mon E_dim p.1 p.2) =
      ∑ i ∈ P, ∑ j ∈ Pᶜ, ifie E_mon E_dim i j
    linarith
  · intro α S f
    constructor
    · simp only [piedaTotal, Finset.sum_add_distrib]
    · simp only [piedaTotal, piedaHF, piedaCorr, Finset.sum_add_distrib]
  · intro c t; unfold piedaTotal piedaScale; ring
  · unfold piedaTotal witnessPiedaSHP099 shp099
    norm_num

/-! ### Theorem Suite 4: Interaction Entropy Statistical Mechanics (Eq. 11) -/

/-- **Theorem Suite 4 (`solution_interaction_entropy_jensen_and_bounds`)**:
    Proves exact statistical-mechanical theorems for Duan et al.'s Interaction Entropy Eq. (11)
    (`-T ΔS = k_B T ln ⟨exp(β ΔE_pl^int)⟩`, `β = 1 / (k_B T)`):
    1. Zero-mean fluctuations and exact energy-shift invariance.
    2. Universal non-negativity `-T ΔS ≥ 0` (`ΔS ≤ 0`) via `e^u ≥ 1 + u`, with equality iff
       the trajectory is constant (`E_m = ⟨E⟩` for all `m`) and strict positivity whenever
       any two snapshots differ (mathematically proving IE can never model entropy-driven
       binding `ΔS > 0`, as encountered in Section 2.2's HIF-2α failure).
    3. Two-sided extreme-value dominance bounds `δ_{m₀} - k_B T ln M ≤ -T ΔS ≤ U` explaining
       outlier sensitivity in 100,000-frame MD exponential averaging.
    4. Joint temperature-energy scaling homogeneity, exact two-state `k_B T ln cosh(a / k_B T)`
       formula, and exact Gaussian cumulant limit `σ² / (2 k_B T) ≥ 0`. -/
theorem solution_interaction_entropy_jensen_and_bounds :
    (∀ (M : ℕ) (_ : 0 < M) (E : Fin M → ℝ),
      ∑ m : Fin M, fluctEnergy M E m = 0) ∧
    (∀ (M : ℕ) (_ : 0 < M) (kBTval : ℝ) (E : Fin M → ℝ) (c : ℝ),
      ieNegTdS M kBTval (fun m => E m + c) = ieNegTdS M kBTval E) ∧
    (∀ (M : ℕ) (_ : 0 < M) (kBTval : ℝ) (_ : 0 < kBTval) (E : Fin M → ℝ),
      0 ≤ ieNegTdS M kBTval E ∧
      (ieNegTdS M kBTval E = 0 ↔ ∀ m : Fin M, E m = meanEnergy M E)) ∧
    (∀ (M : ℕ) (_ : 0 < M) (kBTval : ℝ) (_ : 0 < kBTval) (E : Fin M → ℝ),
      (∃ m1 m2 : Fin M, E m1 ≠ E m2) → 0 < ieNegTdS M kBTval E) ∧
    (∀ (M : ℕ) (_ : 0 < M) (kBTval : ℝ) (_ : 0 < kBTval) (E : Fin M → ℝ),
      (∀ m0 : Fin M, fluctEnergy M E m0 - kBTval * Real.log (M : ℝ) ≤ ieNegTdS M kBTval E) ∧
      (∀ U : ℝ, (∀ m : Fin M, fluctEnergy M E m ≤ U) → ieNegTdS M kBTval E ≤ U)) ∧
    (∀ (M : ℕ) (_ : 0 < M) (kBTval lam : ℝ) (_ : 0 < lam) (E : Fin M → ℝ),
      ieNegTdS M (lam * kBTval) (fun m => lam * E m) = lam * ieNegTdS M kBTval E) ∧
    (∀ (kBTval mu a : ℝ) (_ : 0 < kBTval),
      ieNegTdS 2 kBTval (twoStateTrajectory mu a) =
        kBTval * Real.log (Real.cosh (a / kBTval))) ∧
    (∀ (kBTval sigma : ℝ) (_ : 0 < kBTval),
      kBTval * Real.log (Real.exp ((1 / kBTval) ^ 2 * sigma ^ 2 / 2)) =
        sigma ^ 2 / (2 * kBTval) ∧
      0 ≤ sigma ^ 2 / (2 * kBTval)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M hM E; exact sum_fluct_zero hM E
  · intro M hM kBTval E c
    have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hfluct : ∀ m : Fin M, fluctEnergy M (fun k => E k + c) m = fluctEnergy M E m := by
      intro m
      unfold fluctEnergy meanEnergy
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hMr]
      ring
    unfold ieNegTdS
    have hsum_eq : ∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M (fun k => E k + c) m) =
        ∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m) :=
      Finset.sum_congr rfl fun m _ => by rw [hfluct m]
    rw [hsum_eq]
  · intro M hM kBTval hkBT E
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsum_fluct : ∑ m : Fin M, fluctEnergy M E m = 0 := sum_fluct_zero hM E
    have hsum_le : (M : ℝ) ≤ ∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m) := by
      have h1 : ∑ m : Fin M, ((1 / kBTval) * fluctEnergy M E m + 1) ≤
          ∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m) :=
        Finset.sum_le_sum fun m _ => Real.add_one_le_exp _
      have h2 : ∑ m : Fin M, ((1 / kBTval) * fluctEnergy M E m + 1) = (M : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_fluct, mul_zero, zero_add,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    have havg_ge : 1 ≤ (∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ) := by
      rw [one_le_div hMpos]
      exact hsum_le
    constructor
    · unfold ieNegTdS
      exact mul_nonneg hkBT.le (Real.log_nonneg havg_ge)
    · constructor
      · intro hzero
        unfold ieNegTdS at hzero
        have hlog0 : Real.log ((∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ)) = 0 :=
          (mul_eq_zero.mp hzero).resolve_left hkBT.ne'
        have havg_pos : 0 < (∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ) :=
          lt_of_lt_of_le zero_lt_one havg_ge
        have havg_eq : (∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ) = 1 := by
          by_contra hne
          have hgt : 1 < (∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ) :=
            lt_of_le_of_ne havg_ge (Ne.symm hne)
          exact (Real.log_pos hgt).ne' hlog0
        have hsum_eq : ∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m) = (M : ℝ) := by
          rwa [div_eq_one_iff_eq hMpos.ne'] at havg_eq
        intro m
        by_contra hne
        have hfl_ne : fluctEnergy M E m ≠ 0 := sub_ne_zero.mpr hne
        have hu_ne : (1 / kBTval) * fluctEnergy M E m ≠ 0 :=
          mul_ne_zero (one_div_ne_zero hkBT.ne') hfl_ne
        have hstrict : ∑ k : Fin M, ((1 / kBTval) * fluctEnergy M E k + 1) <
            ∑ k : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E k) :=
          Finset.sum_lt_sum (fun k _ => Real.add_one_le_exp _)
            ⟨m, Finset.mem_univ m, Real.add_one_lt_exp hu_ne⟩
        have h2 : ∑ k : Fin M, ((1 / kBTval) * fluctEnergy M E k + 1) = (M : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_fluct, mul_zero, zero_add,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        linarith
      · intro hall
        unfold ieNegTdS
        have hsumM : ∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m) = (M : ℝ) := by
          have hone : ∀ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m) = 1 := by
            intro m
            unfold fluctEnergy
            rw [hall m, sub_self, mul_zero, Real.exp_zero]
          simp_rw [hone]
          simp
        rw [hsumM, div_self hMpos.ne', Real.log_one, mul_zero]
  · intro M hM kBTval hkBT E ⟨m1, m2, hne⟩
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsum_fluct : ∑ m : Fin M, fluctEnergy M E m = 0 := sum_fluct_zero hM E
    have hex : ∃ m : Fin M, fluctEnergy M E m ≠ 0 := by
      by_contra hall
      push Not at hall
      have h1 : E m1 = meanEnergy M E := sub_eq_zero.mp (hall m1)
      have h2 : E m2 = meanEnergy M E := sub_eq_zero.mp (hall m2)
      exact hne (h1.trans h2.symm)
    rcases hex with ⟨m0, hm0⟩
    have hu_ne : (1 / kBTval) * fluctEnergy M E m0 ≠ 0 :=
      mul_ne_zero (one_div_ne_zero hkBT.ne') hm0
    have hstrict : ∑ k : Fin M, ((1 / kBTval) * fluctEnergy M E k + 1) <
        ∑ k : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E k) :=
      Finset.sum_lt_sum (fun k _ => Real.add_one_le_exp _)
        ⟨m0, Finset.mem_univ m0, Real.add_one_lt_exp hu_ne⟩
    have h2 : ∑ k : Fin M, ((1 / kBTval) * fluctEnergy M E k + 1) = (M : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_fluct, mul_zero, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have havg_gt : 1 < (∑ k : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E k)) / (M : ℝ) := by
      rw [one_lt_div hMpos]
      linarith
    unfold ieNegTdS
    exact mul_pos hkBT (Real.log_pos havg_gt)
  · intro M hM kBTval hkBT E
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    constructor
    · intro m0
      have hterm_le : Real.exp ((1 / kBTval) * fluctEnergy M E m0) ≤
          ∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m) :=
        Finset.single_le_sum (f := fun m => Real.exp ((1 / kBTval) * fluctEnergy M E m))
          (fun m _ => (Real.exp_pos _).le) (Finset.mem_univ m0)
      have hdiv_le : Real.exp ((1 / kBTval) * fluctEnergy M E m0) / (M : ℝ) ≤
          (∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ) :=
        div_le_div_of_nonneg_right hterm_le hMpos.le
      have hlog_le : Real.log (Real.exp ((1 / kBTval) * fluctEnergy M E m0) / (M : ℝ)) ≤
          Real.log ((∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ)) :=
        Real.log_le_log (div_pos (Real.exp_pos _) hMpos) hdiv_le
      rw [Real.log_div (Real.exp_pos _).ne' hMpos.ne', Real.log_exp] at hlog_le
      unfold ieNegTdS
      have hmul := mul_le_mul_of_nonneg_left hlog_le hkBT.le
      have hsimp : kBTval * ((1 / kBTval) * fluctEnergy M E m0 - Real.log (M : ℝ)) =
          fluctEnergy M E m0 - kBTval * Real.log (M : ℝ) := by
        field_simp [hkBT.ne']
      linarith
    · intro U hU
      have hsum_le : ∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m) ≤
          (M : ℝ) * Real.exp ((1 / kBTval) * U) := by
        calc ∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)
            ≤ ∑ _m : Fin M, Real.exp ((1 / kBTval) * U) := by
              refine Finset.sum_le_sum fun m _ => Real.exp_le_exp.mpr ?_
              exact mul_le_mul_of_nonneg_left (hU m) (by positivity)
          _ = (M : ℝ) * Real.exp ((1 / kBTval) * U) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have havg_le : (∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ) ≤
          Real.exp ((1 / kBTval) * U) := by
        rw [div_le_iff₀ hMpos]
        linarith
      have havg_pos : 0 < (∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ) := by
        refine div_pos ?_ hMpos
        have ⟨m0⟩ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
        exact lt_of_lt_of_le (Real.exp_pos _)
          (Finset.single_le_sum (f := fun m => Real.exp ((1 / kBTval) * fluctEnergy M E m))
            (fun m _ => (Real.exp_pos _).le) (Finset.mem_univ m0))
      have hlog_le : Real.log ((∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ)) ≤
          (1 / kBTval) * U := by
        rw [← Real.log_exp ((1 / kBTval) * U)]
        exact Real.log_le_log havg_pos havg_le
      unfold ieNegTdS
      have hmul := mul_le_mul_of_nonneg_left hlog_le hkBT.le
      have hsimp : kBTval * ((1 / kBTval) * U) = U := by field_simp [hkBT.ne']
      linarith
  · intro M _ kBTval lam hlam E
    have hfluct : ∀ m : Fin M,
        (1 / (lam * kBTval)) * fluctEnergy M (fun k => lam * E k) m =
          (1 / kBTval) * fluctEnergy M E m := by
      intro m
      unfold fluctEnergy meanEnergy
      rw [← Finset.mul_sum]
      field_simp [hlam.ne']
    unfold ieNegTdS
    have hsum_eq : (∑ m : Fin M, Real.exp ((1 / (lam * kBTval)) * fluctEnergy M (fun k => lam * E k) m)) =
        ∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m) := by
      refine Finset.sum_congr rfl ?_
      intro m _; rw [hfluct m]
    rw [hsum_eq]
    ring
  · intro kBTval mu a hkBT
    unfold ieNegTdS fluctEnergy meanEnergy twoStateTrajectory
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    have h0 : mu + a - (mu + a + (mu - a)) / 2 = a := by ring
    have h1 : mu - a - (mu + a + (mu - a)) / 2 = -a := by ring
    rw [h0, h1, Real.cosh_eq]
    have ha : (1 / kBTval) * a = a / kBTval := by ring
    have hna : (1 / kBTval) * -a = -(a / kBTval) := by ring
    rw [ha, hna]
  · intro kBTval sigma hkBT
    rw [Real.log_exp]
    constructor
    · field_simp [hkBT.ne']
    · positivity

/-! ### Theorem Suite 5: OLS & Ridge Regression Optimality, ANOVA & MUE-RMSE Bounds -/

/-- **Theorem Suite 5 (`solution_ols_ridge_optimality_and_metric_inequalities`)**:
    Proves exact optimization and evaluation-metric theorems for FMOScore regression:
    1. Exact global quadratic excess-loss identity for Ridge (`λ ≥ 0`) and OLS (`λ = 0`),
       implying global optimality and strict uniqueness whenever `λ > 0` and `n > 0`.
    2. For OLS (`λ = 0`, `n > 0`): zero-mean residuals (`mean ŷ = mean y`), orthogonality
       `∑ (y_i - ŷ_i)(ŷ_i - ȳ) = 0`, Pythagorean ANOVA decomposition `SST = SSR + SSE`, and
       `0 ≤ R² ≤ 1`.
    3. Nested-model monotonicity: adding any energy feature column (e.g., `ΔG^sol`, `ΔE_lig^def`,
       or `-T ΔS`) cannot increase optimal in-sample OLS `SSE`.
    4. Sharp Cauchy-Schwarz evaluation bounds `0 ≤ MUE ≤ RMSE ≤ √N · MUE` for every `n > 0`,
       with exact equality characterizations for uniform residuals (`MUE = RMSE`) and
       single-outlier residuals (`RMSE = √N · MUE`). -/
theorem solution_ols_ridge_optimality_and_metric_inequalities :
    (∀ (n p : ℕ) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ)
        (wStar : Fin p → ℝ) (bStar : ℝ),
      0 ≤ lam → IsRidgeStationary X y lam wStar bStar →
      ∀ (w : Fin p → ℝ) (b : ℝ),
        ridgeObj X y lam w b =
          ridgeObj X y lam wStar bStar +
          (∑ i : Fin n, (linPred X w b i - linPred X wStar bStar i) ^ 2) +
          lam * (∑ j : Fin p, (w j - wStar j) ^ 2) ∧
        ridgeObj X y lam wStar bStar ≤ ridgeObj X y lam w b) ∧
    (∀ (n p : ℕ) (_ : 0 < n) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ)
        (wStar : Fin p → ℝ) (bStar : ℝ),
      0 < lam → IsRidgeStationary X y lam wStar bStar →
      ∀ (w : Fin p → ℝ) (b : ℝ),
        ridgeObj X y lam w b = ridgeObj X y lam wStar bStar → w = wStar ∧ b = bStar) ∧
    (∀ (n p : ℕ) (_ : 0 < n) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
        (wStar : Fin p → ℝ) (bStar : ℝ),
      IsRidgeStationary X y 0 wStar bStar →
      sampleMean (linPred X wStar bStar) = sampleMean y ∧
      (∑ i : Fin n, (y i - linPred X wStar bStar i) *
        (linPred X wStar bStar i - sampleMean y)) = 0 ∧
      sst y = ssr y (linPred X wStar bStar) + sse X y wStar bStar ∧
      (0 < sst y →
        0 ≤ 1 - sse X y wStar bStar / sst y ∧ 1 - sse X y wStar bStar / sst y ≤ 1)) ∧
    (∀ (n p : ℕ) (X : Fin n → Fin p → ℝ) (z y : Fin n → ℝ)
        (wExt : Fin (p + 1) → ℝ) (bExt : ℝ),
      IsRidgeStationary (fun i => Fin.snoc (X i) (z i)) y 0 wExt bExt →
      ∀ (w : Fin p → ℝ) (b : ℝ),
        sse (fun i => Fin.snoc (X i) (z i)) y wExt bExt ≤ sse X y w b) ∧
    (∀ (n : ℕ) (_ : 0 < n) (r : Fin n → ℝ),
      0 ≤ mue n r ∧ mue n r ≤ rmse n r ∧ rmse n r ≤ Real.sqrt (n : ℝ) * mue n r) ∧
    (∀ (n : ℕ) (_ : 0 < n) (r : Fin n → ℝ) (c : ℝ),
      0 ≤ c → (∀ i : Fin n, |r i| = c) → mue n r = c ∧ rmse n r = c) ∧
    (∀ (n : ℕ) (_ : 0 < n) (r : Fin n → ℝ) (k : Fin n),
      (∀ i : Fin n, i ≠ k → r i = 0) → rmse n r = Real.sqrt (n : ℝ) * mue n r) := by
  have hQuad : ∀ (n p : ℕ) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ)
      (wStar : Fin p → ℝ) (bStar : ℝ),
      IsRidgeStationary X y lam wStar bStar →
      ∀ (w : Fin p → ℝ) (b : ℝ),
        ridgeObj X y lam w b =
          ridgeObj X y lam wStar bStar +
          (∑ i : Fin n, (linPred X w b i - linPred X wStar bStar i) ^ 2) +
          lam * (∑ j : Fin p, (w j - wStar j) ^ 2) := by
    intro n p X y lam wStar bStar ⟨hstatB, hstatW⟩ w b
    have hcross : ∑ i : Fin n,
        (y i - linPred X wStar bStar i) * (linPred X w b i - linPred X wStar bStar i) =
        lam * ∑ j : Fin p, wStar j * (w j - wStar j) := by
      have hdiff : ∀ i : Fin n,
          linPred X w b i - linPred X wStar bStar i =
            (∑ j : Fin p, X i j * (w j - wStar j)) + (b - bStar) := by
        intro i
        unfold linPred
        have hsum : (∑ j : Fin p, X i j * w j) - (∑ j : Fin p, X i j * wStar j) =
            ∑ j : Fin p, X i j * (w j - wStar j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      calc ∑ i : Fin n, (y i - linPred X wStar bStar i) *
              (linPred X w b i - linPred X wStar bStar i)
          = ∑ i : Fin n, ((y i - linPred X wStar bStar i) *
              (∑ j : Fin p, X i j * (w j - wStar j)) +
              (y i - linPred X wStar bStar i) * (b - bStar)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hdiff i]; ring
        _ = (∑ i : Fin n, ∑ j : Fin p,
              (y i - linPred X wStar bStar i) * (X i j * (w j - wStar j))) +
            (∑ i : Fin n, (y i - linPred X wStar bStar i)) * (b - bStar) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ j : Fin p, (∑ i : Fin n, X i j * (y i - linPred X wStar bStar i)) *
              (w j - wStar j) := by
            rw [hstatB, zero_mul, add_zero, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = lam * ∑ j : Fin p, wStar j * (w j - wStar j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hstatW j]; ring
    have hsse : sse X y w b =
        sse X y wStar bStar -
        2 * (∑ i : Fin n, (y i - linPred X wStar bStar i) *
          (linPred X w b i - linPred X wStar bStar i)) +
        ∑ i : Fin n, (linPred X w b i - linPred X wStar bStar i) ^ 2 := by
      unfold sse
      have hexp : ∀ i : Fin n,
          (y i - linPred X w b i) ^ 2 =
            (y i - linPred X wStar bStar i) ^ 2 -
            2 * ((y i - linPred X wStar bStar i) *
              (linPred X w b i - linPred X wStar bStar i)) +
            (linPred X w b i - linPred X wStar bStar i) ^ 2 := fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hpen : ∑ j : Fin p, (w j) ^ 2 =
        (∑ j : Fin p, (wStar j) ^ 2) +
        2 * (∑ j : Fin p, wStar j * (w j - wStar j)) +
        ∑ j : Fin p, (w j - wStar j) ^ 2 := by
      have hexp : ∀ j : Fin p,
          (w j) ^ 2 = (wStar j) ^ 2 + 2 * (wStar j * (w j - wStar j)) + (w j - wStar j) ^ 2 :=
        fun j => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    unfold ridgeObj
    rw [hsse, hcross, hpen]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p X y lam wStar bStar hlam hstat w b
    have hq := hQuad n p X y lam wStar bStar hstat w b
    refine ⟨hq, ?_⟩
    have h1 : 0 ≤ ∑ i : Fin n, (linPred X w b i - linPred X wStar bStar i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : 0 ≤ lam * ∑ j : Fin p, (w j - wStar j) ^ 2 :=
      mul_nonneg hlam (Finset.sum_nonneg fun j _ => sq_nonneg _)
    linarith
  · intro n p hn X y lam wStar bStar hlam hstat w b heq
    have hq := hQuad n p X y lam wStar bStar hstat w b
    have h1 : 0 ≤ ∑ i : Fin n, (linPred X w b i - linPred X wStar bStar i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : 0 ≤ lam * ∑ j : Fin p, (w j - wStar j) ^ 2 :=
      mul_nonneg hlam.le (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hsumW0 : ∑ j : Fin p, (w j - wStar j) ^ 2 = 0 := by
      have hlam0 : lam * ∑ j : Fin p, (w j - wStar j) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hlam0).resolve_left hlam.ne'
    have hw : w = wStar := by
      funext j
      have hj : (w j - wStar j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsumW0 j (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
    have hsumP0 : ∑ i : Fin n, (linPred X w b i - linPred X wStar bStar i) ^ 2 = 0 := by linarith
    have hi0 : (linPred X w b ⟨0, hn⟩ - linPred X wStar bStar ⟨0, hn⟩) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsumP0 ⟨0, hn⟩ (Finset.mem_univ _)
    have hb : b = bStar := by
      have hlin := sub_eq_zero.mp (sq_eq_zero_iff.mp hi0)
      unfold linPred at hlin
      rw [hw] at hlin
      linarith
    exact ⟨hw, hb⟩
  · intro n p hn X y wStar bStar ⟨hstatB, hstatW⟩
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmean : sampleMean (linPred X wStar bStar) = sampleMean y := by
      unfold sampleMean
      have hsumEq : ∑ i : Fin n, linPred X wStar bStar i = ∑ i : Fin n, y i := by
        have := Finset.sum_sub_distrib (s := Finset.univ) (f := y) (g := linPred X wStar bStar)
        linarith
      rw [hsumEq]
    have horth : ∑ i : Fin n,
        (y i - linPred X wStar bStar i) * (linPred X wStar bStar i - sampleMean y) = 0 := by
      calc ∑ i : Fin n, (y i - linPred X wStar bStar i) *
              (linPred X wStar bStar i - sampleMean y)
          = ∑ i : Fin n, ((y i - linPred X wStar bStar i) *
              (∑ j : Fin p, X i j * wStar j) +
              (y i - linPred X wStar bStar i) * (bStar - sampleMean y)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold linPred; ring
        _ = (∑ i : Fin n, ∑ j : Fin p,
              (y i - linPred X wStar bStar i) * (X i j * wStar j)) +
            (∑ i : Fin n, (y i - linPred X wStar bStar i)) * (bStar - sampleMean y) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ j : Fin p, (∑ i : Fin n, X i j * (y i - linPred X wStar bStar i)) * wStar j := by
            rw [hstatB, zero_mul, add_zero, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [hstatW j, zero_mul, zero_mul]
    have hanova : sst y = ssr y (linPred X wStar bStar) + sse X y wStar bStar := by
      unfold sst ssr sse
      have hexp : ∀ i : Fin n,
          (y i - sampleMean y) ^ 2 =
            (linPred X wStar bStar i - sampleMean y) ^ 2 +
            (y i - linPred X wStar bStar i) ^ 2 +
            2 * ((y i - linPred X wStar bStar i) *
              (linPred X wStar bStar i - sampleMean y)) := fun i => by ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [horth, mul_zero, add_zero]
    refine ⟨hmean, horth, hanova, ?_⟩
    intro hsst
    have hssr_nn : 0 ≤ ssr y (linPred X wStar bStar) :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsse_nn : 0 ≤ sse X y wStar bStar :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hle : sse X y wStar bStar ≤ sst y := by linarith
    constructor
    · rw [sub_nonneg, div_le_one hsst]; exact hle
    · have : 0 ≤ sse X y wStar bStar / sst y := div_nonneg hsse_nn hsst.le
      linarith
  · intro n p X z y wExt bExt hstat w b
    let wPad : Fin (p + 1) → ℝ := Fin.snoc w 0
    have hpred : ∀ i : Fin n,
        linPred (fun k => Fin.snoc (X k) (z k)) wPad b i = linPred X w b i := by
      intro i
      unfold linPred wPad
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    have hssePad : sse (fun k => Fin.snoc (X k) (z k)) y wPad b = sse X y w b := by
      unfold sse
      refine Finset.sum_congr rfl fun i _ => by rw [hpred i]
    have hq := hQuad n (p + 1) (fun k => Fin.snoc (X k) (z k)) y 0 wExt bExt hstat wPad b
    unfold ridgeObj at hq
    simp only [zero_mul, add_zero] at hq
    have h1 : 0 ≤ ∑ i : Fin n, (linPred (fun k => Fin.snoc (X k) (z k)) wPad b i -
        linPred (fun k => Fin.snoc (X k) (z k)) wExt bExt i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  · intro n hn r
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmue_nn : 0 ≤ mue n r :=
      div_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) hnpos.le
    have hmse_nn : 0 ≤ mse n r :=
      div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hnpos.le
    have hcs : (∑ i : Fin n, |r i|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (r i) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq_fin n (fun i => |r i|)
      simp only [sq_abs] at h
      exact h
    have hlow : mue n r ≤ rmse n r := by
      unfold rmse
      rw [← Real.sqrt_sq hmue_nn]
      refine Real.sqrt_le_sqrt ?_
      unfold mue mse
      rw [div_pow, div_le_div_iff₀ (pow_pos hnpos 2) hnpos]
      nlinarith
    have hl1_ge_l2 : ∑ i : Fin n, (r i) ^ 2 ≤ (∑ i : Fin n, |r i|) ^ 2 := by
      have h1 : ∑ i : Fin n, |r i| ^ 2 ≤ (∑ i : Fin n, |r i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg (r i))
      simp only [sq_abs] at h1
      exact h1
    have hhigh : rmse n r ≤ Real.sqrt (n : ℝ) * mue n r := by
      have hrhs_nn : 0 ≤ Real.sqrt (n : ℝ) * mue n r := mul_nonneg (Real.sqrt_nonneg _) hmue_nn
      unfold rmse
      rw [← Real.sqrt_sq hrhs_nn]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt hnpos.le]
      unfold mse mue
      rw [div_pow]
      have hstep : (n : ℝ) * ((∑ i : Fin n, |r i|) ^ 2 / (n : ℝ) ^ 2) =
          (∑ i : Fin n, |r i|) ^ 2 / (n : ℝ) := by
        field_simp [hnpos.ne']
      rw [hstep]
      exact div_le_div_of_nonneg_right hl1_ge_l2 hnpos.le
    exact ⟨hmue_nn, hlow, hhigh⟩
  · intro n hn r c hc hall
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    constructor
    · unfold mue
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hnpos.ne']
    · unfold rmse mse
      have hsq : ∀ i : Fin n, (r i) ^ 2 = c ^ 2 := fun i => by rw [← sq_abs (r i), hall i]
      simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdiv : (n : ℝ) * c ^ 2 / (n : ℝ) = c ^ 2 := by field_simp [hnpos.ne']
      rw [hdiv, Real.sqrt_sq hc]
  · intro n hn r k hzero
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum1 : ∑ i : Fin n, |r i| = |r k| := by
      rw [Finset.sum_eq_single k]
      · intro i _ hne; rw [hzero i hne, abs_zero]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hsum2 : ∑ i : Fin n, (r i) ^ 2 = (r k) ^ 2 := by
      rw [Finset.sum_eq_single k]
      · intro i _ hne; rw [hzero i hne, zero_pow (by norm_num)]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    unfold rmse mse mue
    rw [hsum1, hsum2, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hsqn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
    field_simp [hnpos.ne', hsqn]
    rw [Real.sq_sqrt hnpos.le]

/-! ### Theorem Suite 6: Table 1 Benchmark Audit & Section 2.1 Published Erratum 3 -/

/-- **Theorem Suite 6 (`solution_table1_benchmark_and_section21_errata`)**:
    Audits all 8 rows of Table 1 (Schrödinger FEP+ benchmark: 8 targets, 258 complexes)
    and Section 2.1 / 2.3 performance claims:
    1. All 8 Table 1 rows satisfy `0 < MUE < RMSE < √258 · MUE`.
    2. Exact rational relative-change fractions vs. baseline `FMO` (Function 1), confirming
       systematic 1-decimal truncation toward zero in Table 1 (`FMO_PCM` `RMSE`: `+11/57 =
       +19.298%` printed as `19.2%`; `FMO_COSMO_SE` `R`: `+25/62 = +40.32%`, `RMSE`: `-43/114
       = -37.72%`).
    3. Strict monotonic ranking across implicit solvent & scoring forms in both `R` and `RMSE`.
    4. **Published Erratum 3a**: Section 2.1 Para. 3 mislabels `FMO_COSMO_SE` as function form 5
       and `FMO_COSMO_SE_IE` as function form 6, colliding with Table 1's actual Function 5
       (`FMO_PCM`, the worst model: `R` lower by `44/100`, `RMSE` worse by `65/100` vs.
       Function 7 `FMO_COSMO_SE`).
    5. **Published Erratum 3b**: Adding Interaction Entropy (Row 8 `FMO_COSMO_SE_IE`) leaves
       `R`, `ρ`, `MUE`, `RMSE` identically tied with Row 7 (`FMO_COSMO_SE`) while strictly
       decreasing Kendall `τ` from `69/100` to `68/100`, contradicting the text's claim of
       slightly elevated prediction power.
    6. Strict dominance of FMOScore over FEP+, MM/GBSA, MM/PBSA, and AutoDock Vina (Sec. 2.3). -/
theorem solution_table1_benchmark_and_section21_errata :
    (∀ row ∈ [tab1FMO, tab1PBSA, tab1GBSA, tab1COSMO, tab1PCM, tab1SMD, tab1FMOScore, tab1FMOScoreIE],
      row.MUE < row.RMSE ∧ row.RMSE < Real.sqrt 258 * row.MUE) ∧
    (relChange tab1COSMO.R tab1FMO.R = 23 / 62 ∧
      relChange tab1COSMO.RMSE tab1FMO.RMSE = -(20 / 57) ∧
      relChange tab1FMOScore.R tab1FMO.R = 25 / 62 ∧
      relChange tab1FMOScore.tau tab1FMO.tau = 22 / 47 ∧
      relChange tab1FMOScore.MUE tab1FMO.MUE = -(38 / 91) ∧
      relChange tab1FMOScore.RMSE tab1FMO.RMSE = -(43 / 114) ∧
      relChange tab1PCM.R tab1FMO.R = -(19 / 62) ∧
      relChange tab1PCM.RMSE tab1FMO.RMSE = 11 / 57) ∧
    (tab1PCM.R < tab1FMO.R ∧ tab1FMO.R < tab1SMD.R ∧ tab1SMD.R < tab1PBSA.R ∧
      tab1PBSA.R < tab1GBSA.R ∧ tab1GBSA.R < tab1COSMO.R ∧ tab1COSMO.R < tab1FMOScore.R ∧
      tab1FMOScore.RMSE < tab1COSMO.RMSE ∧ tab1COSMO.RMSE < tab1GBSA.RMSE ∧
      tab1GBSA.RMSE < tab1PBSA.RMSE ∧ tab1PBSA.RMSE < tab1SMD.RMSE ∧
      tab1SMD.RMSE < tab1FMO.RMSE ∧ tab1FMO.RMSE < tab1PCM.RMSE) ∧
    (tab1FMOScore.R - tab1PCM.R = 44 / 100 ∧
      tab1PCM.RMSE - tab1FMOScore.RMSE = 65 / 100 ∧
      tab1PCM.MUE - tab1FMOScore.MUE = 49 / 100) ∧
    (tab1FMOScoreIE.R = tab1FMOScore.R ∧
      tab1FMOScoreIE.rho = tab1FMOScore.rho ∧
      tab1FMOScoreIE.MUE = tab1FMOScore.MUE ∧
      tab1FMOScoreIE.RMSE = tab1FMOScore.RMSE ∧
      tab1FMOScoreIE.tau < tab1FMOScore.tau ∧
      tab1FMOScore.tau - tab1FMOScoreIE.tau = 1 / 100 ∧
      relChange tab1FMOScoreIE.tau tab1FMO.tau = 21 / 47) ∧
    ((78 / 100 : ℝ) < tab1FMOScore.R ∧ (58 / 100 : ℝ) < tab1FMOScore.tau ∧
      tab1FMOScore.RMSE < 139 / 100 ∧ tab1FMOScore.RMSE < 144 / 100) := by
  have hsqrt258 : (16 : ℝ) < Real.sqrt 258 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro row hrow
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp [tab1FMO, tab1PBSA, tab1GBSA, tab1COSMO, tab1PCM, tab1SMD,
        tab1FMOScore, tab1FMOScoreIE] <;>
      constructor <;> nlinarith
  · unfold relChange tab1FMO tab1COSMO tab1FMOScore tab1PCM
    norm_num
  · unfold tab1FMO tab1PBSA tab1GBSA tab1COSMO tab1PCM tab1SMD tab1FMOScore
    norm_num
  · unfold tab1PCM tab1FMOScore
    norm_num
  · unfold relChange tab1FMO tab1FMOScore tab1FMOScoreIE
    norm_num
  · unfold tab1FMOScore
    norm_num

/-! ### Theorem Suite 7: Table 2 SHP-2 SAR Audit, Exact Rational OLS & Erratum 4 -/

/-- Pointwise evaluation lemmas for `shp2Designed8` (`Fin 8`) and `shp2Table9` (`Fin 9`). -/
private lemma shp2Designed8_0 : shp2Designed8 0 = cmp1 := rfl
private lemma shp2Designed8_1 : shp2Designed8 1 = cmp2 := rfl
private lemma shp2Designed8_2 : shp2Designed8 2 = cmp3 := rfl
private lemma shp2Designed8_3 : shp2Designed8 3 = cmp4 := rfl
private lemma shp2Designed8_4 : shp2Designed8 4 = cmp5 := rfl
private lemma shp2Designed8_5 : shp2Designed8 5 = cmp6 := rfl
private lemma shp2Designed8_6 : shp2Designed8 6 = cmp7 := rfl
private lemma shp2Designed8_7 : shp2Designed8 7 = cmp8 := rfl

private lemma shp2Table9_0 : shp2Table9 0 = shp099 := rfl
private lemma shp2Table9_1 : shp2Table9 1 = cmp1 := rfl
private lemma shp2Table9_2 : shp2Table9 2 = cmp2 := rfl
private lemma shp2Table9_3 : shp2Table9 3 = cmp3 := rfl
private lemma shp2Table9_4 : shp2Table9 4 = cmp4 := rfl
private lemma shp2Table9_5 : shp2Table9 5 = cmp5 := rfl
private lemma shp2Table9_6 : shp2Table9 6 = cmp6 := rfl
private lemma shp2Table9_7 : shp2Table9 7 = cmp7 := rfl
private lemma shp2Table9_8 : shp2Table9 8 = cmp8 := rfl

private lemma shp2AugX8_3 (i : Fin 8) : shp2AugX8 i 3 = 1 := rfl

/-- Exact rational Gram-matrix determinant `det(X_8ᵀ X_8) = 1898176180298779573 / 25000000000`
    certifying strict rank-4 uniqueness of the SHP-2 OLS regression on Compounds 1–8. -/
private lemma shp2Gram4_det :
    Matrix.det shp2Gram4 = 1898176180298779573 / 25000000000 := by
  rw [det_fin4]
  simp only [shp2Gram4, Matrix.of_apply, Fin.sum_univ_eight, shp2AugX8_3]
  simp only [shp2AugX8, shp2Designed8_0, shp2Designed8_1, shp2Designed8_2, shp2Designed8_3,
    shp2Designed8_4, shp2Designed8_5, shp2Designed8_6, shp2Designed8_7,
    cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
  norm_num

/-- **Theorem Suite 7 (`solution_shp2_table2_sar_and_regression_errata`)**:
    Audits Table 2 (SHP099 + designed SHP-2 allosteric inhibitors Compounds 1–8) and Section 2.5:
    1. Exact rational OLS normal equations on Compounds 1–8 (`shp2OlsW, shp2OlsB`), full-rank
       Gram determinant `det(XᵀX) = 1898176180298779573 / 25000000000 > 0`, and strictly unique
       global SSE optimality over all `(w, b) ∈ ℝ³ × ℝ`.
    2. **Published Erratum 4a (Physical Sign Inversion of Solvation Weight)**: The unique OLS
       solution on Compounds 1–8 has `w_int > 0`, `w_def > 0`, and **`w_sol < 0`**
       (`≈ -0.008561`), physically inverting Eq. (8)'s `+ΔG^sol` desolvation penalty.
    3. Exact Table 2 reconstruction: `shp2OlsW, shp2OlsB` reproduces ALL 9 published `ΔG_pred`
       values (including holdout lead SHP099) within `11/10000 kcal/mol`.
    4. Exact rational `R²` decomposition: on Compounds 1–8, `R²_FMOScore = 120565200625 /
       137280460681 ∈ (0.87, 0.88)` and `R²_FMO = 8168440527075 / 14476094433248 ∈ (0.56, 0.57)`
       (matching Section 2.5's `0.87` and `0.56`), with adjusted `R²_adj(n=8, p=4) < 0.79`;
       including SHP099 drops `R²_FMOScore < 0.77` and `R²_FMO < 0.35` (SHP099 residual
       `+1.629 kcal/mol`). Also certifies exact MUE and MSE on both sets.
    5. **Published Erratum 4b (Compound 3 Solvation Contradiction)** & exact SAR fold-changes:
       Table 2 shows `ΔG^sol(Compound 3) = 190.95 > 190.18 = ΔG^sol(Compound 1)` (`+0.77 kcal/mol`
       higher), directly refuting Section 2.5's claim that Compound 3 had less solvation free
       energy (it actually has `1.84 kcal/mol` lower ligand deformation energy `7.74 < 9.58`);
       plus exact potency ratios for Compound 1 vs. SHP099 (`747/46 > 16×`) and Compound 7 vs.
       Compound 8 (`1125/229 > 4.9×`, `ΔΔG_exp = -0.943 kcal/mol`, `ΔΔE_int = -21.01 kcal/mol`). -/
theorem solution_shp2_table2_sar_and_regression_errata :
    (IsRidgeStationary shp2X8 shp2YExp8 0 shp2OlsW shp2OlsB ∧
      Matrix.det shp2Gram4 = 1898176180298779573 / 25000000000 ∧
      0 < Matrix.det shp2Gram4 ∧
      (∀ (w : Fin 3 → ℝ) (b : ℝ),
        sse shp2X8 shp2YExp8 shp2OlsW shp2OlsB ≤ sse shp2X8 shp2YExp8 w b ∧
        (sse shp2X8 shp2YExp8 w b = sse shp2X8 shp2YExp8 shp2OlsW shp2OlsB →
          w = shp2OlsW ∧ b = shp2OlsB))) ∧
    (0 < shp2OlsW 0 ∧ 0 < shp2OlsW 1 ∧ shp2OlsW 2 < 0) ∧
    (∀ i : Fin 9, |linPred shp2X9 shp2OlsW shp2OlsB i - shp2YPub9 i| < 11 / 10000) ∧
    (pearsonRSq shp2YPub8 shp2YExp8 = 120565200625 / 137280460681 ∧
      87 / 100 < pearsonRSq shp2YPub8 shp2YExp8 ∧
      pearsonRSq shp2YPub8 shp2YExp8 < 88 / 100 ∧
      pearsonRSq shp2EInt8 shp2YExp8 = 8168440527075 / 14476094433248 ∧
      56 / 100 < pearsonRSq shp2EInt8 shp2YExp8 ∧
      pearsonRSq shp2EInt8 shp2YExp8 < 57 / 100 ∧
      adjustedRSq 8 4 (pearsonRSq shp2YPub8 shp2YExp8) < 79 / 100 ∧
      pearsonRSq shp2YPub9 shp2YExp9 = 172962609825625 / 224832274072744 ∧
      pearsonRSq shp2YPub9 shp2YExp9 < 77 / 100 ∧
      pearsonRSq shp2EInt9 shp2YExp9 = 57535790005225 / 164546015215244 ∧
      pearsonRSq shp2EInt9 shp2YExp9 < 35 / 100 ∧
      shp099.dG_pred - shp099.dG_exp = 1629 / 1000 ∧
      mue 8 (fun i => shp2YPub8 i - shp2YExp8 i) = 301 / 2000 ∧
      mse 8 (fun i => shp2YPub8 i - shp2YExp8 i) = 2257 / 62500 ∧
      mue 9 (fun i => shp2YPub9 i - shp2YExp9 i) = 2833 / 9000 ∧
      mse 9 (fun i => shp2YPub9 i - shp2YExp9 i) = 2942537 / 9000000) ∧
    (cmp1.dG_sol < cmp3.dG_sol ∧
      cmp3.dG_sol - cmp1.dG_sol = 77 / 100 ∧
      cmp3.dE_def < cmp1.dE_def ∧
      cmp1.dE_def - cmp3.dE_def = 184 / 100 ∧
      cmp1.ic50_uM / shp099.ic50_uM = 747 / 46 ∧
      16 < cmp1.ic50_uM / shp099.ic50_uM ∧
      cmp7.ic50_uM / cmp8.ic50_uM = 1125 / 229 ∧
      49 / 10 < cmp7.ic50_uM / cmp8.ic50_uM ∧
      cmp8.dG_exp - cmp7.dG_exp = -(943 / 1000) ∧
      cmp8.dE_int - cmp7.dE_int = -(2101 / 100)) := by
  have hstat : IsRidgeStationary shp2X8 shp2YExp8 0 shp2OlsW shp2OlsB := by
    constructor
    · simp only [Fin.sum_univ_eight, Fin.sum_univ_three, linPred, shp2X8, shp2YExp8,
        shp2Designed8_0, shp2Designed8_1, shp2Designed8_2, shp2Designed8_3,
        shp2Designed8_4, shp2Designed8_5, shp2Designed8_6, shp2Designed8_7,
        shp2OlsW, shp2OlsB, cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
      norm_num
    · intro j
      fin_cases j <;>
        simp only [Fin.sum_univ_eight, Fin.sum_univ_three, linPred, shp2X8, shp2YExp8,
          shp2Designed8_0, shp2Designed8_1, shp2Designed8_2, shp2Designed8_3,
          shp2Designed8_4, shp2Designed8_5, shp2Designed8_6, shp2Designed8_7,
          shp2OlsW, shp2OlsB, cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Fin.isValue, zero_mul] <;>
        norm_num
  have hdet := shp2Gram4_det
  have hdet_pos : 0 < Matrix.det shp2Gram4 := by rw [hdet]; norm_num
  have hQuad5 := solution_ols_ridge_optimality_and_metric_inequalities.1
  refine ⟨⟨hstat, hdet, hdet_pos, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w b
    have hq := (hQuad5 8 3 shp2X8 shp2YExp8 0 shp2OlsW shp2OlsB le_rfl hstat w b).1
    unfold ridgeObj at hq
    simp only [zero_mul, add_zero] at hq
    have hnn : 0 ≤ ∑ i : Fin 8, (linPred shp2X8 w b i - linPred shp2X8 shp2OlsW shp2OlsB i) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨by linarith, ?_⟩
    intro heq
    have hsum0 : ∑ i : Fin 8, (linPred shp2X8 w b i - linPred shp2X8 shp2OlsW shp2OlsB i) ^ 2 = 0 :=
      by linarith
    let dv : Fin 4 → ℝ := ![w 0 - shp2OlsW 0, w 1 - shp2OlsW 1, w 2 - shp2OlsW 2, b - shp2OlsB]
    have hdv3 : dv 3 = b - shp2OlsB := rfl
    have hlin0 : ∀ i : Fin 8, ∑ a : Fin 4, shp2AugX8 i a * dv a = 0 := by
      intro i
      have hsq0 : (linPred shp2X8 w b i - linPred shp2X8 shp2OlsW shp2OlsB i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
      have hdiff0 := sq_eq_zero_iff.mp hsq0
      unfold linPred at hdiff0
      rw [Fin.sum_univ_four, shp2AugX8_3, hdv3]
      simp only [Fin.sum_univ_three, shp2AugX8, shp2X8, dv,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue] at hdiff0 ⊢
      linarith
    have hmul0 : shp2Gram4.mulVec dv = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, shp2Gram4, Matrix.of_apply, Pi.zero_apply]
      calc ∑ c : Fin 4, (∑ i : Fin 8, shp2AugX8 i a * shp2AugX8 i c) * dv c
          = ∑ i : Fin 8, shp2AugX8 i a * (∑ c : Fin 4, shp2AugX8 i c * dv c) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hlin0 i, mul_zero]
    have hunit : IsUnit (Matrix.det shp2Gram4) := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    have hdv0 : dv = 0 := by
      have hinv := congr_arg (shp2Gram4⁻¹.mulVec) hmul0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul shp2Gram4 hunit,
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    constructor
    · funext j
      fin_cases j
      · have h0 := congr_fun hdv0 0
        change w 0 - shp2OlsW 0 = 0 at h0
        exact sub_eq_zero.mp h0
      · have h1 := congr_fun hdv0 1
        change w 1 - shp2OlsW 1 = 0 at h1
        exact sub_eq_zero.mp h1
      · have h2 := congr_fun hdv0 2
        change w 2 - shp2OlsW 2 = 0 at h2
        exact sub_eq_zero.mp h2
    · have h3 := congr_fun hdv0 3
      change b - shp2OlsB = 0 at h3
      exact sub_eq_zero.mp h3
  · simp only [shp2OlsW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue]
    norm_num
  · intro i
    fin_cases i <;>
      dsimp only [linPred, shp2X9, shp2YPub9, shp2Table9, shp2OlsW, shp2OlsB,
        shp099, cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8] <;>
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Fin.isValue] <;>
      norm_num
  · have hr2_pub8 : pearsonRSq shp2YPub8 shp2YExp8 = 120565200625 / 137280460681 := by
      unfold pearsonRSq sst sampleMean
      simp only [Fin.sum_univ_eight, shp2YPub8, shp2YExp8,
        shp2Designed8_0, shp2Designed8_1, shp2Designed8_2, shp2Designed8_3,
        shp2Designed8_4, shp2Designed8_5, shp2Designed8_6, shp2Designed8_7,
        cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8, Nat.cast_ofNat]
      norm_num
    have hr2_eint8 : pearsonRSq shp2EInt8 shp2YExp8 = 8168440527075 / 14476094433248 := by
      unfold pearsonRSq sst sampleMean
      simp only [Fin.sum_univ_eight, shp2EInt8, shp2YExp8,
        shp2Designed8_0, shp2Designed8_1, shp2Designed8_2, shp2Designed8_3,
        shp2Designed8_4, shp2Designed8_5, shp2Designed8_6, shp2Designed8_7,
        cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8, Nat.cast_ofNat]
      norm_num
    have hr2_pub9 : pearsonRSq shp2YPub9 shp2YExp9 = 172962609825625 / 224832274072744 := by
      unfold pearsonRSq sst sampleMean
      simp only [sum_univ_nine, shp2YPub9, shp2YExp9,
        shp2Table9_0, shp2Table9_1, shp2Table9_2, shp2Table9_3, shp2Table9_4,
        shp2Table9_5, shp2Table9_6, shp2Table9_7, shp2Table9_8,
        shp099, cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8, Nat.cast_ofNat]
      norm_num
    have hr2_eint9 : pearsonRSq shp2EInt9 shp2YExp9 = 57535790005225 / 164546015215244 := by
      unfold pearsonRSq sst sampleMean
      simp only [sum_univ_nine, shp2EInt9, shp2YExp9,
        shp2Table9_0, shp2Table9_1, shp2Table9_2, shp2Table9_3, shp2Table9_4,
        shp2Table9_5, shp2Table9_6, shp2Table9_7, shp2Table9_8,
        shp099, cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8, Nat.cast_ofNat]
      norm_num
    refine ⟨hr2_pub8, by rw [hr2_pub8]; norm_num, by rw [hr2_pub8]; norm_num,
      hr2_eint8, by rw [hr2_eint8]; norm_num, by rw [hr2_eint8]; norm_num,
      by rw [hr2_pub8]; unfold adjustedRSq; norm_num,
      hr2_pub9, by rw [hr2_pub9]; norm_num,
      hr2_eint9, by rw [hr2_eint9]; norm_num,
      by unfold shp099; norm_num, ?_, ?_, ?_, ?_⟩
    · unfold mue
      simp only [Fin.sum_univ_eight, shp2YPub8, shp2YExp8,
        shp2Designed8_0, shp2Designed8_1, shp2Designed8_2, shp2Designed8_3,
        shp2Designed8_4, shp2Designed8_5, shp2Designed8_6, shp2Designed8_7,
        cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8, Nat.cast_ofNat]
      norm_num
    · unfold mse
      simp only [Fin.sum_univ_eight, shp2YPub8, shp2YExp8,
        shp2Designed8_0, shp2Designed8_1, shp2Designed8_2, shp2Designed8_3,
        shp2Designed8_4, shp2Designed8_5, shp2Designed8_6, shp2Designed8_7,
        cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8, Nat.cast_ofNat]
      norm_num
    · unfold mue
      simp only [sum_univ_nine, shp2YPub9, shp2YExp9,
        shp2Table9_0, shp2Table9_1, shp2Table9_2, shp2Table9_3, shp2Table9_4,
        shp2Table9_5, shp2Table9_6, shp2Table9_7, shp2Table9_8,
        shp099, cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8, Nat.cast_ofNat]
      norm_num
    · unfold mse
      simp only [sum_univ_nine, shp2YPub9, shp2YExp9,
        shp2Table9_0, shp2Table9_1, shp2Table9_2, shp2Table9_3, shp2Table9_4,
        shp2Table9_5, shp2Table9_6, shp2Table9_7, shp2Table9_8,
        shp099, cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8, Nat.cast_ofNat]
      norm_num
  · unfold shp099 cmp1 cmp3 cmp7 cmp8
    norm_num

end

end BioProblems.FMOScoreBindingFreeEnergy
