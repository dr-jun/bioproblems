import BioProblems.Statements.ParkinsonPenalizedFCICausalDAG
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Basic

/-!
# Formal Proofs for Penalized FCI Causal Structure Learning in Parkinson's Disease

Complete machine-verified Lean 4.33.1 + Mathlib proofs for
Samhita Pal, Dhrubajyoti Ghosh & Shu Yang (2025),
*Penalized FCI for Causal Structure Learning in a Sparse DAG for Biomarker Discovery in
Parkinson's Disease*, arXiv:2507.00173.
-/

namespace BioProblems.ParkinsonPenalizedFCICausalDAG

noncomputable section

open Matrix Finset Filter Topology

/-! ### Private helper lemmas for SPD matrices, quadratic forms, and Lasso KKT -/

private lemma spd_diag_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSPD M) (i : Fin n) :
    0 < M i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
    intro h0
    have := congr_fun h0 i
    simp at this
  have hpos := hM.2 (Pi.single i 1) hne
  have hquad : dotProduct (Pi.single i (1 : ℝ)) (M.mulVec (Pi.single i 1)) = M i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hquad] at hpos
  exact hpos

private lemma spd_offdiag_sq_lt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsSPD M) {i j : Fin n} (hij : i ≠ j) :
    (M i j) ^ 2 < M i i * M j j := by
  have hjj : 0 < M j j := spd_diag_pos hM j
  let x : Fin n → ℝ := fun k =>
    M j j * (Pi.single i (1 : ℝ) : Fin n → ℝ) k - M i j * (Pi.single j (1 : ℝ) : Fin n → ℝ) k
  have hxne : x ≠ 0 := by
    intro h0
    have hi := congr_fun h0 i
    simp [x, hij] at hi
    linarith
  have hpos := hM.2 x hxne
  have hsym : M j i = M i j := by
    have := congr_fun (congr_fun hM.1 i) j
    simpa [Matrix.transpose_apply] using this
  have hmul : ∀ r : Fin n, M.mulVec x r = M j j * M r i - M i j * M r j := by
    intro r
    simp only [Matrix.mulVec, dotProduct, x]
    have h1 : ∀ k : Fin n,
        M r k * (M j j * (Pi.single i (1 : ℝ) : Fin n → ℝ) k -
          M i j * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) =
        M j j * (M r k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k) -
        M i j * (M r k * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) := by
      intro k; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hquad : dotProduct x (M.mulVec x) = M j j * (M i i * M j j - (M i j) ^ 2) := by
    simp only [dotProduct, hmul, x]
    have h1 : ∀ k : Fin n,
        (M j j * (Pi.single i (1 : ℝ) : Fin n → ℝ) k -
          M i j * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) *
          (M j j * M k i - M i j * M k j) =
        M j j * ((M j j * M k i - M i j * M k j) * (Pi.single i (1 : ℝ) : Fin n → ℝ) k) -
        M i j * ((M j j * M k i - M i j * M k j) * (Pi.single j (1 : ℝ) : Fin n → ℝ) k) := by
      intro k; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.single_apply, mul_ite, mul_one,
      mul_zero]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsym]
    ring
  rw [hquad] at hpos
  nlinarith

private lemma spd_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsSPD M) (x : Fin n → ℝ) :
    0 ≤ dotProduct x (M.mulVec x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact le_of_lt (hM.2 x hx)

private lemma spd_inv_diag_ge_one {n : ℕ} {SigmaMat Θ : Matrix (Fin n) (Fin n) ℝ}
    (hinv : SigmaMat * Θ = 1) (hΘ : IsSPD Θ) (j : Fin n) :
    (Θ j j)⁻¹ ≤ SigmaMat j j := by
  have hjj : 0 < Θ j j := spd_diag_pos hΘ j
  have hjj_ne : Θ j j ≠ 0 := ne_of_gt hjj
  have hΘS : Θ * SigmaMatᵀ = 1 := by
    have ht := congr_arg Matrix.transpose hinv
    rw [Matrix.transpose_mul, Matrix.transpose_one, hΘ.1] at ht
    exact ht
  let ej : Fin n → ℝ := Pi.single j 1
  let s : Fin n → ℝ := SigmaMatᵀ.mulVec ej
  let t : ℝ := (Θ j j)⁻¹
  let u : Fin n → ℝ := fun k => s k - t * ej k
  have hΘs : Θ.mulVec s = ej := by
    change Θ.mulVec (SigmaMatᵀ.mulVec ej) = ej
    rw [Matrix.mulVec_mulVec, hΘS, Matrix.one_mulVec]
  have hΘu : Θ.mulVec u = fun k => ej k - t * (Θ.mulVec ej) k := by
    have hu_eq : u = s - t • ej := by ext k; rfl
    rw [hu_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hΘs]
    ext k; rfl
  have hnn : 0 ≤ dotProduct u (Θ.mulVec u) := spd_nonneg hΘ u
  have hs_ej : dotProduct s ej = SigmaMat j j := by
    simp [s, ej, dotProduct, Pi.single_apply]
  have hs_Θej : dotProduct s (Θ.mulVec ej) = 1 := by
    have hcomm : dotProduct s (Θ.mulVec ej) = dotProduct (Θ.mulVec s) ej := by
      rw [Matrix.dotProduct_mulVec]
      conv_lhs => rw [← hΘ.1]
      rw [Matrix.vecMul_transpose]
    rw [hcomm, hΘs]
    simp [ej, dotProduct, Pi.single_apply]
  have hej_ej : dotProduct ej ej = 1 := by
    simp [ej, dotProduct, Pi.single_apply]
  have hej_Θej : dotProduct ej (Θ.mulVec ej) = Θ j j := by
    simp [ej, dotProduct, Matrix.mulVec, Pi.single_apply]
  have hexpand : dotProduct u (Θ.mulVec u) =
      dotProduct s ej - t * dotProduct s (Θ.mulVec ej) -
        t * dotProduct ej ej + t ^ 2 * dotProduct ej (Θ.mulVec ej) := by
    rw [hΘu]
    simp only [dotProduct, u]
    have h1 : ∀ k : Fin n,
        (s k - t * ej k) * (ej k - t * (Θ.mulVec ej) k) =
        s k * ej k - t * (s k * (Θ.mulVec ej) k) -
          t * (ej k * ej k) + t ^ 2 * (ej k * (Θ.mulVec ej) k) := by
      intro k; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hs_ej, hs_Θej, hej_ej, hej_Θej] at hnn
  have hsimp : SigmaMat j j - t * 1 - t * 1 + t ^ 2 * Θ j j = SigmaMat j j - (Θ j j)⁻¹ := by
    unfold t
    field_simp [hjj_ne]
    ring
  linarith

private lemma colliderPrec_isSPD {a b σ2 : ℝ} (hσ2 : 0 < σ2) :
    IsSPD (colliderPrec a b σ2) := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [colliderPrec]
  · intro x hx
    have hquad : dotProduct x ((colliderPrec a b σ2).mulVec x) =
        (x 0) ^ 2 + (x 1) ^ 2 + (x 2 - a * x 0 - b * x 1) ^ 2 / σ2 := by
      simp [colliderPrec, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      field_simp [ne_of_gt hσ2]
      ring
    rw [hquad]
    have h1 : 0 ≤ (x 0) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (x 1) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (x 2 - a * x 0 - b * x 1) ^ 2 / σ2 := div_nonneg (sq_nonneg _) (le_of_lt hσ2)
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hdiv0 : (x 2 - a * x 0 - b * x 1) ^ 2 / σ2 = 0 := by linarith
    have hnum0 : (x 2 - a * x 0 - b * x 1) ^ 2 = 0 := by
      have := (div_eq_zero_iff.mp hdiv0)
      rcases this with h | h
      · exact h
      · linarith
    have hx2 : x 2 = 0 := by
      have := sq_eq_zero_iff.mp hnum0
      rw [hx0, hx1] at this
      linarith
    apply hx
    ext k
    fin_cases k
    · exact hx0
    · exact hx1
    · exact hx2

private lemma lasso_quad_diff {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (βHat β : Fin p → ℝ) (hn : (n : ℝ) ≠ 0) :
    (∑ i : Fin n, (y i - (X.mulVec β) i) ^ 2) / (2 * (n : ℝ)) -
      (∑ i : Fin n, (y i - (X.mulVec βHat) i) ^ 2) / (2 * (n : ℝ)) =
    (∑ i : Fin n, ((X.mulVec (β - βHat)) i) ^ 2) / (2 * (n : ℝ)) +
      ∑ k : Fin p, lassoGrad X y βHat k * (β k - βHat k) := by
  have hlin : ∀ i : Fin n, (X.mulVec β) i - (X.mulVec βHat) i = (X.mulVec (β - βHat)) i := by
    intro i
    rw [Matrix.mulVec_sub]
    rfl
  have hsq : ∀ i : Fin n,
      (y i - (X.mulVec β) i) ^ 2 - (y i - (X.mulVec βHat) i) ^ 2 =
      ((X.mulVec (β - βHat)) i) ^ 2 +
        2 * (((X.mulVec βHat) i - y i) * (X.mulVec (β - βHat)) i) := by
    intro i
    rw [← hlin i]
    ring
  have hsum_diff :
      (∑ i : Fin n, (y i - (X.mulVec β) i) ^ 2) - (∑ i : Fin n, (y i - (X.mulVec βHat) i) ^ 2) =
      (∑ i : Fin n, ((X.mulVec (β - βHat)) i) ^ 2) +
        2 * ∑ i : Fin n, ((X.mulVec βHat) i - y i) * (X.mulVec (β - βHat)) i := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap :
      ∑ i : Fin n, ((X.mulVec βHat) i - y i) * (X.mulVec (β - βHat)) i =
      ∑ k : Fin p, (∑ i : Fin n, X i k * ((X.mulVec βHat) i - y i)) * (β k - βHat k) := by
    calc ∑ i : Fin n, ((X.mulVec βHat) i - y i) * (X.mulVec (β - βHat)) i
        = ∑ i : Fin n, ∑ k : Fin p,
            ((X.mulVec βHat) i - y i) * (X i k * (β k - βHat k)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          change ((X.mulVec βHat) i - y i) * (∑ k : Fin p, X i k * (β k - βHat k)) = _
          rw [Finset.mul_sum]
      _ = ∑ k : Fin p, ∑ i : Fin n,
            (X i k * ((X.mulVec βHat) i - y i)) * (β k - βHat k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))
      _ = ∑ k : Fin p, (∑ i : Fin n, X i k * ((X.mulVec βHat) i - y i)) * (β k - βHat k) := by
          refine Finset.sum_congr rfl (fun k _ => (Finset.sum_mul _ _ _).symm)
  have hgrad_sum :
      ∑ k : Fin p, lassoGrad X y βHat k * (β k - βHat k) =
      (∑ k : Fin p, (∑ i : Fin n, X i k * ((X.mulVec βHat) i - y i)) * (β k - βHat k)) / (n : ℝ) := by
    unfold lassoGrad
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [← sub_div, hsum_diff, hswap, hgrad_sum]
  field_simp [hn]

private lemma lasso_kkt_coord_nonneg {g lam bHat b : ℝ}
    (hle : |g| ≤ lam) (hpos : 0 < bHat → g = -lam) (hneg : bHat < 0 → g = lam) :
    0 ≤ g * (b - bHat) + lam * (|b| - |bHat|) := by
  have hgb : -(lam * |b|) ≤ g * b := by
    have h1 : |g * b| ≤ lam * |b| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hle (abs_nonneg b)
    linarith [(abs_le.mp h1).1]
  rcases lt_trichotomy bHat 0 with hlt | rfl | hgt
  · have hg : g = lam := hneg hlt
    have hab : |bHat| = -bHat := abs_of_neg hlt
    rw [hab]
    have : g * (b - bHat) + lam * (|b| - -bHat) = g * b + lam * |b| := by rw [hg]; ring
    linarith
  · simp only [sub_zero, abs_zero]
    linarith
  · have hg : g = -lam := hpos hgt
    have hab : |bHat| = bHat := abs_of_pos hgt
    rw [hab]
    have : g * (b - bHat) + lam * (|b| - bHat) = g * b + lam * |b| := by rw [hg]; ring
    linarith

private lemma tendsto_rpow_pos_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ c) atTop atTop :=
  tendsto_rpow_atTop hc

/-! ### Solution Theorems -/

/-- **Theorem 1 (Gaussian Precision Matrix, Partial Correlation & Assumption 2 Nonsingularity)**:
    1. For any SPD precision matrix `Θ` and distinct nodes `i ≠ j`:
       `0 < Θ i i`, `|partialCorr Θ i j| < 1`, `(partialCorr Θ i j)² = β_j^i · β_i^j`,
       and exact support equivalence `Θ i j = 0 ↔ partialCorr Θ i j = 0 ↔ popRegCoeff Θ i j = 0`.
    2. Under Assumption 2 (`SatisfiesAssumption2 SigmaMat Θ c2`), for every node `j`:
       `1 ≤ Θ j j ≤ c2⁻²`, necessarily `c2 ≤ 1`, and for every `k`:
       `c2 * |partialCorr Θ j k| ≤ |popRegCoeff Θ j k| ≤ c2⁻¹ * |partialCorr Θ j k|`. -/
theorem solution_gaussian_precision_partial_corr_and_nonsingularity :
    (∀ (n : ℕ) (Θ : Matrix (Fin n) (Fin n) ℝ), IsSPD Θ →
      (∀ i : Fin n, 0 < Θ i i) ∧
      (∀ i j : Fin n, i ≠ j → |partialCorr Θ i j| < 1) ∧
      (∀ i j : Fin n, (partialCorr Θ i j) ^ 2 = popRegCoeff Θ i j * popRegCoeff Θ j i) ∧
      (∀ i j : Fin n, (Θ i j = 0 ↔ partialCorr Θ i j = 0) ∧
        (Θ i j = 0 ↔ popRegCoeff Θ i j = 0))) ∧
    (∀ (n : ℕ) (SigmaMat Θ : Matrix (Fin n) (Fin n) ℝ) (c2 : ℝ),
      SatisfiesAssumption2 SigmaMat Θ c2 →
      (∀ j : Fin n, 1 ≤ Θ j j ∧ Θ j j ≤ c2⁻¹ ^ 2) ∧
      (0 < n → c2 ≤ 1) ∧
      (∀ j k : Fin n,
        c2 * |partialCorr Θ j k| ≤ |popRegCoeff Θ j k| ∧
        |popRegCoeff Θ j k| ≤ c2⁻¹ * |partialCorr Θ j k|)) := by
  refine ⟨?_, ?_⟩
  · intro n Θ hΘ
    have hdiag : ∀ i : Fin n, 0 < Θ i i := fun i => spd_diag_pos hΘ i
    refine ⟨hdiag, ?_, ?_, ?_⟩
    · intro i j hij
      unfold partialCorr
      have hprod : 0 < Θ i i * Θ j j := mul_pos (hdiag i) (hdiag j)
      have hsq := spd_offdiag_sq_lt hΘ hij
      have hrt_pos : 0 < Real.sqrt (Θ i i * Θ j j) := Real.sqrt_pos.mpr hprod
      rw [abs_div, abs_neg, abs_of_pos hrt_pos, div_lt_one hrt_pos]
      have habs : |Θ i j| < Real.sqrt (Θ i i * Θ j j) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      exact habs
    · intro i j
      unfold partialCorr popRegCoeff
      have hi : 0 < Θ i i := hdiag i
      have hj : 0 < Θ j j := hdiag j
      have hsym : Θ j i = Θ i j := by
        have := congr_fun (congr_fun hΘ.1 i) j
        simpa [Matrix.transpose_apply] using this
      rw [div_pow, Real.sq_sqrt (le_of_lt (mul_pos hi hj)), hsym]
      have hine : Θ i i ≠ 0 := ne_of_gt hi
      have hjne : Θ j j ≠ 0 := ne_of_gt hj
      field_simp [hine, hjne]
    · intro i j
      have hi : Θ i i ≠ 0 := ne_of_gt (hdiag i)
      have hj : Θ j j ≠ 0 := ne_of_gt (hdiag j)
      have hrt : Real.sqrt (Θ i i * Θ j j) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (mul_pos (hdiag i) (hdiag j)))
      constructor
      · unfold partialCorr
        rw [div_eq_zero_iff, neg_eq_zero]
        simp [hrt]
      · unfold popRegCoeff
        rw [div_eq_zero_iff, neg_eq_zero]
        simp [hi]
  · intro n SigmaMat Θ c2 ⟨hc2, hinv, hΘ, hunit, hfloor⟩
    have hdiag : ∀ j : Fin n, 0 < Θ j j := fun j => spd_diag_pos hΘ j
    have hbounds : ∀ j : Fin n, 1 ≤ Θ j j ∧ Θ j j ≤ c2⁻¹ ^ 2 := by
      intro j
      have hjj : 0 < Θ j j := hdiag j
      have h1 : (Θ j j)⁻¹ ≤ 1 := by
        have := spd_inv_diag_ge_one hinv hΘ j
        rw [hunit j] at this
        exact this
      have hge1 : 1 ≤ Θ j j := by
        rw [inv_le_one₀ hjj] at h1
        exact h1
      have hfl : c2 ^ 2 ≤ (Θ j j)⁻¹ := hfloor j
      have hle : Θ j j ≤ c2⁻¹ ^ 2 := by
        rw [inv_pow]
        have hpos : 0 < c2 ^ 2 := sq_pos_of_pos hc2
        have := inv_anti₀ hpos hfl
        simpa [inv_inv] using this
      exact ⟨hge1, hle⟩
    refine ⟨hbounds, ?_, ?_⟩
    · intro hn
      have hj := hbounds ⟨0, hn⟩
      have hsq : (1 : ℝ) ≤ (c2⁻¹) ^ 2 := le_trans hj.1 hj.2
      have h1 : 1 ≤ c2⁻¹ := by nlinarith [inv_pos.mpr hc2]
      exact (one_le_inv₀ hc2).mp h1
    · intro j k
      have hj_pos : 0 < Θ j j := hdiag j
      have hk_pos : 0 < Θ k k := hdiag k
      have hj_bd := hbounds j
      have hk_bd := hbounds k
      have hratio_lo : c2 ≤ Real.sqrt (Θ k k / Θ j j) := by
        have hdiv : c2 ^ 2 ≤ Θ k k / Θ j j := by
          rw [le_div_iff₀ hj_pos]
          have h1 : c2 ^ 2 * Θ j j ≤ c2 ^ 2 * (c2⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left hj_bd.2 (sq_nonneg c2)
          have h2 : c2 ^ 2 * (c2⁻¹ ^ 2) = 1 := by field_simp [ne_of_gt hc2]
          linarith [hk_bd.1]
        have := Real.sqrt_le_sqrt hdiv
        rwa [Real.sqrt_sq (le_of_lt hc2)] at this
      have hratio_hi : Real.sqrt (Θ k k / Θ j j) ≤ c2⁻¹ := by
        have hdiv : Θ k k / Θ j j ≤ (c2⁻¹) ^ 2 := by
          rw [div_le_iff₀ hj_pos]
          have h1 : (c2⁻¹) ^ 2 * 1 ≤ (c2⁻¹) ^ 2 * Θ j j :=
            mul_le_mul_of_nonneg_left hj_bd.1 (sq_nonneg _)
          linarith [hk_bd.2]
        have := Real.sqrt_le_sqrt hdiv
        rwa [Real.sqrt_sq (le_of_lt (inv_pos.mpr hc2))] at this
      have hrel : |popRegCoeff Θ j k| = |partialCorr Θ j k| * Real.sqrt (Θ k k / Θ j j) := by
        unfold popRegCoeff partialCorr
        rw [abs_div, abs_div, abs_neg, abs_of_pos hj_pos,
          abs_of_pos (Real.sqrt_pos.mpr (mul_pos hj_pos hk_pos)),
          Real.sqrt_mul (le_of_lt hj_pos), Real.sqrt_div (le_of_lt hk_pos)]
        have hsj : Real.sqrt (Θ j j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hj_pos)
        have hsk : Real.sqrt (Θ k k) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hk_pos)
        field_simp [hsj, hsk, ne_of_gt hj_pos]
        rw [Real.sq_sqrt (le_of_lt hj_pos)]
      rw [hrel]
      have hpnn : 0 ≤ |partialCorr Θ j k| := abs_nonneg _
      constructor
      · calc c2 * |partialCorr Θ j k| = |partialCorr Θ j k| * c2 := mul_comm _ _
          _ ≤ |partialCorr Θ j k| * Real.sqrt (Θ k k / Θ j j) :=
              mul_le_mul_of_nonneg_left hratio_lo hpnn
      · calc |partialCorr Θ j k| * Real.sqrt (Θ k k / Θ j j)
            ≤ |partialCorr Θ j k| * c2⁻¹ := mul_le_mul_of_nonneg_left hratio_hi hpnn
          _ = c2⁻¹ * |partialCorr Θ j k| := mul_comm _ _

/-- **Theorem 2 (Collider Moralization, Lemma 1 Structural Obstruction & Stage 1 Supergraph Validity)**:
    1. For ANY 3-node Gaussian collider SEM `X_1 → X_3 ← X_2` (`σ² > 0`):
       `colliderCov * colliderPrec = I_3`, `colliderPrec` is SPD, `Σ_{12} = 0` (marginal
       independence; NO edge `{1, 2}` in the true DAG skeleton `U_0`), YET
       `Θ_{12} = a b / σ²` and `π_{12|3} = -a b / √((σ² + a²)(σ² + b²))`, both STRICTLY NONZERO
       whenever `a ≠ 0 ∧ b ≠ 0` — disproving Supplement A Lemma 1's claim `P(Û^NS = U_0) → 1`.
    2. Standardized rational counterexample (`a = b = 1/2, σ² = 1/2`): satisfies Assumption 2
       with `c_2 = √(1/2)`, has `Σ_{12} = 0`, `Θ_{12} = 1/2 ≠ 0`, `π_{12|3} = -1/3 ≠ 0`, and
       `¬ InSkeleton colliderDAG3 0 1 ∧ InMoralGraph colliderDAG3 0 1`.
    3. **Supergraph Soundness**: for EVERY finite directed graph `G`, `InSkeleton G u v → InMoralGraph G u v`
       (so Stage 1 Lasso NS asymptotically outputs a valid supergraph of `U_0` that Stage 2 FCI prunes). -/
theorem solution_collider_moralization_and_lemma1_obstruction :
    (∀ a b σ2 : ℝ, 0 < σ2 →
      colliderCov a b σ2 * colliderPrec a b σ2 = 1 ∧
      IsSPD (colliderPrec a b σ2) ∧
      colliderCov a b σ2 0 1 = 0 ∧
      colliderPrec a b σ2 0 1 = a * b / σ2 ∧
      partialCorr (colliderPrec a b σ2) 0 1 =
        -(a * b) / Real.sqrt ((σ2 + a ^ 2) * (σ2 + b ^ 2)) ∧
      (a ≠ 0 → b ≠ 0 → colliderPrec a b σ2 0 1 ≠ 0 ∧
        partialCorr (colliderPrec a b σ2) 0 1 ≠ 0)) ∧
    (SatisfiesAssumption2 stdColliderCov stdColliderPrec (Real.sqrt (1 / 2)) ∧
      partialCorr stdColliderPrec 0 1 = -1 / 3 ∧
      ¬ InSkeleton colliderDAG3 0 1 ∧
      InMoralGraph colliderDAG3 0 1) ∧
    (∀ {V : Type*} (G : DirectedGraph V) (u v : V),
      InSkeleton G u v → InMoralGraph G u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b σ2 hσ2
    have hσne : σ2 ≠ 0 := ne_of_gt hσ2
    have hinv : colliderCov a b σ2 * colliderPrec a b σ2 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [colliderCov, colliderPrec, Matrix.mul_apply, Fin.sum_univ_three] <;>
        (field_simp [hσne]; ring)
    have hpi : partialCorr (colliderPrec a b σ2) 0 1 =
        -(a * b) / Real.sqrt ((σ2 + a ^ 2) * (σ2 + b ^ 2)) := by
      unfold partialCorr colliderPrec
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hprod : (1 + a ^ 2 / σ2) * (1 + b ^ 2 / σ2) =
          (σ2 + a ^ 2) * (σ2 + b ^ 2) / σ2 ^ 2 := by
        field_simp [hσne]
      rw [hprod, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hσ2)]
      have hrt : Real.sqrt ((σ2 + a ^ 2) * (σ2 + b ^ 2)) ≠ 0 := by positivity
      field_simp [hσne, hrt]
    refine ⟨hinv, colliderPrec_isSPD hσ2, by simp [colliderCov], by simp [colliderPrec], hpi, ?_⟩
    intro ha hb
    refine ⟨div_ne_zero (mul_ne_zero ha hb) hσne, ?_⟩
    rw [hpi]
    have hrt : Real.sqrt ((σ2 + a ^ 2) * (σ2 + b ^ 2)) ≠ 0 := by positivity
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hb)) hrt
  · refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨Real.sqrt_pos.mpr (by norm_num), nonvacuous.1,
        colliderPrec_isSPD (by norm_num), nonvacuous.2.1, ?_⟩
      intro j
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact nonvacuous.2.2.1 j
    · unfold partialCorr stdColliderPrec colliderPrec
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have h94 : (1 + (1 / 2 : ℝ) ^ 2 / (1 / 2)) * (1 + (1 / 2 : ℝ) ^ 2 / (1 / 2)) = (3 / 2) ^ 2 := by
        norm_num
      rw [h94, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      norm_num
    · rintro ⟨_, h | h⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd h2 (by decide)
    · exact ⟨by decide, Or.inr (Or.inr ⟨2, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩)⟩
  · intro V G u v ⟨hne, h⟩
    rcases h with h1 | h2
    · exact ⟨hne, Or.inl h1⟩
    · exact ⟨hne, Or.inr (Or.inl h2)⟩

/-- **Theorem 3 (Latent-Confounder Schur Complement & Markov Equivalence Non-Identifiability)**:
    1. For the 3-node latent-confounder SEM `X_1 ← L → X_2` (`s1Sq, s2Sq > 0`):
       the full precision matrix has `Θ_{12} = 0` (no direct edge given `L`), while eliminating
       the unobserved confounder `L` via Schur complement produces `Σ_{OO} · Θ_{OO} = I_2` with
       `Θ_{12}^{obs} = -a b / (a² s2Sq + b² s1Sq + s1Sq s2Sq) ≠ 0` whenever `a ≠ 0 ∧ b ≠ 0`
       (retaining the MAG bi-directed edge `X_1 ↔ X_2` in Stage 1 NS).
    2. **Erratum B2 (Markov Equivalence Non-Identifiability)**: the two distinct 2-node DAGs
       `X_1 → X_2` and `X_2 → X_1` share identical skeletons and generate the IDENTICAL
       Gaussian covariance matrix `!![1, ρ; ρ, 1]` for every `ρ ∈ ℝ` — proving no observational
       algorithm can identify the unique DAG `D_0` (only its Markov equivalence class / FCI-PAG `C_0`). -/
theorem solution_latent_confounder_schur_complement_and_markov_equivalence :
    (∀ a b s1Sq s2Sq : ℝ, 0 < s1Sq → 0 < s2Sq →
      latentFullCov a b s1Sq s2Sq * latentFullPrec a b s1Sq s2Sq = 1 ∧
      latentFullPrec a b s1Sq s2Sq 0 1 = 0 ∧
      latentObsCov a b s1Sq s2Sq * latentObsPrecSchur a b s1Sq s2Sq = 1 ∧
      (a ≠ 0 → b ≠ 0 → latentObsPrecSchur a b s1Sq s2Sq 0 1 ≠ 0)) ∧
    (∀ ρ : ℝ, twoNodeCovForward ρ = twoNodeCovBackward ρ) ∧
    (let Gfwd : DirectedGraph (Fin 2) := fun u v => u = 0 ∧ v = 1
     let Gbwd : DirectedGraph (Fin 2) := fun u v => u = 1 ∧ v = 0
     IsDAG Gfwd ∧ IsDAG Gbwd ∧ Gfwd ≠ Gbwd ∧
     (∀ u v : Fin 2, InSkeleton Gfwd u v ↔ InSkeleton Gbwd u v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b s1Sq s2Sq hs1 hs2
    have h1ne : s1Sq ≠ 0 := ne_of_gt hs1
    have h2ne : s2Sq ≠ 0 := ne_of_gt hs2
    have hdet : 0 < a ^ 2 * s2Sq + b ^ 2 * s1Sq + s1Sq * s2Sq := by positivity
    have hdne : a ^ 2 * s2Sq + b ^ 2 * s1Sq + s1Sq * s2Sq ≠ 0 := ne_of_gt hdet
    refine ⟨?_, by simp [latentFullPrec], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [latentFullCov, latentFullPrec, Matrix.mul_apply, Fin.sum_univ_three] <;>
        (field_simp [h1ne, h2ne]; ring)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [latentObsCov, latentObsPrecSchur, Matrix.mul_apply, Fin.sum_univ_two] <;>
        (field_simp [hdne]; ring)
    · intro ha hb
      unfold latentObsPrecSchur
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha hb)) hdne
  · intro ρ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoNodeCovForward, twoNodeCovBackward]
  · dsimp only
    let Gfwd : DirectedGraph (Fin 2) := fun u v => u = 0 ∧ v = 1
    let Gbwd : DirectedGraph (Fin 2) := fun u v => u = 1 ∧ v = 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hcycle
      have hst : ∀ u w : Fin 2, Relation.TransGen Gfwd u w → u = 0 ∧ w = 1 := by
        intro u w h
        induction h with
        | single h1 => exact h1
        | tail _ h1 ih => exact ⟨ih.1, h1.2⟩
      have h := hst v v hcycle
      have : (0 : Fin 2) = 1 := h.1.symm.trans h.2
      exact absurd this (by decide)
    · intro v hcycle
      have hst : ∀ u w : Fin 2, Relation.TransGen Gbwd u w → u = 1 ∧ w = 0 := by
        intro u w h
        induction h with
        | single h1 => exact h1
        | tail _ h1 ih => exact ⟨ih.1, h1.2⟩
      have h := hst v v hcycle
      have : (1 : Fin 2) = 0 := h.1.symm.trans h.2
      exact absurd this (by decide)
    · intro heq
      have h1 : (fun u v : Fin 2 => u = 0 ∧ v = 1) 0 1 := ⟨rfl, rfl⟩
      rw [heq] at h1
      exact absurd h1.1 (by decide)
    · intro u v
      unfold InSkeleton
      fin_cases u <;> fin_cases v <;> decide

/-- **Theorem 4 (Stage 1 Lasso KKT Optimality & Assumption 6 Neighborhood Stability Repair)**:
    1. **Exact Lasso KKT Equivalence**: for `n > 0` and `λ ≥ 0`, `βHat` is a global minimizer
       of `lassoObj X y lam` if and only if `SatisfiesLassoKKT X y lam βHat`.
    2. **Repaired Assumption 6 on the 3-Node Markov Chain `X_1 → X_2 → X_3`**:
       for `|r1| < 1, |r2| < 1`, `markovChainCov * markovChainPrec = I_3`, `Θ_{13} = 0`
       (`X_1 ⊥ X_3 | X_2`), the zero-residual-covariance identity
       `Σ_{3,1} = Σ_{3,2} Σ_{2,2}⁻¹ Σ_{2,1}` holds, and the Meinshausen–Bühlmann irrepresentable
       quantity satisfies `|S_1(3)| = |r2| < 1`.
    3. **Erratum A Audit (Section 4, Assumption 6 line 302)**: because the printed objective
       `E[(X_j - ∑_{k ∈ V} b_k X_k)²]` includes `k = j`, setting `b = e_j` trivially achieves
       `assump6PrintedRisk SigmaMat j (Pi.single j 1) = 0` for every covariance matrix `Σ`. -/
theorem solution_lasso_kkt_and_neighborhood_stability_repair :
    (∀ (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) (βHat : Fin p → ℝ),
      0 < n → 0 ≤ lam →
      ((∀ β : Fin p → ℝ, lassoObj X y lam βHat ≤ lassoObj X y lam β) ↔
        SatisfiesLassoKKT X y lam βHat)) ∧
    (∀ r1 r2 : ℝ, |r1| < 1 → |r2| < 1 →
      markovChainCov r1 r2 * markovChainPrec r1 r2 = 1 ∧
      markovChainPrec r1 r2 0 2 = 0 ∧
      markovChainCov r1 r2 2 0 =
        markovChainCov r1 r2 2 1 * (markovChainCov r1 r2 1 1)⁻¹ * markovChainCov r1 r2 1 0 ∧
      |markovChainCov r1 r2 2 1| < 1) ∧
    (∀ (p : ℕ) (SigmaMat : Matrix (Fin p) (Fin p) ℝ) (j : Fin p),
      assump6PrintedRisk SigmaMat j (Pi.single j 1) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n p X y lam βHat hn hlam
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hnR
    constructor
    · intro hmin k
      -- 1D directional optimality along coordinate `k`: β(t) = βHat + t • e_k
      have hstep : ∀ t : ℝ,
          0 ≤ (∑ i : Fin n, (t * X i k) ^ 2) / (2 * (n : ℝ)) +
            (lassoGrad X y βHat k * t + lam * (|βHat k + t| - |βHat k|)) := by
        intro t
        let βt : Fin p → ℝ := fun j => βHat j + t * (Pi.single k (1 : ℝ) : Fin p → ℝ) j
        have hdiff_sub : βt - βHat = fun j => t * (Pi.single k (1 : ℝ) : Fin p → ℝ) j := by
          ext j; simp [βt]
        have hmv : ∀ i : Fin n, (X.mulVec (βt - βHat)) i = t * X i k := by
          intro i
          rw [hdiff_sub]
          change ∑ j : Fin p, X i j * (t * (Pi.single k (1 : ℝ) : Fin p → ℝ) j) = t * X i k
          have : ∀ j : Fin p, X i j * (t * (Pi.single k (1 : ℝ) : Fin p → ℝ) j) =
              if j = k then t * X i j else 0 := by
            intro j; simp only [Pi.single_apply]; split_ifs <;> ring
          simp_rw [this]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hgrad_sum :
            ∑ j : Fin p, lassoGrad X y βHat j * (βt j - βHat j) = lassoGrad X y βHat k * t := by
          have : ∀ j : Fin p,
              lassoGrad X y βHat j * (βt j - βHat j) =
              if j = k then lassoGrad X y βHat j * t else 0 := by
            intro j; simp only [βt, Pi.single_apply]; split_ifs <;> ring
          simp_rw [this]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hl1_diff :
            (∑ j : Fin p, |βt j|) - (∑ j : Fin p, |βHat j|) = |βHat k + t| - |βHat k| := by
          rw [← Finset.sum_sub_distrib]
          have : ∀ j : Fin p, |βt j| - |βHat j| = if j = k then |βHat j + t| - |βHat j| else 0 := by
            intro j; simp only [βt, Pi.single_apply]; split_ifs <;> simp
          simp_rw [this]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hle := hmin βt
        have hobj_diff : lassoObj X y lam βt - lassoObj X y lam βHat =
            (∑ i : Fin n, ((X.mulVec (βt - βHat)) i) ^ 2) / (2 * (n : ℝ)) +
              (∑ j : Fin p, lassoGrad X y βHat j * (βt j - βHat j)) +
              lam * ((∑ j : Fin p, |βt j|) - (∑ j : Fin p, |βHat j|)) := by
          unfold lassoObj
          have hq := lasso_quad_diff X y βHat βt hn_ne
          linarith
        rw [hgrad_sum, hl1_diff] at hobj_diff
        simp_rw [hmv] at hobj_diff
        linarith
      set a := (∑ i : Fin n, (X i k) ^ 2) / (2 * (n : ℝ))
      have ha_nn : 0 ≤ a := div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      have hquad_t : ∀ t : ℝ,
          0 ≤ a * t ^ 2 + lassoGrad X y βHat k * t + lam * (|βHat k + t| - |βHat k|) := by
        intro t
        have h1 := hstep t
        have h2 : (∑ i : Fin n, (t * X i k) ^ 2) / (2 * (n : ℝ)) = a * t ^ 2 := by
          unfold a
          have : ∀ i : Fin n, (t * X i k) ^ 2 = t ^ 2 * (X i k) ^ 2 := fun i => by ring
          simp_rw [this, ← Finset.mul_sum]
          ring
        linarith
      -- Helper: if 0 ≤ a * t^2 + c * t for all small t > 0, then c ≥ 0
      have hlin_nonneg : ∀ (c δ : ℝ), 0 < δ → (∀ t : ℝ, 0 < t → t ≤ δ → 0 ≤ a * t ^ 2 + c * t) →
          0 ≤ c := by
        intro c δ hδ hpos
        by_contra hc
        push Not at hc
        let t0 := min δ ((-c) / (2 * (a + 1)))
        have ht0_pos : 0 < t0 := lt_min hδ (div_pos (by linarith) (by linarith))
        have ht0_le1 : t0 ≤ δ := min_le_left _ _
        have ht0_le2 : t0 ≤ (-c) / (2 * (a + 1)) := min_le_right _ _
        have h1 := hpos t0 ht0_pos ht0_le1
        have h2 : a * t0 + c < 0 := by
          have hmul : (a + 1) * t0 ≤ (-c) / 2 := by
            have := mul_le_mul_of_nonneg_left ht0_le2 (by linarith : (0 : ℝ) ≤ a + 1)
            have hsimp : (a + 1) * ((-c) / (2 * (a + 1))) = (-c) / 2 := by
              field_simp [ne_of_gt (by linarith : (0 : ℝ) < a + 1)]
            linarith
          nlinarith
        nlinarith
      -- First prove |g_k| ≤ lam using triangle inequality |βHat k ± t| - |βHat k| ≤ t for t > 0
      have hg_ge : -lam ≤ lassoGrad X y βHat k := by
        have h1 : 0 ≤ lassoGrad X y βHat k + lam := by
          refine hlin_nonneg _ 1 (by norm_num) (fun t ht _ => ?_)
          have htri : |βHat k + t| - |βHat k| ≤ t := by
            have := abs_add_le (βHat k) t
            rw [abs_of_pos ht] at this; linarith
          have hq := hquad_t t
          nlinarith
        linarith
      have hg_le : lassoGrad X y βHat k ≤ lam := by
        have h1 : 0 ≤ -lassoGrad X y βHat k + lam := by
          refine hlin_nonneg _ 1 (by norm_num) (fun t ht _ => ?_)
          have htri : |βHat k + (-t)| - |βHat k| ≤ t := by
            have := abs_add_le (βHat k) (-t)
            rw [abs_neg, abs_of_pos ht] at this; linarith
          have hq := hquad_t (-t)
          nlinarith
        linarith
      refine ⟨abs_le.mpr ⟨hg_ge, hg_le⟩, ?_, ?_⟩
      · intro hpos
        have hle2 : 0 ≤ -(lassoGrad X y βHat k + lam) := by
          refine hlin_nonneg _ (βHat k) hpos (fun t ht htle => ?_)
          have hq := hquad_t (-t)
          have hab1 : |βHat k + -t| = βHat k - t := abs_of_nonneg (by linarith)
          have hab2 : |βHat k| = βHat k := abs_of_pos hpos
          rw [hab1, hab2] at hq
          nlinarith
        linarith
      · intro hneg
        have hle2 : 0 ≤ lassoGrad X y βHat k - lam := by
          refine hlin_nonneg _ (-βHat k) (by linarith) (fun t ht htle => ?_)
          have hq := hquad_t t
          have hab1 : |βHat k + t| = -(βHat k + t) := abs_of_nonpos (by linarith)
          have hab2 : |βHat k| = -βHat k := abs_of_neg hneg
          rw [hab1, hab2] at hq
          nlinarith
        linarith
    · intro hkkt β
      have hq := lasso_quad_diff X y βHat β hn_ne
      have hobj_diff : lassoObj X y lam β - lassoObj X y lam βHat =
          (∑ i : Fin n, ((X.mulVec (β - βHat)) i) ^ 2) / (2 * (n : ℝ)) +
            ∑ k : Fin p, (lassoGrad X y βHat k * (β k - βHat k) + lam * (|β k| - |βHat k|)) := by
        unfold lassoObj
        have hl1 : lam * (∑ k : Fin p, |β k|) - lam * (∑ k : Fin p, |βHat k|) =
            ∑ k : Fin p, lam * (|β k| - |βHat k|) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        rw [Finset.sum_add_distrib]
        linarith
      have h1 : 0 ≤ (∑ i : Fin n, ((X.mulVec (β - βHat)) i) ^ 2) / (2 * (n : ℝ)) :=
        div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      have h2 : 0 ≤ ∑ k : Fin p,
          (lassoGrad X y βHat k * (β k - βHat k) + lam * (|β k| - |βHat k|)) :=
        Finset.sum_nonneg (fun k _ =>
          lasso_kkt_coord_nonneg (hkkt k).1 (hkkt k).2.1 (hkkt k).2.2)
      linarith
  · intro r1 r2 hr1 hr2
    have h1 : 1 - r1 ^ 2 ≠ 0 := by
      have : r1 ^ 2 < 1 := by nlinarith [abs_lt.mp hr1]
      linarith
    have h2 : 1 - r2 ^ 2 ≠ 0 := by
      have : r2 ^ 2 < 1 := by nlinarith [abs_lt.mp hr2]
      linarith
    refine ⟨?_, by simp [markovChainPrec], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [markovChainCov, markovChainPrec, Matrix.mul_apply, Fin.sum_univ_three] <;>
        (field_simp [h1, h2]; ring)
    · simp [markovChainCov]; ring
    · simp [markovChainCov]; exact hr2
  · intro p SigmaMat j
    unfold assump6PrintedRisk
    simp

/-- **Theorem 5 (Theorem 1 / Supplement A Exponent Erratum & Single-Graph Consistency Bound)**:
    1. **Erratum C Audit**: under Theorem 1's printed dimension scaling
       `p_pub(n) = C exp(m_4 n^{c_7} - log n)`, Supplement A's union bound satisfies
       `suppAUnionBound n (p_pub n) m_4 c_7 = C² exp(+m_4 n^{c_7})`, which diverges to `+∞`
       as `n → ∞` (missing factor of `1/2` in the exponent!).
    2. At the exact half-exponent boundary `p_half(n) = C exp((m_4/2) n^{c_7} - log n)`,
       `suppAUnionBound = C²` identically (still failing to converge to `0`).
    3. Under the repaired sub-half-exponent scaling `p_rep(n) = C exp((m_4/2 - δ) n^{c_7} - log n)`
       (`δ > 0`), `suppAUnionBound = C² exp(-2 δ n^{c_7}) → 0` exponentially fast as `n → ∞`.
    4. **Tighter Single-Graph Consistency Bound**: conditioning on the single deterministic
       supergraph event `{Û^NS = U*}` gives `1 - C_1 exp(-m_1 n^{m_2}) - C_2 exp(-m_4 n^{c_7}) → 1`
       WITHOUT requiring any `n² p²` union-bound factor over candidate LARS graphs. -/
theorem solution_pfci_asymptotic_consistency_and_exponent_erratum :
    (∀ C m4 c7 : ℝ, 0 < C → 0 < m4 → 0 < c7 →
      (∀ n : ℝ, 0 < n →
        suppAUnionBound n (pScalingPublished C m4 c7 n) m4 c7 =
          C ^ 2 * Real.exp (m4 * n ^ c7)) ∧
      Tendsto (fun n : ℝ => suppAUnionBound n (pScalingPublished C m4 c7 n) m4 c7)
        atTop atTop) ∧
    (∀ C m4 c7 n : ℝ, 0 < n →
      suppAUnionBound n (pScalingHalfBoundary C m4 c7 n) m4 c7 = C ^ 2) ∧
    (∀ C m4 c7 δ : ℝ, 0 < C → 0 < m4 → 0 < c7 → 0 < δ →
      (∀ n : ℝ, 0 < n →
        suppAUnionBound n (pScalingRepaired C m4 c7 δ n) m4 c7 =
          C ^ 2 * Real.exp (-2 * δ * n ^ c7)) ∧
      Tendsto (fun n : ℝ => suppAUnionBound n (pScalingRepaired C m4 c7 δ n) m4 c7)
        atTop (nhds 0)) ∧
    (∀ C1 C2 m1 m2 m4 c7 : ℝ, 0 < m1 → 0 < m2 → 0 < m4 → 0 < c7 →
      Tendsto (fun n : ℝ => 1 - C1 * Real.exp (-m1 * n ^ m2) - C2 * Real.exp (-m4 * n ^ c7))
        atTop (nhds 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C m4 c7 hC hm4 hc7
    have heq : ∀ n : ℝ, 0 < n →
        suppAUnionBound n (pScalingPublished C m4 c7 n) m4 c7 =
          C ^ 2 * Real.exp (m4 * n ^ c7) := by
      intro n hn
      unfold suppAUnionBound pScalingPublished
      rw [mul_pow, Real.exp_sub, Real.exp_log hn, div_pow, ← Real.exp_nat_mul]
      have hne : n ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hn)
      have hexp : Real.exp ((2 : ℕ) * (m4 * n ^ c7)) * Real.exp (-m4 * n ^ c7) =
          Real.exp (m4 * n ^ c7) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc n ^ 2 * (C ^ 2 * (Real.exp ((2 : ℕ) * (m4 * n ^ c7)) / n ^ 2)) *
              Real.exp (-m4 * n ^ c7)
          = C ^ 2 * (Real.exp ((2 : ℕ) * (m4 * n ^ c7)) * Real.exp (-m4 * n ^ c7)) := by
              field_simp [hne]
        _ = C ^ 2 * Real.exp (m4 * n ^ c7) := by rw [hexp]
    refine ⟨heq, ?_⟩
    have hpow : Tendsto (fun n : ℝ => m4 * n ^ c7) atTop atTop :=
      Tendsto.const_mul_atTop hm4 (tendsto_rpow_pos_atTop hc7)
    have hexp : Tendsto (fun n : ℝ => C ^ 2 * Real.exp (m4 * n ^ c7)) atTop atTop :=
      Tendsto.const_mul_atTop (sq_pos_of_pos hC) (Real.tendsto_exp_atTop.comp hpow)
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    exact (heq n hn).symm
  · intro C m4 c7 n hn
    unfold suppAUnionBound pScalingHalfBoundary
    rw [mul_pow, Real.exp_sub, Real.exp_log hn, div_pow, ← Real.exp_nat_mul]
    have hne : n ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hn)
    have hexp : Real.exp ((2 : ℕ) * (m4 / 2 * n ^ c7)) * Real.exp (-m4 * n ^ c7) = 1 := by
      rw [← Real.exp_add]
      have : ((2 : ℕ) : ℝ) * (m4 / 2 * n ^ c7) + -m4 * n ^ c7 = 0 := by push_cast; ring
      rw [this, Real.exp_zero]
    calc n ^ 2 * (C ^ 2 * (Real.exp ((2 : ℕ) * (m4 / 2 * n ^ c7)) / n ^ 2)) *
            Real.exp (-m4 * n ^ c7)
        = C ^ 2 * (Real.exp ((2 : ℕ) * (m4 / 2 * n ^ c7)) * Real.exp (-m4 * n ^ c7)) := by
            field_simp [hne]
      _ = C ^ 2 := by rw [hexp, mul_one]
  · intro C m4 c7 δ hC hm4 hc7 hδ
    have heq : ∀ n : ℝ, 0 < n →
        suppAUnionBound n (pScalingRepaired C m4 c7 δ n) m4 c7 =
          C ^ 2 * Real.exp (-2 * δ * n ^ c7) := by
      intro n hn
      unfold suppAUnionBound pScalingRepaired
      rw [mul_pow, Real.exp_sub, Real.exp_log hn, div_pow, ← Real.exp_nat_mul]
      have hne : n ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hn)
      have hexp : Real.exp ((2 : ℕ) * ((m4 / 2 - δ) * n ^ c7)) * Real.exp (-m4 * n ^ c7) =
          Real.exp (-2 * δ * n ^ c7) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      calc n ^ 2 * (C ^ 2 * (Real.exp ((2 : ℕ) * ((m4 / 2 - δ) * n ^ c7)) / n ^ 2)) *
              Real.exp (-m4 * n ^ c7)
          = C ^ 2 * (Real.exp ((2 : ℕ) * ((m4 / 2 - δ) * n ^ c7)) * Real.exp (-m4 * n ^ c7)) := by
              field_simp [hne]
        _ = C ^ 2 * Real.exp (-2 * δ * n ^ c7) := by rw [hexp]
    refine ⟨heq, ?_⟩
    have hpow : Tendsto (fun n : ℝ => 2 * δ * n ^ c7) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) (tendsto_rpow_pos_atTop hc7)
    have hneg : Tendsto (fun n : ℝ => -2 * δ * n ^ c7) atTop atBot := by
      have := tendsto_neg_atTop_atBot.comp hpow
      refine this.congr (fun n => by simp only [Function.comp_apply]; ring)
    have hexp0 : Tendsto (fun n : ℝ => C ^ 2 * Real.exp (-2 * δ * n ^ c7)) atTop (nhds 0) := by
      have := (Real.tendsto_exp_atBot.comp hneg).const_mul (C ^ 2)
      simpa using this
    refine hexp0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n hn
    exact (heq n hn).symm
  · intro C1 C2 m1 m2 m4 c7 hm1 hm2 hm4 hc7
    have h1 : Tendsto (fun n : ℝ => C1 * Real.exp (-m1 * n ^ m2)) atTop (nhds 0) := by
      have hp : Tendsto (fun n : ℝ => m1 * n ^ m2) atTop atTop :=
        Tendsto.const_mul_atTop hm1 (tendsto_rpow_pos_atTop hm2)
      have hn : Tendsto (fun n : ℝ => -m1 * n ^ m2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp hp).congr (fun n => by simp only [Function.comp_apply]; ring)
      simpa using (Real.tendsto_exp_atBot.comp hn).const_mul C1
    have h2 : Tendsto (fun n : ℝ => C2 * Real.exp (-m4 * n ^ c7)) atTop (nhds 0) := by
      have hp : Tendsto (fun n : ℝ => m4 * n ^ c7) atTop atTop :=
        Tendsto.const_mul_atTop hm4 (tendsto_rpow_pos_atTop hc7)
      have hn : Tendsto (fun n : ℝ => -m4 * n ^ c7) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp hp).congr (fun n => by simp only [Function.comp_apply]; ring)
      simpa using (Real.tendsto_exp_atBot.comp hn).const_mul C2
    have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub h2
    simpa using hcomb

/-- **Theorem 6 (FCI-PAG Soundness, Moral-Graph = Markov-Blanket Identity & PPMI Speedup)**:
    1. In any DAG `G`, the ancestor relation `IsAncestor G` is antisymmetric; consequently,
       under Section 4's Conditions 3–4 (`ValidFCIPAG G`), no edge can carry tails at both
       endpoints (`u — v` requires selection variables `S`, omitted in Condition 4 line 275),
       and every directed edge `u → v` induces strict ancestral order `IsAncestor G u v ∧ ¬ IsAncestor G v u`.
    2. **Moral-Graph = Markov-Blanket Identity**: for ANY directed graph `G` and nodes `y, v`,
       `InMoralGraph G y v ↔ InMarkovBlanket G y v` (directly linking Stage 1 Meinshausen–Bühlmann
       neighborhood selection to Section 5.3's Parkinson's cohort Markov blanket).
    3. **Sparse Pruning Speedup**: reducing all `p (p - 1) / 2` pairs to a sparse skeleton with
       degree `≤ dMax` yields a pair-reduction ratio `(p - 1) / dMax` (for PPMI `p = 2924`,
       `dMax = 10`: `2923 / 10 = 292.3×` fewer initial pairs). -/
theorem solution_fci_pag_soundness_and_pruning_speedup :
    (∀ {V : Type*} (G : DirectedGraph V), IsDAG G →
      (∀ u v : V, IsAncestor G u v → IsAncestor G v u → u = v) ∧
      (∀ (P : ValidFCIPAG G) (u v : V), P.adj u v →
        ¬ (P.markAt u v = EdgeMark.tail ∧ P.markAt v u = EdgeMark.tail)) ∧
      (∀ (P : ValidFCIPAG G) (u v : V), P.adj u v →
        P.markAt v u = EdgeMark.tail → P.markAt u v = EdgeMark.arrowhead →
        IsAncestor G u v ∧ ¬ IsAncestor G v u)) ∧
    (∀ {V : Type*} (G : DirectedGraph V) (y v : V),
      InMoralGraph G y v ↔ InMarkovBlanket G y v) ∧
    (∀ p dMax : ℝ, 2 ≤ p → 0 < dMax →
      (p * (p - 1) / 2) / (p * dMax / 2) = (p - 1) / dMax) ∧
    ((2924 : ℝ) * (2924 - 1) / 2 = 4273426 ∧ ((2924 : ℝ) - 1) / 10 = 2923 / 10) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · intro V G hDAG
    have hanti : ∀ u v : V, IsAncestor G u v → IsAncestor G v u → u = v := by
      intro u v huv hvu
      by_contra hne
      have ht1 : Relation.TransGen G u v :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp huv).resolve_left (Ne.symm hne)
      have ht2 : Relation.TransGen G v u :=
        (Relation.reflTransGen_iff_eq_or_transGen.mp hvu).resolve_left hne
      exact hDAG u (Relation.TransGen.trans ht1 ht2)
    refine ⟨hanti, ?_, ?_⟩
    · intro P u v hadj ⟨ht1, ht2⟩
      have hvu : IsAncestor G v u := P.tail_sound u v hadj ht1
      have huv : IsAncestor G u v := P.tail_sound v u (P.symm_adj u v hadj) ht2
      have heq : u = v := hanti u v huv hvu
      subst heq
      exact P.irrefl_adj u hadj
    · intro P u v hadj htail harrow
      exact ⟨P.tail_sound v u (P.symm_adj u v hadj) htail, P.arrowhead_sound u v hadj harrow⟩
  · intro V G y v
    unfold InMoralGraph InMarkovBlanket
    constructor
    · rintro ⟨hne, h1 | h2 | h3⟩
      · exact ⟨hne.symm, Or.inr (Or.inl h1)⟩
      · exact ⟨hne.symm, Or.inl h2⟩
      · exact ⟨hne.symm, Or.inr (Or.inr h3)⟩
    · rintro ⟨hne, h1 | h2 | h3⟩
      · exact ⟨hne.symm, Or.inr (Or.inl h1)⟩
      · exact ⟨hne.symm, Or.inl h2⟩
      · exact ⟨hne.symm, Or.inr (Or.inr h3)⟩
  · intro p dMax hp hd
    have hpne : p ≠ 0 := by linarith
    have hdne : dMax ≠ 0 := ne_of_gt hd
    field_simp [hpne, hdne]

/-- **Theorem 7 (F1, MCC Cauchy–Schwarz Identity & Section 3.1 Simulation 1 Errata)**:
    1. For `tp > 0, fp ≥ 0, fn ≥ 0`: `f1Score tp fp fn = 2 tp / (2 tp + fp + fn) ∈ (0, 1]`,
       with `f1Score tp fp fn = 1 ↔ fp = 0 ∧ fn = 0`.
    2. Exact Cauchy–Schwarz polynomial identity for MCC:
       `(tp+fp)(tp+fn)(tn+fp)(tn+fn) - (tn*tp - fn*fp)² = (tp+fp+tn+fn)(tp*fp*tn + tp*fp*fn + tp*tn*fn + fp*tn*fn)`,
       proving `|mccTrue tp fp tn fn| ≤ 1` for all nonnegative confusion matrices with positive marginals.
    3. **Section 3.1 Erratum D1 Audit (line 177 missing division in MCC)**:
       at `tp = 75, tn = 4875, fp = 0, fn = 0`, `mccTrue = 1` whereas the printed product
       formula `mccPrintedProduct = 133681640625`.
    4. **Section 3.1 Erratum D2 Audit (line 173 `p² π` vs. `p π²`)**:
       for `p > 0, π > 0`, `erCommonNeighborsPrinted p π / erCommonNeighborsTrue p π = p / π`;
       at `π = 3 / 200`, `erCommonNeighborsTrue (100 * k) (3 / 200) = (9 / 400) * k` (exact match
       to all 10 reported `c_4` values `0.0225, ..., 0.225`), whereas `erCommonNeighborsPrinted`
       yields `150` at `p = 100` (`20000/3`-fold error) and `15000` at `p = 1000` (`200000/3`-fold error). -/
theorem solution_metrics_mcc_f1_and_simulation_sparsity_errata :
    (∀ tp fp fn : ℝ, 0 < tp → 0 ≤ fp → 0 ≤ fn →
      f1Score tp fp fn = 2 * tp / (2 * tp + fp + fn) ∧
      0 < f1Score tp fp fn ∧ f1Score tp fp fn ≤ 1 ∧
      (f1Score tp fp fn = 1 ↔ fp = 0 ∧ fn = 0)) ∧
    (∀ tp fp tn fn : ℝ,
      (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) - (tn * tp - fn * fp) ^ 2 =
        (tp + fp + tn + fn) * (tp * fp * tn + tp * fp * fn + tp * tn * fn + fp * tn * fn)) ∧
    (∀ tp fp tn fn : ℝ, 0 ≤ tp → 0 ≤ fp → 0 ≤ tn → 0 ≤ fn →
      0 < (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) →
      |mccTrue tp fp tn fn| ≤ 1) ∧
    (mccTrue 75 0 4875 0 = 1 ∧ mccPrintedProduct 75 0 4875 0 = 133681640625) ∧
    (∀ p π : ℝ, 0 < p → 0 < π →
      erCommonNeighborsPrinted p π / erCommonNeighborsTrue p π = p / π) ∧
    ((∀ k : ℝ, erCommonNeighborsTrue (100 * k) (3 / 200) = 9 / 400 * k) ∧
      erCommonNeighborsPrinted 100 (3 / 200) = 150 ∧
      erCommonNeighborsPrinted 1000 (3 / 200) = 15000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tp fp fn htp hfp hfn
    have h1 : 0 < tp + fp := by linarith
    have h2 : 0 < tp + fn := by linarith
    have h3 : 0 < 2 * tp + fp + fn := by linarith
    have heq : f1Score tp fp fn = 2 * tp / (2 * tp + fp + fn) := by
      unfold f1Score edgePrecision edgeRecall
      have h1ne : tp + fp ≠ 0 := ne_of_gt h1
      have h2ne : tp + fn ≠ 0 := ne_of_gt h2
      have h3ne : 2 * tp + fp + fn ≠ 0 := ne_of_gt h3
      have hsum_ne : tp / (tp + fp) + tp / (tp + fn) ≠ 0 := by positivity
      field_simp [h1ne, h2ne, h3ne, hsum_ne]
      ring
    refine ⟨heq, ?_, ?_, ?_⟩
    · rw [heq]; positivity
    · rw [heq, div_le_one h3]; linarith
    · rw [heq, div_eq_one_iff_eq (ne_of_gt h3)]
      constructor
      · intro h; constructor <;> linarith
      · rintro ⟨rfl, rfl⟩; ring
  · intro tp fp tn fn; ring
  · intro tp fp tn fn htp hfp htn hfn hden
    unfold mccTrue
    have hrt_pos : 0 < Real.sqrt ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn)) :=
      Real.sqrt_pos.mpr hden
    rw [abs_div, abs_of_pos hrt_pos, div_le_one hrt_pos]
    have hcs : (tn * tp - fn * fp) ^ 2 ≤ (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) := by
      have hid : (tp + fp) * (tp + fn) * (tn + fp) * (tn + fn) - (tn * tp - fn * fp) ^ 2 =
          (tp + fp + tn + fn) * (tp * fp * tn + tp * fp * fn + tp * tn * fn + fp * tn * fn) := by
        ring
      have hnn : 0 ≤ (tp + fp + tn + fn) *
          (tp * fp * tn + tp * fp * fn + tp * tn * fn + fp * tn * fn) := by positivity
      linarith
    have hsq := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq_eq_abs] at hsq
  · unfold mccTrue mccPrintedProduct
    have hsq : ((75 : ℝ) + 0) * (75 + 0) * (4875 + 0) * (4875 + 0) = (365625 : ℝ) ^ 2 := by
      norm_num
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 365625)]
    norm_num
  · intro p π hp hπ
    unfold erCommonNeighborsPrinted erCommonNeighborsTrue
    field_simp [ne_of_gt hp, ne_of_gt hπ]
  · refine ⟨?_, ?_, ?_⟩
    · intro k; unfold erCommonNeighborsTrue; ring
    · unfold erCommonNeighborsPrinted; norm_num
    · unfold erCommonNeighborsPrinted; norm_num

end

end BioProblems.ParkinsonPenalizedFCICausalDAG
