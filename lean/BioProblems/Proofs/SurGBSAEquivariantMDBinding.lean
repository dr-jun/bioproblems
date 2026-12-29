import BioProblems.Statements.SurGBSAEquivariantMDBinding

/-!
# Formal Proofs for SurGBSA `E(3)`-Equivariant MD Representation Learning

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
verbatim dataset-retention audit (`1,070,272 / 1,464,000 = 73.11%` vs printed `76%`) for
`arXiv:2509.03084` (`method.tex`).
-/

namespace BioProblems.SurGBSAEquivariantMDBinding

noncomputable section

open Finset

/-! ### Suite 1: `E(3)` Invariance of Pairwise Squared Distances (`Eq. 4`) -/

theorem solution_egnn_squared_distance_e3_invariance :
    ∀ (Q : Fin 3 → Fin 3 → ℝ) (t u v : Fin 3 → ℝ),
      (∀ w : Fin 3 → ℝ, sqNorm3 (matVec3 Q w) = sqNorm3 w) →
      sqDist3 (rigid3 Q t u) (rigid3 Q t v) = sqDist3 u v := by
  intro Q t u v hQ
  have hdiff : (fun c => rigid3 Q t u c - rigid3 Q t v c) = matVec3 Q (fun c => u c - v c) := by
    ext a
    unfold rigid3 matVec3
    have h1 : (∑ b : Fin 3, Q a b * u b) + t a - ((∑ b : Fin 3, Q a b * v b) + t a) =
        (∑ b : Fin 3, Q a b * u b) - ∑ b : Fin 3, Q a b * v b := by ring
    rw [h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  unfold sqDist3
  rw [hdiff, hQ]

/-! ### Suite 2: Exact `E(3)` Equivariance of EGCL Coordinate Update (`Eq. 5`) -/

theorem solution_egnn_coordinate_update_e3_equivariance :
    ∀ {M : ℕ} (Q : Fin 3 → Fin 3 → ℝ) (t : Fin 3 → ℝ) (C : ℝ)
      (x : Fin M → Fin 3 → ℝ) (w : Fin M → Fin M → ℝ) (i : Fin M) (a : Fin 3),
      egclCoordUpdate C (fun k => rigid3 Q t (x k)) w i a =
        rigid3 Q t (egclCoordUpdate C x w i) a := by
  intro M Q t C x w i a
  unfold egclCoordUpdate rigid3 matVec3
  have hsub : ∀ j : Fin M,
      ((∑ b : Fin 3, Q a b * x i b) + t a - ((∑ b : Fin 3, Q a b * x j b) + t a)) * w i j =
        ∑ b : Fin 3, Q a b * ((x i b - x j b) * w i j) := by
    intro j
    have h1 : (∑ b : Fin 3, Q a b * x i b) + t a - ((∑ b : Fin 3, Q a b * x j b) + t a) =
        ∑ b : Fin 3, Q a b * (x i b - x j b) := by
      have : (∑ b : Fin 3, Q a b * x i b) + t a - ((∑ b : Fin 3, Q a b * x j b) + t a) =
          (∑ b : Fin 3, Q a b * x i b) - ∑ b : Fin 3, Q a b * x j b := by ring
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hsub]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hrhs : ∑ b : Fin 3, Q a b * (x i b + C * ∑ j : Fin M, (x i b - x j b) * w i j) =
      (∑ b : Fin 3, Q a b * x i b) + ∑ b : Fin 3, C * ∑ j : Fin M, Q a b * ((x i b - x j b) * w i j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_add, ← mul_assoc, mul_comm (Q a b) C, mul_assoc, Finset.mul_sum]
  rw [hrhs]
  ring

/-! ### Suite 3: Exact Center-of-Mass Conservation Under Symmetric Edge Weights (`Eq. 5`) -/

theorem solution_egnn_center_of_mass_conservation :
    ∀ {M : ℕ} (C : ℝ) (x : Fin M → Fin 3 → ℝ) (w : Fin M → Fin M → ℝ) (a : Fin 3),
      (∀ i j : Fin M, w i j = w j i) →
      ∑ i : Fin M, egclCoordUpdate C x w i a = ∑ i : Fin M, x i a := by
  intro M C x w a hsym
  unfold egclCoordUpdate
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hzero : ∑ i : Fin M, ∑ j : Fin M, (x i a - x j a) * w i j = 0 := by
    have hswap : ∑ i : Fin M, ∑ j : Fin M, (x i a - x j a) * w i j =
        -(∑ i : Fin M, ∑ j : Fin M, (x i a - x j a) * w i j) := by
      calc ∑ i : Fin M, ∑ j : Fin M, (x i a - x j a) * w i j
          = ∑ j : Fin M, ∑ i : Fin M, (x i a - x j a) * w i j := Finset.sum_comm
        _ = ∑ j : Fin M, ∑ i : Fin M, -((x j a - x i a) * w j i) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hsym i j]; ring
        _ = -(∑ j : Fin M, ∑ i : Fin M, (x j a - x i a) * w j i) := by
            simp only [Finset.sum_neg_distrib]
    linarith
  rw [hzero, mul_zero, add_zero]

/-! ### Suite 4: Average Graph Pooling Convex-Hull Enclosure & L2 Norm Bound (`Eq. 6`) -/

theorem solution_graph_avg_pooling_enclosure_and_l2_bound :
    (∀ {V d : ℕ} (h : Fin V → Fin d → ℝ) (lo hi : ℝ) (k : Fin d),
      0 < V → (∀ i, lo ≤ h i k ∧ h i k ≤ hi) →
      lo ≤ avgPool h k ∧ avgPool h k ≤ hi) ∧
    (∀ {V d : ℕ} (h : Fin V → Fin d → ℝ), 0 < V →
      ∑ k : Fin d, (avgPool h k) ^ 2 ≤ (1 / (V : ℝ)) * ∑ i : Fin V, ∑ k : Fin d, (h i k) ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro V d h lo hi k hV hb
    unfold avgPool
    have hVp : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
    have hlo : (V : ℝ) * lo ≤ ∑ i : Fin V, h i k := by
      calc (V : ℝ) * lo = ∑ _i : Fin V, lo := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin V, h i k := Finset.sum_le_sum fun i _ => (hb i).1
    have hhi : ∑ i : Fin V, h i k ≤ (V : ℝ) * hi := by
      calc ∑ i : Fin V, h i k ≤ ∑ _i : Fin V, hi := Finset.sum_le_sum fun i _ => (hb i).2
        _ = (V : ℝ) * hi := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 1 / (V : ℝ))
    have h2 := mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ 1 / (V : ℝ))
    have eq1 : 1 / (V : ℝ) * ((V : ℝ) * lo) = lo := by field_simp [ne_of_gt hVp]
    have eq2 : 1 / (V : ℝ) * ((V : ℝ) * hi) = hi := by field_simp [ne_of_gt hVp]
    exact ⟨by linarith, by linarith⟩
  · intro V d h hV
    unfold avgPool
    have hVp : (0 : ℝ) < (V : ℝ) := Nat.cast_pos.mpr hV
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin V => (1 : ℝ)) (fun i => h i k)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hmul : (1 / (V : ℝ)) ^ 2 * (∑ i : Fin V, h i k) ^ 2 ≤
        (1 / (V : ℝ)) ^ 2 * ((V : ℝ) * ∑ i : Fin V, (h i k) ^ 2) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have hl : ((1 / (V : ℝ)) * ∑ i : Fin V, h i k) ^ 2 = (1 / (V : ℝ)) ^ 2 * (∑ i : Fin V, h i k) ^ 2 := by ring
    have hr : (1 / (V : ℝ)) ^ 2 * ((V : ℝ) * ∑ i : Fin V, (h i k) ^ 2) =
        (1 / (V : ℝ)) * ∑ i : Fin V, (h i k) ^ 2 := by field_simp [ne_of_gt hVp]
    linarith

/-! ### Suite 5: MM-GBSA Target Scaling Order-Reversal & Dataset Retention Percentage Audit (`method.tex`) -/

theorem solution_mmgbsa_scaling_and_filtering_audit :
    -- Rescaling `y_scaled = Delta G / (-10)` maps `[-100, -10]` onto `[1, 10]` and strictly reverses order
    (∀ dg : ℝ, -100 ≤ dg → dg ≤ -10 → 1 ≤ mmgbsaScaled dg ∧ mmgbsaScaled dg ≤ 10) ∧
    (∀ dg1 dg2 : ℝ, dg1 < dg2 → mmgbsaScaled dg2 < mmgbsaScaled dg1) ∧
    -- Dataset retention audit (`method.tex` Sec. Dataset):
    -- Exact MD frame total = 244 * 6 * 1000 = 1,464,000; retained = 1,070,272 gives 73.11% (NOT printed 76%!),
    -- because dividing by rounded 1.4M yields 76.45% (a 2.89 percentage-point discrepancy!)
    ((244 : ℝ) * 6 * 1000 = 1464000 ∧
      731 / 1000 < (1070272 : ℝ) / 1464000 ∧
      (1070272 : ℝ) / 1464000 < 732 / 1000 ∧
      76 / 100 < (1070272 : ℝ) / 1400000) := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro dg hlo hhi; unfold mmgbsaScaled; constructor <;> linarith
  · intro dg1 dg2 hlt; unfold mmgbsaScaled; linarith

end

end BioProblems.SurGBSAEquivariantMDBinding
