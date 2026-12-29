import BioProblems.Statements.CollaborativeFilteringDrugResponse

/-!
# Formal Proofs for Collaborative Filtering Gene-Expression Drug Response

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites for
Qian, Sidiropoulos, Amiridi, and Emad (2018, `arXiv:1810.12758`, Eqs. 5-16).
-/

namespace BioProblems.CollaborativeFilteringDrugResponse

noncomputable section

open Finset

/-! ### Suite 1: Exact Block-Matrix Frobenius Stacking Equivalence (`Eqs. 5-6`) -/

theorem solution_block_frobenius_stacking_equivalence :
    ∀ {M L F : ℕ} (rho : ℝ) (G : Fin M → Fin L → ℝ) (A : Fin M → Fin F → ℝ)
      (B : Fin L → Fin F → ℝ) (beta : Fin L → ℝ) (w : Fin F → ℝ) (r : Fin M → ℝ) (e : ℝ),
      0 ≤ rho →
      cfObjective rho G A B beta w r e =
        ∑ m : Fin M,
          ((∑ l : Fin L, ((G m l - beta l) - ∑ f : Fin F, A m f * B l f) ^ 2) +
            (Real.sqrt rho * (r m - e) - ∑ f : Fin F, A m f * (Real.sqrt rho * w f)) ^ 2) := by
  intro M L F rho G A B beta w r e hrho
  unfold cfObjective geneReconLoss drugRespLoss
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hpull : ∑ f : Fin F, A m f * (Real.sqrt rho * w f) =
        Real.sqrt rho * ∑ f : Fin F, A m f * w f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => by ring
    rw [hpull]
    have hsq : (Real.sqrt rho * (r m - e) - Real.sqrt rho * ∑ f : Fin F, A m f * w f) ^ 2 =
        (Real.sqrt rho) ^ 2 * ((∑ f : Fin F, A m f * w f) - r m + e) ^ 2 := by ring
    rw [hsq, Real.sq_sqrt hrho]

/-! ### Suite 2: Exact Global Optimality of ALS Intercept `e*` via Pythagorean Decomposition (`Eq. 12`) -/

theorem solution_als_intercept_global_optimality :
    (∀ {M F : ℕ} (A : Fin M → Fin F → ℝ) (w : Fin F → ℝ) (r : Fin M → ℝ) (e : ℝ), 0 < M →
      drugRespLoss A w r e =
        drugRespLoss A w r (optIntercept A w r) + (M : ℝ) * (e - optIntercept A w r) ^ 2) ∧
    (∀ {M F : ℕ} (A : Fin M → Fin F → ℝ) (w : Fin F → ℝ) (r : Fin M → ℝ) (e : ℝ), 0 < M →
      drugRespLoss A w r (optIntercept A w r) ≤ drugRespLoss A w r e) := by
  have hpyth : ∀ {M F : ℕ} (A : Fin M → Fin F → ℝ) (w : Fin F → ℝ) (r : Fin M → ℝ) (e : ℝ), 0 < M →
      drugRespLoss A w r e =
        drugRespLoss A w r (optIntercept A w r) + (M : ℝ) * (e - optIntercept A w r) ^ 2 := by
    intro M F A w r e hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
    set eS := optIntercept A w r
    have hcent : ∑ m : Fin M, ((∑ f : Fin F, A m f * w f) - r m + eS) = 0 := by
      have heS : (M : ℝ) * eS = ∑ m : Fin M, (r m - ∑ f : Fin F, A m f * w f) := by
        show (M : ℝ) * ((1 / (M : ℝ)) * ∑ m : Fin M, (r m - ∑ f : Fin F, A m f * w f)) = _
        field_simp [hM0]
      have hsp : ∑ m : Fin M, ((∑ f : Fin F, A m f * w f) - r m + eS) =
          -(∑ m : Fin M, (r m - ∑ f : Fin F, A m f * w f)) + (M : ℝ) * eS := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m _ => by ring
      linarith
    unfold drugRespLoss
    have hexp : ∀ m : Fin M, ((∑ f : Fin F, A m f * w f) - r m + e) ^ 2 =
        ((∑ f : Fin F, A m f * w f) - r m + eS) ^ 2 +
          2 * (e - eS) * ((∑ f : Fin F, A m f * w f) - r m + eS) + (e - eS) ^ 2 := fun m => by ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcent, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨hpyth, ?_⟩
  intro M F A w r e hM
  rw [hpyth A w r e hM]
  have hnn : 0 ≤ (M : ℝ) * (e - optIntercept A w r) ^ 2 := mul_nonneg (Nat.cast_nonneg M) (sq_nonneg _)
  linarith

/-! ### Suite 3: Zero-Mean Residual Centering & Constant Drug-Response Shift Invariance (`Eq. 12`) -/

theorem solution_zero_mean_centering_and_shift_invariance :
    (∀ {M F : ℕ} (A : Fin M → Fin F → ℝ) (w : Fin F → ℝ) (r : Fin M → ℝ) (c : ℝ), 0 < M →
      optIntercept A w (fun m => r m + c) = optIntercept A w r + c) ∧
    (∀ {M F : ℕ} (A : Fin M → Fin F → ℝ) (w : Fin F → ℝ) (r : Fin M → ℝ) (e c : ℝ),
      drugRespLoss A w (fun m => r m + c) (e + c) = drugRespLoss A w r e) := by
  refine ⟨?_, ?_⟩
  · intro M F A w r c hM
    unfold optIntercept
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM)
    have hsp : ∑ m : Fin M, (r m + c - ∑ f : Fin F, A m f * w f) =
        (∑ m : Fin M, (r m - ∑ f : Fin F, A m f * w f)) + (M : ℝ) * c := by
      have : ∀ m : Fin M, r m + c - ∑ f : Fin F, A m f * w f =
          (r m - ∑ f : Fin F, A m f * w f) + c := fun m => by ring
      simp_rw [this]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsp]; field_simp [hM0]
  · intro M F A w r e c
    unfold drugRespLoss
    refine Finset.sum_congr rfl fun m _ => by ring

/-! ### Suite 4: Exact Normal-Equation Optimality of `w*` (`Eq. 11`) & Monotonic ALS Descent -/

theorem solution_normal_equation_w_global_optimality :
    ∀ {M F : ℕ} (A : Fin M → Fin F → ℝ) (wStar w : Fin F → ℝ) (r : Fin M → ℝ) (e : ℝ),
      -- Normal equation `A^T (A w* - r + e 1) = 0` (`Eq. 11`)
      (∀ f : Fin F, ∑ m : Fin M, A m f * ((∑ k : Fin F, A m k * wStar k) - r m + e) = 0) →
      drugRespLoss A w r e =
        drugRespLoss A wStar r e + ∑ m : Fin M, (∑ f : Fin F, A m f * (w f - wStar f)) ^ 2 ∧
      drugRespLoss A wStar r e ≤ drugRespLoss A w r e := by
  intro M F A wStar w r e hnorm
  have hpyth : drugRespLoss A w r e =
      drugRespLoss A wStar r e + ∑ m : Fin M, (∑ f : Fin F, A m f * (w f - wStar f)) ^ 2 := by
    unfold drugRespLoss
    have hdiff : ∀ m : Fin M, (∑ f : Fin F, A m f * w f) - r m + e =
        ((∑ f : Fin F, A m f * wStar f) - r m + e) + ∑ f : Fin F, A m f * (w f - wStar f) := by
      intro m
      have h1 : ∑ f : Fin F, A m f * (w f - wStar f) =
          (∑ f : Fin F, A m f * w f) - ∑ f : Fin F, A m f * wStar f := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ => by ring
      linarith
    have hexp : ∀ m : Fin M, ((∑ f : Fin F, A m f * w f) - r m + e) ^ 2 =
        ((∑ f : Fin F, A m f * wStar f) - r m + e) ^ 2 +
          2 * (((∑ f : Fin F, A m f * wStar f) - r m + e) * ∑ f : Fin F, A m f * (w f - wStar f)) +
          (∑ f : Fin F, A m f * (w f - wStar f)) ^ 2 := by
      intro m; rw [hdiff m]; ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcross : ∑ m : Fin M, (((∑ f : Fin F, A m f * wStar f) - r m + e) *
        ∑ f : Fin F, A m f * (w f - wStar f)) = 0 := by
      have h1 : ∀ m : Fin M, ((∑ f : Fin F, A m f * wStar f) - r m + e) *
          (∑ f : Fin F, A m f * (w f - wStar f)) =
          ∑ f : Fin F, (w f - wStar f) * (A m f * ((∑ k : Fin F, A m k * wStar k) - r m + e)) := by
        intro m
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      have h2 : ∀ f : Fin F, ∑ m : Fin M, (w f - wStar f) *
          (A m f * ((∑ k : Fin F, A m k * wStar k) - r m + e)) = 0 := by
        intro f
        rw [← Finset.mul_sum, hnorm f, mul_zero]
      simp [h2]
    rw [hcross, mul_zero, add_zero]
  refine ⟨hpyth, ?_⟩
  rw [hpyth]
  have hnn : 0 ≤ ∑ m : Fin M, (∑ f : Fin F, A m f * (w f - wStar f)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-! ### Suite 5: Latent-Space Scaling Gauge Invariance & Clean-Algebra Audit (`Eqs. 5-16`) -/

theorem solution_latent_gauge_invariance_and_audit :
    ∀ {M L F : ℕ} (rho c : ℝ) (G : Fin M → Fin L → ℝ) (A : Fin M → Fin F → ℝ)
      (B : Fin L → Fin F → ℝ) (beta : Fin L → ℝ) (w : Fin F → ℝ) (r : Fin M → ℝ) (e : ℝ),
      c ≠ 0 →
      cfObjective rho G (fun m f => c * A m f) (fun l f => (1 / c) * B l f) beta
        (fun f => (1 / c) * w f) r e = cfObjective rho G A B beta w r e := by
  intro M L F rho c G A B beta w r e hc
  unfold cfObjective geneReconLoss drugRespLoss
  have hprodB : ∀ m l, ∑ f : Fin F, (c * A m f) * ((1 / c) * B l f) = ∑ f : Fin F, A m f * B l f :=
    fun m l => Finset.sum_congr rfl fun f _ => by field_simp [hc]
  have hprodW : ∀ m, ∑ f : Fin F, (c * A m f) * ((1 / c) * w f) = ∑ f : Fin F, A m f * w f :=
    fun m => Finset.sum_congr rfl fun f _ => by field_simp [hc]
  simp_rw [hprodB, hprodW]

end

end BioProblems.CollaborativeFilteringDrugResponse
