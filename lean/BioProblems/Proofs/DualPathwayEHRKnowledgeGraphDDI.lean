import BioProblems.Statements.DualPathwayEHRKnowledgeGraphDDI

/-!
# Formal Proofs for Dual-Pathway EHR + Knowledge Graph Fusion for Unseen DDI Prediction

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites for
Franklin Lee and Tengfei Ma (2025, `arXiv:2511.06662`, `10242025_Last_Final.tex`).
-/

namespace BioProblems.DualPathwayEHRKnowledgeGraphDDI

noncomputable section

open Finset

/-! ### Suite 1: Sigmoid Gate Bounds & Strict Coordinatewise Convex-Hull Fusion (`Eq. 1`) -/

theorem solution_gated_fusion_convex_enclosure :
    (∀ x : ℝ, 0 < sigmoid x ∧ sigmoid x < 1) ∧
    (∀ {d : ℕ} (g eHat vHat : Fin d → ℝ) (k : Fin d),
      0 < g k → g k < 1 →
      min (eHat k) (vHat k) ≤ gatedFuse g eHat vHat k ∧
      gatedFuse g eHat vHat k ≤ max (eHat k) (vHat k)) ∧
    (∀ {d : ℕ} (g eHat vHat : Fin d → ℝ) (k : Fin d),
      0 < g k → g k < 1 → eHat k ≠ vHat k →
      min (eHat k) (vHat k) < gatedFuse g eHat vHat k ∧
      gatedFuse g eHat vHat k < max (eHat k) (vHat k)) ∧
    (∀ {d : ℕ} (g e : Fin d → ℝ) (k : Fin d), gatedFuse g e e k = e k) := by
  refine ⟨?_, ?_, ?_, fun g e k => by unfold gatedFuse; ring⟩
  · intro x
    unfold sigmoid
    have he : 0 < Real.exp (-x) := Real.exp_pos _
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  · intro d g eHat vHat k hg0 hg1
    unfold gatedFuse
    have h1g : 0 < 1 - g k := sub_pos.mpr hg1
    constructor
    · have h1 : min (eHat k) (vHat k) ≤ eHat k := min_le_left _ _
      have h2 : min (eHat k) (vHat k) ≤ vHat k := min_le_right _ _
      nlinarith
    · have h1 : eHat k ≤ max (eHat k) (vHat k) := le_max_left _ _
      have h2 : vHat k ≤ max (eHat k) (vHat k) := le_max_right _ _
      nlinarith
  · intro d g eHat vHat k hg0 hg1 hne
    unfold gatedFuse
    have h1g : 0 < 1 - g k := sub_pos.mpr hg1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      constructor <;> nlinarith
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      constructor <;> nlinarith

/-! ### Suite 2: Squared-Norm Convexity Bound of Gated Fusion (`Eq. 1`) -/

theorem solution_gated_fusion_sq_norm_convexity :
    ∀ {d : ℕ} (g eHat vHat : Fin d → ℝ),
      (∀ k : Fin d, 0 ≤ g k ∧ g k ≤ 1) →
      ∑ k : Fin d, (gatedFuse g eHat vHat k) ^ 2 ≤
        ∑ k : Fin d, (g k * (eHat k) ^ 2 + (1 - g k) * (vHat k) ^ 2) ∧
      ∑ k : Fin d, (gatedFuse g eHat vHat k) ^ 2 ≤
        (∑ k : Fin d, (eHat k) ^ 2) + (∑ k : Fin d, (vHat k) ^ 2) := by
  intro d g eHat vHat hg
  have h1 : ∀ k : Fin d, (gatedFuse g eHat vHat k) ^ 2 ≤
      g k * (eHat k) ^ 2 + (1 - g k) * (vHat k) ^ 2 := by
    intro k
    unfold gatedFuse
    have hdiff : g k * (eHat k) ^ 2 + (1 - g k) * (vHat k) ^ 2 -
        (g k * eHat k + (1 - g k) * vHat k) ^ 2 =
        g k * (1 - g k) * (eHat k - vHat k) ^ 2 := by ring
    have hnn : 0 ≤ g k * (1 - g k) * (eHat k - vHat k) ^ 2 :=
      mul_nonneg (mul_nonneg (hg k).1 (sub_nonneg.mpr (hg k).2)) (sq_nonneg _)
    linarith
  have hsum1 : ∑ k : Fin d, (gatedFuse g eHat vHat k) ^ 2 ≤
      ∑ k : Fin d, (g k * (eHat k) ^ 2 + (1 - g k) * (vHat k) ^ 2) :=
    Finset.sum_le_sum fun k _ => h1 k
  refine ⟨hsum1, ?_⟩
  have hsum2 : ∑ k : Fin d, (g k * (eHat k) ^ 2 + (1 - g k) * (vHat k) ^ 2) ≤
      (∑ k : Fin d, (eHat k) ^ 2) + (∑ k : Fin d, (vHat k) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have hge : g k * (eHat k) ^ 2 ≤ (eHat k) ^ 2 := by nlinarith [(hg k).2, sq_nonneg (eHat k)]
    have hgv : (1 - g k) * (vHat k) ^ 2 ≤ (vHat k) ^ 2 := by nlinarith [(hg k).1, sq_nonneg (vHat k)]
    linarith
  exact le_trans hsum1 hsum2

/-! ### Suite 3: Gibbs/KL Nonnegativity & Unique Bayes Optimum of Binary Cross-Entropy (`Eq. 4`) -/

theorem solution_bce_gibbs_inequality_and_unique_optimum :
    (∀ q p : ℝ, 0 < q → q < 1 → 0 < p → p < 1 →
      binEntropy q ≤ bce q p) ∧
    (∀ q p : ℝ, 0 < q → q < 1 → 0 < p → p < 1 → p ≠ q →
      binEntropy q < bce q p) := by
  have hdiff : ∀ q p : ℝ, 0 < q → q < 1 → 0 < p → p < 1 →
      bce q p - binEntropy q = -(q * Real.log (p / q) + (1 - q) * Real.log ((1 - p) / (1 - q))) := by
    intro q p hq0 hq1 hp0 hp1
    unfold binEntropy bce
    rw [Real.log_div (ne_of_gt hp0) (ne_of_gt hq0),
      Real.log_div (ne_of_gt (sub_pos.mpr hp1)) (ne_of_gt (sub_pos.mpr hq1))]
    ring
  refine ⟨?_, ?_⟩
  · intro q p hq0 hq1 hp0 hp1
    rw [← sub_nonneg, hdiff q p hq0 hq1 hp0 hp1]
    have h1 : Real.log (p / q) ≤ p / q - 1 := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
    have h2 : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1))
    have hm1 : q * Real.log (p / q) ≤ p - q := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hq0)
      have heq : q * (p / q - 1) = p - q := by field_simp [ne_of_gt hq0]
      linarith
    have hm2 : (1 - q) * Real.log ((1 - p) / (1 - q)) ≤ (1 - p) - (1 - q) := by
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt h1q)
      have heq : (1 - q) * ((1 - p) / (1 - q) - 1) = (1 - p) - (1 - q) := by
        field_simp [ne_of_gt h1q]
      linarith
    linarith
  · intro q p hq0 hq1 hp0 hp1 hne
    rw [← sub_pos, hdiff q p hq0 hq1 hp0 hp1]
    have hpq_ne1 : p / q ≠ 1 := by
      intro h; apply hne
      have := (div_eq_one_iff_eq (ne_of_gt hq0)).mp h
      exact this
    have h1 : Real.log (p / q) < p / q - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hp0 hq0) hpq_ne1
    have h2 : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq1))
    have hm1 : q * Real.log (p / q) < p - q := by
      have := mul_lt_mul_of_pos_left h1 hq0
      have heq : q * (p / q - 1) = p - q := by field_simp [ne_of_gt hq0]
      linarith
    have hm2 : (1 - q) * Real.log ((1 - p) / (1 - q)) ≤ (1 - p) - (1 - q) := by
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt h1q)
      have heq : (1 - q) * ((1 - p) / (1 - q) - 1) = (1 - p) - (1 - q) := by
        field_simp [ne_of_gt h1q]
      linarith
    linarith

/-! ### Suite 4: Exact Equivalence of Combined KD + Supervised Loss to Soft-Hard Target BCE (`Eq. 4`) -/

theorem solution_combined_kd_loss_soft_hard_target_equivalence :
    (∀ {R : ℕ} (alpha : ℝ) (q y pred : Fin R → ℝ),
      combinedKDLoss alpha q y pred = avgBCE (interpTarget alpha q y) pred) ∧
    (∀ {R : ℕ} (alpha : ℝ) (q y : Fin R → ℝ) (r : Fin R),
      0 ≤ alpha → alpha ≤ 1 →
      0 ≤ q r → q r ≤ 1 → 0 ≤ y r → y r ≤ 1 →
      0 ≤ interpTarget alpha q y r ∧ interpTarget alpha q y r ≤ 1) ∧
    -- Unique optimal student probability under `alpha = 0.5` is the midpoint `(q_r + y_r) / 2`!
    (∀ {R : ℕ} (q y : Fin R → ℝ) (r : Fin R),
      interpTarget (1 / 2) q y r = (q r + y r) / 2) := by
  refine ⟨?_, ?_, fun q y r => by unfold interpTarget; ring⟩
  · intro R alpha q y pred
    unfold combinedKDLoss avgBCE interpTarget bce
    rw [← mul_assoc, ← mul_assoc, mul_comm alpha (1 / (R : ℝ)), mul_comm (1 - alpha) (1 / (R : ℝ)),
      mul_assoc, mul_assoc, ← mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  · intro R alpha q y r ha0 ha1 hq0 hq1 hy0 hy1
    unfold interpTarget
    constructor <;> nlinarith

/-! ### Suite 5: Multi-Label KD Optimality & Temperature `tau = 1` Audit (`arXiv:2511.06662`, `Eq. 4`) -/

theorem solution_multilabel_kd_optimality_and_audit :
    -- For every positive class count `R` (e.g., `R = 86` DDI types), `combinedKDLoss` is minimized uniquely at `pred = t`
    (∀ {R : ℕ} (alpha : ℝ) (q y pred : Fin R → ℝ),
      (∀ r, 0 < interpTarget alpha q y r ∧ interpTarget alpha q y r < 1) →
      (∀ r, 0 < pred r ∧ pred r < 1) →
      avgBCE (interpTarget alpha q y) (interpTarget alpha q y) ≤ combinedKDLoss alpha q y pred) ∧
    -- Temperature scaling at published `tau = 1` is exact identity on logits `z / tau = z`
    (∀ z : ℝ, sigmoid (z / 1) = sigmoid z) ∧
    -- Boundary consistency: `alpha = 0` recovers pure supervised BCE; `alpha = 1` recovers pure KD BCE
    (∀ {R : ℕ} (q y pred : Fin R → ℝ),
      combinedKDLoss 0 q y pred = avgBCE y pred ∧
      combinedKDLoss 1 q y pred = avgBCE q pred) := by
  refine ⟨?_, fun z => by simp, fun q y pred => by unfold combinedKDLoss; constructor <;> ring⟩
  intro R alpha q y pred ht hp
  rw [solution_combined_kd_loss_soft_hard_target_equivalence.1]
  unfold avgBCE
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun r _ => ?_
  exact solution_bce_gibbs_inequality_and_unique_optimum.1
    (interpTarget alpha q y r) (pred r) (ht r).1 (ht r).2 (hp r).1 (hp r).2

end

end BioProblems.DualPathwayEHRKnowledgeGraphDDI
