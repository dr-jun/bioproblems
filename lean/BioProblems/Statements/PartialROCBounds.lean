import Mathlib

/-!
# BioProblems Statement: Clinical Partial ROC Area (pAUC) Exact Sandwich Bounds
Problem ID: `clinical-partial-roc-efficiency`
Source: arXiv:2104.09401 (2021)
License: MIT
-/

namespace BioProblems.Statements.PartialROCBounds

/-- A proper clinical ROC curve `r : ℝ → ℝ` on `[0, 1]` is continuous on `[0, 1]` and
dominates the chance diagonal while remaining bounded by `1`: `t ≤ r t ≤ 1`. -/
def IsProperROC (r : ℝ → ℝ) : Prop :=
  ContinuousOn r (Set.Icc (0 : ℝ) 1) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ r t ∧ r t ≤ 1

/-- Partial area under the ROC curve over false-positive window `[0, t₀]`. -/
noncomputable def pAUC (r : ℝ → ℝ) (t₀ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..t₀, r t

/-- Non-vacuity witness: the smooth concave diagnostic curve `r(t) = 2 t - t²` is a proper
ROC curve on `[0, 1]` with strictly positive partial AUC at `t₀ = 1/2`. -/
theorem nonvacuous :
    ∃ r : ℝ → ℝ, IsProperROC r ∧ pAUC r ((1 : ℝ) / 2) = (5 : ℝ) / 24 := by
  refine ⟨fun t => 2 * t - t ^ 2, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · fun_prop
    · intro t ⟨ht0, ht1⟩
      constructor <;> nlinarith
  · unfold pAUC
    have hsub :
        (∫ t in (0 : ℝ)..((1 : ℝ) / 2), (2 * t - t ^ 2)) =
        (∫ t in (0 : ℝ)..((1 : ℝ) / 2), (2 * t)) -
        (∫ t in (0 : ℝ)..((1 : ℝ) / 2), t ^ 2) := by
      apply intervalIntegral.integral_sub
      · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
      · exact (continuous_id.pow 2).intervalIntegrable _ _
    rw [hsub, intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num

/-- Target H1: For every proper clinical ROC curve `r` and specificity cutoff `t₀ ∈ [0, 1]`:
1. Exact sandwich inequality `t₀² / 2 ≤ pAUC r t₀ ≤ t₀`;
2. Monotonicity in the false-positive cutoff: `0 ≤ t₁ ≤ t₂ ≤ 1 → pAUC r t₁ ≤ pAUC r t₂`. -/
def TargetH1 : Prop :=
  ∀ (r : ℝ → ℝ),
    IsProperROC r →
    (∀ t₀ ∈ Set.Icc (0 : ℝ) 1, t₀ ^ 2 / 2 ≤ pAUC r t₀ ∧ pAUC r t₀ ≤ t₀) ∧
    (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 → pAUC r t₁ ≤ pAUC r t₂)

end BioProblems.Statements.PartialROCBounds
