import BioProblems.Statements.PartialROCBounds

/-!
# BioProblems Proof: Clinical Partial ROC Area (pAUC) Exact Sandwich Bounds (H1)
Problem ID: `clinical-partial-roc-efficiency`
Tier: L1-lean (0 sorry, standard axioms only)
-/

namespace BioProblems.Proofs.PartialROCBounds

open BioProblems.Statements.PartialROCBounds

theorem solution_H1 : TargetH1 := by
  intro r ⟨hcont, hbounds⟩
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable r MeasureTheory.volume a b := by
    intro a b ha hab hb
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hcont.mono (fun x ⟨hx1, hx2⟩ => ⟨by linarith, by linarith⟩)
  constructor
  · intro t₀ ⟨ht0, ht1⟩
    unfold pAUC
    have hr_int := hint 0 t₀ le_rfl ht0 ht1
    have hid_int : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume 0 t₀ :=
      continuous_id.intervalIntegrable 0 t₀
    have h1_int : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 t₀ :=
      continuous_const.intervalIntegrable 0 t₀
    constructor
    · have hle : (∫ t in (0 : ℝ)..t₀, t) ≤ ∫ t in (0 : ℝ)..t₀, r t :=
        intervalIntegral.integral_mono_on ht0 hid_int hr_int
          (fun t ⟨h0, h1⟩ => (hbounds t ⟨h0, by linarith⟩).1)
      rw [integral_id] at hle
      linarith
    · have hle : (∫ t in (0 : ℝ)..t₀, r t) ≤ ∫ t in (0 : ℝ)..t₀, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht0 hr_int h1_int
          (fun t ⟨h0, h1⟩ => (hbounds t ⟨h0, by linarith⟩).2)
      rw [intervalIntegral.integral_const] at hle
      simpa using hle
  · intro t₁ t₂ h0 h12 h21
    unfold pAUC
    have hsplit :
        (∫ t in (0 : ℝ)..t₁, r t) + (∫ t in t₁..t₂, r t) = ∫ t in (0 : ℝ)..t₂, r t :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint 0 t₁ le_rfl h0 (by linarith)) (hint t₁ t₂ h0 h12 h21)
    have hnonneg : 0 ≤ ∫ t in t₁..t₂, r t := by
      apply intervalIntegral.integral_nonneg h12
      intro t ⟨ht1, ht2⟩
      have hdom : t ≤ r t := (hbounds t ⟨by linarith, by linarith⟩).1
      linarith
    linarith

end BioProblems.Proofs.PartialROCBounds
