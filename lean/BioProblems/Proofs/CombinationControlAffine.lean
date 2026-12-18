import BioProblems.Statements.CombinationControlAffine

open BioProblems.Statements.CombinationControlAffine

namespace BioProblems.Proofs.CombinationControlAffine

noncomputable section

theorem solution_affine : TargetAffine := by
  intro d _ u v w z t
  unfold H su sv
  constructor <;> ring

private theorem scalar (s u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (∀ w ∈ Set.Icc (0:ℝ) 1, s*u ≤ s*w) ↔ selects s u := by
  constructor
  · intro h
    constructor
    · intro hs
      exact le_antisymm ((mul_le_mul_iff_right₀ hs).mp (h 0 (by simp))) hu.1
    · intro hs
      exact le_antisymm hu.2 (by nlinarith [h 1 (by simp), hu.2])
  · rintro ⟨h₁,h₂⟩ w hw
    rcases lt_trichotomy 0 s with hp | h | hn
    · rw [h₁ hp]
      exact mul_le_mul_of_nonneg_left hw.1 hp.le
    · simp [← h]
    · rw [h₂ hn]
      exact mul_le_mul_of_nonpos_left hw.2 hn.le

theorem solution_minimum : TargetMinimum := by
  intro d hc u v hu hv
  have h (s t : ℝ) := (solution_affine d hc s t 0 0 0).1
  rw [← scalar _ u hu, ← scalar _ v hv]
  constructor
  · intro hm
    constructor
    · intro w hw
      have a := hm w hw v hv
      rw [h u v, h w v] at a
      linarith
    · intro z hz
      have a := hm u hu z hz
      rw [h u v, h u z] at a
      linarith
  · rintro ⟨h₁,h₂⟩ w hw z hz
    rw [h u v, h w z]
    linarith [h₁ w hw, h₂ z hz]

theorem solution_flat : ∀ u v : ℝ, H sample u v = H sample 0 0 := by
  intro u v
  rw [(solution_affine sample nonvacuous.1 u v 0 0 0).1, nonvacuous.2.1,
      nonvacuous.2.2.1]
  ring

end

end BioProblems.Proofs.CombinationControlAffine
