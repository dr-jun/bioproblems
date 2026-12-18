import BioProblems.Statements.MusclePseudotimeCut

open BioProblems.Statements.MusclePseudotimeCut

namespace BioProblems.Proofs.MusclePseudotimeCut

noncomputable section

/- PMC7225128 · 10.1242/dev.183855
   Change in pseudotime analysis (DEV183855UM1) and Results on lineage regression, Fig. 7A. -/
theorem solution_counterexample : methodsCut (change 3 4) 2 ∧
    ¬ resultCut (change 3 4) 2 ∧ 0 < change 3 4 := by
  norm_num [methodsCut, resultCut, change]

theorem solution_disagreement (d σ : ℝ) :
    methodsCut d σ ∧ ¬ resultCut d σ ↔ -(σ/2) ≤ d ∧ d < σ := by
  simp only [methodsCut, resultCut, not_lt, and_comm]

theorem solution_direction (p q σ : ℝ) (hs : 0 ≤ σ) (h : resultCut (change p q) σ) :
    q < p ∧ methodsCut (change p q) σ := by
  unfold resultCut change at h
  unfold methodsCut change
  constructor <;> linarith

theorem solution_affine_invariance (p q a b σ : ℝ) (ha : 0 < a) :
    resultCut (change (a*p+b) (a*q+b)) (a*σ) ↔ resultCut (change p q) σ := by
  unfold resultCut change
  rw [show a*q+b-(a*p+b) = a*(q-p) by ring, show -(a*σ/2) = a*(-(σ/2)) by ring,
    mul_lt_mul_iff_right₀ ha]

/-- Worst-case classification under independent bounded perturbations to both
coordinates and to the standard deviation. The strict endpoint matters. -/
theorem solution_robust_iff (p q σ ε δ : ℝ) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    (∀ x y s : ℝ, |x-p| ≤ ε → |y-q| ≤ ε → |s-σ| ≤ δ →
      resultCut (change x y) s) ↔ q-p + 2*ε + δ/2 < -(σ/2) := by
  unfold resultCut change
  constructor
  · intro h
    have ht := h (p-ε) (q+ε) (σ+δ) (by rw [abs_le]; constructor <;> linarith)
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    linarith
  · intro h x y s hx hy hs
    linarith [(abs_le.mp hx).1, (abs_le.mp hy).2, (abs_le.mp hs).2]

theorem solution_count_gap {ι : Type} (u : Finset ι) (d : ι → ℝ) (σ : ℝ)
    (i : ι) (hi : i ∈ u) (ha : -(σ/2) ≤ d i) (hb : d i < σ) :
    (u.filter fun j => d j < -(σ/2)).card < (u.filter fun j => d j < σ).card := by
  apply Finset.card_lt_card
  constructor
  · intro j hj
    obtain ⟨hj, h⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj, by linarith⟩
  · intro h
    exact (not_lt.mpr ha) (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hi,hb⟩))).2

end

end BioProblems.Proofs.MusclePseudotimeCut
