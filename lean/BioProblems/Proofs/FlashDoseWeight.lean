import BioProblems.Statements.FlashDoseWeight

open BioProblems.Statements.FlashDoseWeight

namespace BioProblems.Proofs.FlashDoseWeight

noncomputable section

/- PMC9305944 · 10.1002/mp.15459
   Triggering FLASH, displays 0001–0003, Parameters and Fig. 6a. -/
theorem solution_window (d t D R : ℝ) (ht : 0 < t) :
    triggered d t D R ↔ max D (R*t) ≤ d := by
  rw [triggered, le_div_iff₀ ht, max_le_iff, and_comm]

theorem solution_counterexample :
    1 - displayed (67/100) 1 0 / (1+0) = 67/100 ∧
    reduction (67/100) 1 0 = 33/100 := by
  norm_num [reduction, displayed, weighted]

theorem solution_agreement (f x y : ℝ) :
    displayed f x y = weighted f x y ↔ f = 1/2 ∨ x = 0 := by
  unfold displayed weighted
  rw [← sub_eq_zero, show y+(1-f)*x-(y+f*x) = (1-2*f)*x by ring, mul_eq_zero]
  constructor
  · rintro (h|h)
    · left; linarith
    · exact Or.inr h
  · rintro (h|h)
    · left; linarith
    · exact Or.inr h

theorem solution_sum {ι : Type} (s : Finset ι) (x y : ι → ℝ) (f : ℝ) :
    (∑ i ∈ s, weighted f (x i) (y i)) = weighted f (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  simp only [weighted, Finset.sum_add_distrib, Finset.mul_sum]

theorem solution_fraction (f x y : ℝ) (h : 0 < x+y) :
    reduction f x y = (1-f)*x/(x+y) := by
  unfold reduction weighted
  field_simp
  ring

theorem solution_bound (f x y : ℝ) (hf : f < 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x+y) : 0 ≤ reduction f x y ∧ reduction f x y ≤ 1-f ∧
    (reduction f x y = 1-f ↔ y = 0) := by
  rw [solution_fraction f x y h]
  have hp := sub_pos.mpr hf
  refine ⟨by positivity, (div_le_iff₀ h).mpr ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  · rw [div_eq_iff h.ne', mul_right_inj' hp.ne']
    constructor <;> intro hh <;> linarith

theorem solution_reference (f x y ref : ℝ) (hr : 0 < ref) :
    0 < 1-weighted f x y/ref ↔ x+y-ref < (1-f)*x := by
  rw [sub_pos, div_lt_iff₀ hr]
  unfold weighted
  constructor <;> intro h <;> linarith

end

end BioProblems.Proofs.FlashDoseWeight
