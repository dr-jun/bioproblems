import BioProblems.Statements.TumorClockAmbiguity
open BioProblems.Statements.TumorClockAmbiguity

namespace BioProblems.Proofs.TumorClockAmbiguity

/- PMC6969520 · Main text and Methods, 1+sᵢ=mᵢ/(aᵢ d_T μ), driver types · https://pmc.ncbi.nlm.nih.gov/articles/PMC6969520/ -/
theorem solution_dilution (a d m s t : ℝ) (ha : 0<a) (hd : 0 < d) (hm : 0 < m) :
    count a d m s t / (a*d*m)-1=s*(a-t)/a := by
  unfold count
  field_simp
  ring
theorem solution_bounds (a s t : ℝ) (ha : 0<a) (hs : 0 ≤ s) (ht : 0≤t) (h : t≤a) :
    0 ≤ s*(a-t)/a ∧ s*(a-t)/a ≤ s := by
  exact ⟨div_nonneg (mul_nonneg hs (sub_nonneg.mpr h)) ha.le,
    (div_le_iff₀ ha).mpr (by nlinarith)⟩
theorem solution_fiber (a s y : ℝ) (ha : 0<a) (hy : 0<y) :
    (∃ t ∈ Set.Icc (0:ℝ) a, s*(a-t)/a=y) ↔ y ≤ s := by
  constructor
  · rintro ⟨t,⟨ht,h⟩,hh⟩
    rw [div_eq_iff ha.ne'] at hh
    have hs : 0 ≤ s := by
      by_contra! hneg
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr h),mul_pos hy ha]
    exact le_of_mul_le_mul_right (by nlinarith [mul_nonneg hs ht] : y*a ≤ s*a) ha
  · intro h
    have hs := hy.trans_le h
    refine ⟨a-a*y/s,⟨sub_nonneg.mpr ((div_le_iff₀ hs).mpr (by nlinarith)),
      sub_le_self _ (by positivity)⟩,?_⟩
    field_simp
    ring
theorem solution_reversal (r m d x y : ℝ) : r*x+m*d*y = m*d*y+r*x := by ring

end BioProblems.Proofs.TumorClockAmbiguity
