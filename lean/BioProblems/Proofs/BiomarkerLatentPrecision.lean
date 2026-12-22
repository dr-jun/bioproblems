import BioProblems.Statements.BiomarkerLatentPrecision
open BioProblems.Statements.BiomarkerLatentPrecision

namespace BioProblems.Proofs.BiomarkerLatentPrecision

/- PMC3788617 · Bayesian logistic regression FD3–FD9, allocation (2)–(3), profile (4)–(5), stopping rules · https://pmc.ncbi.nlm.nih.gov/articles/PMC3788617/ -/
theorem solution_posterior {a w x z b : ℝ} (ha : 0 < a) (hw : 0 ≤ w) :
    let A := a+w*x^2
    let h := b+w*x*z
    0 < A ∧ A*(1/A)=1 ∧ ∀ t, energy A h (h/A) ≤ energy A h t ∧
    (energy A h (h/A) = energy A h t ↔ t=h/A) := by
  intro A h
  have hp : 0 < A := add_pos_of_pos_of_nonneg ha (mul_nonneg hw (sq_nonneg x))
  refine ⟨hp, by field_simp, ?_⟩
  intro t
  have e : energy A h t - energy A h (h/A) = A*(t-h/A)^2 := by
    unfold energy
    field_simp
    ring
  refine ⟨by linarith [mul_nonneg hp.le (sq_nonneg (t-h/A))], ?_⟩
  rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, e, mul_eq_zero, or_iff_right hp.ne',
      sq_eq_zero_iff, sub_eq_zero]

theorem solution_printed_error :
    (2:ℝ)*(2*1) ≠ 1 ∧ (2:ℝ)*2 ≠ 1 ∧ (2:ℝ)*(1/2)=1 := by norm_num

theorem solution_tied_event {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (p+q+r=0 ↔ p=0 ∧ q=0 ∧ r=0) := by
  constructor
  · intro h
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    ring

theorem solution_normalization {ι : Type} [Fintype ι] (w : ι → ℝ)
    (h : 0 < ∑ i, w i) : ∑ i, w i / (∑ j, w j) = 1 := by
  rw [← Finset.sum_div, div_self h.ne']

theorem solution_stop_unique {p q d : ℝ} (hs : p+q ≤ 1) (hd : 1/2 ≤ d)
    (h : d < p) : q < d := by linarith

end BioProblems.Proofs.BiomarkerLatentPrecision
