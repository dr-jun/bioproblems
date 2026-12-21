import BioProblems.Statements.StemRadioEquilibria
open BioProblems.Statements.StemRadioEquilibria

namespace BioProblems.Proofs.StemRadioEquilibria

/- PMC13230961, Eq. 1 and Table 2, equilibria E(1)–E(3), Eqs 4–11 · https://doi.org/10.1038/s41598-026-47796-w -/
theorem solution_free_counter : (1:ℝ)-(3/10)*0 ≠ 0 := by norm_num
theorem solution_free (a g m : ℝ) (h : 0<a) : g-a*m=0 ↔ m=g/a := by
  rw [eq_div_iff h.ne']
  constructor <;> intro h1 <;> nlinarith
theorem solution_reduction (S D e d p q : ℝ) (hS : 0<S) (he : 0<e) (hd : 0<d) :
    steady S D e d p q ↔ d*D=e*S ∧ 2*d*p+q=d := by
  unfold steady
  constructor
  · rintro ⟨a,b⟩
    have h : d*D=e*S := by linear_combination -a-b
    refine ⟨h, mul_left_cancel₀ (show e*S ≠ 0 by positivity) ?_⟩
    linear_combination d*a-q*h
  · rintro ⟨a,b⟩
    have h : (2*p-1)*e*S+q*D=0 := by
      apply mul_left_cancel₀ hd.ne'
      linear_combination q*a + e*S*b
    exact ⟨h,by linear_combination -h-a⟩
theorem solution_inactive_counter (S D e d q : ℝ) (hS : 0<S) (he : 0<e)
    (hd : 0<d) (hq : q ≠ d) : ¬steady S D e d 0 q := by
  rw [solution_reduction _ _ _ _ _ _ hS he hd]
  simp [hq]
theorem solution_active_counter (S D e d q : ℝ) (hS : 0<S) (he : 0<e)
    (hd : 0<d) (hq : 0<q) : ¬steady S D e d (1/2) q := by
  intro h
  linarith [((solution_reduction _ _ _ _ _ _ hS he hd).mp h).2]
theorem solution_threshold (a k u : ℝ) :
    2*u*a-(1+u*a)*(1+k*(1+a)/a) = (u*(1-k)*a^2-(1+k*(1+u))*a-k)/a ∨ a=0 := by
  by_cases h : a=0
  · exact Or.inr h
  · left; field_simp; ring
theorem solution_decreasing_unique (f : ℝ → ℝ) (h : StrictAnti f) {x y : ℝ}
    (hx : f x=0) (hy : f y=0) : x=y := h.injective (hx.trans hy.symm)

end BioProblems.Proofs.StemRadioEquilibria
