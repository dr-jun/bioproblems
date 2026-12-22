import BioProblems.Statements.TumorReceptorFeasibility
open BioProblems.Statements.TumorReceptorFeasibility

namespace BioProblems.Proofs.TumorReceptorFeasibility

/- PMC10628546 · Microenvironment Eqs. (7)–(9), Neumann boundary and receptor binding · https://pmc.ncbi.nlm.nih.gov/articles/PMC10628546/ -/
theorem solution_positive (a b p g t u : ℝ) (ha : 0 ≤ a) (ht : 0 < t) :
    (∀ d w, 0 ≤ d → 0 ≤ w → 0 ≤ advanceDrug a b p g t d w u) ↔
    t*(4*a+p+g) ≤ 1 ∧ u ≤ p*b := by
  have hs : 0 ≤ t*a := by positivity
  unfold advanceDrug
  constructor
  · intro h
    have h0 := h 0 0 le_rfl le_rfl
    simp only [mul_zero,zero_add] at h0
    have h1 := nonneg_of_mul_nonneg_right h0 ht
    refine ⟨?_,by linarith⟩
    by_contra! hc
    have hg : 0 < t*(4*a+p+g)-1 := by linarith
    let z := (1+t*(p*b-u))/(t*(4*a+p+g)-1)
    have he : (t*(4*a+p+g)-1)*z=1+t*(p*b-u) := by unfold z; field_simp
    have hz : 0 ≤ z := by unfold z; positivity
    linarith [h z 0 hz le_rfl]
  · rintro ⟨hc,hd⟩ d w hx hw
    have h1 : 0 ≤ 1-t*(4*a+p+g) := by linarith
    have h2 : 0 ≤ p*b-u := by linarith
    positivity
theorem solution_binding (d k f : ℝ) (hd : 0 ≤ d) (hk : 0 < k) (hf : f < 1) :
    f ≤ d/(k+d) ↔ f*k/(1-f) ≤ d := by
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith
theorem solution_floor (z : ℝ) : 0 ≤ max 0 z ∧ (0 ≤ z → max 0 z = z) :=
  ⟨le_max_left _ _,fun h => max_eq_right h⟩

end BioProblems.Proofs.TumorReceptorFeasibility
