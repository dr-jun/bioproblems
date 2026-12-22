import BioProblems.Statements.TumorProfileMatching

noncomputable section
namespace BioProblems.Proofs.TumorProfileMatching
open BioProblems.Statements.TumorProfileMatching

theorem solution_axes (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (1+shape x y)/(1-shape x y) = x/y := by
  have h : 0 < x+y := by positivity
  have h₁ : 0 < 1-shape x y := by
    unfold shape
    rw [sub_pos, div_lt_iff₀ h]
    linarith
  rw [div_eq_div_iff h₁.ne' hy.ne']
  unfold shape
  field_simp
  ring
theorem solution_scale (r v u g s a c : ℝ) (hr : 0 < r) :
    (r*v)*u/(r*g)=v*u/g ∧ (r*s)/(r*v*a)=s/(v*a) ∧ r*c/(r*v)=c/v := by
  rw [mul_assoc r v u, mul_assoc r v a]
  simp only [mul_div_mul_left _ _ hr.ne', and_self]
theorem solution_directed {ι : Type} (R S : Set ι)
    (h : R ⊆ S) (h' : ¬ S ⊆ R) : R ≠ S ∧ R ⊆ S := by
  exact ⟨fun e => h' (Set.Subset.refl S |>.trans (by rw [e])), h⟩
theorem solution_symmetry (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    max x y = 0 ↔ x=0 ∧ y=0 := by
  constructor
  · intro h
    exact ⟨le_antisymm ((le_max_left x y).trans h.le) hx,
      le_antisymm ((le_max_right x y).trans h.le) hy⟩
  · rintro ⟨rfl,rfl⟩
    simp

end BioProblems.Proofs.TumorProfileMatching
