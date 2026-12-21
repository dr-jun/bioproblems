import BioProblems.Statements.RadialTopologyAmbiguity
open BioProblems.Statements.RadialTopologyAmbiguity

namespace BioProblems.Proofs.RadialTopologyAmbiguity

/- Vietoris–Rips and radial filtrations, zigzag persistence and persistence vineyards, classification experiments
   https://arxiv.org/src/2308.05294 -/

theorem solution_reflect (x y u v : ℝ) :
    norm2 x (-y)=norm2 x y ∧ sqD x (-y) u (-v)=sqD x y u v := by
  unfold sqD norm2
  constructor <;> ring

theorem solution_filtration (x y u v r w : ℝ) :
    (sqD x (-y) u (-v) ≤ r ∧ norm2 x (-y) ≥ w) ↔
      (sqD x y u v ≤ r ∧ norm2 x y ≥ w) := by
  rw [(solution_reflect x y u v).1,(solution_reflect x y u v).2]

theorem solution_intersection_rank (a b : ℝ) :
    (a-b=0 ↔ a=b) ∧ (a+(-a)=0) := by
  exact ⟨sub_eq_zero,add_neg_cancel a⟩

theorem solution_contact :
    sqD 3 4 4 3=2 ∧ sqD 3 4 (-4) (-3)=98 ∧
    sqD 3 4 4 (-3)=50 ∧ sqD 3 4 (-4) 3=50 := by norm_num [sqD,norm2]

theorem solution_no_reconstruction :
    ¬ ∃ f : ℝ → ℝ, ∀ x y : ℝ, f (norm2 x y)=sqD 3 4 x y := by
  rintro ⟨f,h⟩
  have a := h 4 3
  have b := h 4 (-3)
  norm_num [norm2,sqD] at a b
  linarith

end BioProblems.Proofs.RadialTopologyAmbiguity
