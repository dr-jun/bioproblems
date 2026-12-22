import BioProblems.Statements.ProtonPhaseEnvelope

noncomputable section
namespace BioProblems.Proofs.ProtonPhaseEnvelope
open BioProblems.Statements.ProtonPhaseEnvelope

theorem solution_edges (x y : ℝ) : dv x x y=0 ∧ dv x y x=0 := by simp [dv]

theorem solution_nonconvex :
    loss ((1+3)/2) 3 > (loss 1 3+loss 3 3)/2 ∧
    loss (((1+3)/2)^2) 9 > (loss (1^2) 9+loss (3^2) 9)/2 := by
  norm_num [loss,dv,max_def]

theorem solution_robust_bound (a b c d : ℝ) :
    max (a+c) (b+d) ≤ max a b + max c d :=
  max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem solution_strict :
    max ((0:ℝ)+2) (2+0) < max (0:ℝ) 2 + max 2 0 := by norm_num [max_def]

theorem solution_squares (z : ℝ) :
    (∃ x : ℝ, x^2=z) ↔ 0≤z := by
  constructor
  · rintro ⟨x,rfl⟩; exact sq_nonneg _
  · intro h; exact ⟨Real.sqrt z,Real.sq_sqrt h⟩

theorem solution_attainment {ι α : Type} [Fintype ι] [Nonempty ι] (f : α → ℝ)
    (g : ι → α → ℝ) (w : ι → α) (h₁ : ∀ i x, f x ≤ g i x)
    (h₂ : ∀ x, ∃ i, g i x=f x) (h₃ : ∀ i x, g i (w i) ≤ g i x) :
    ∃ a : α, ∀ x, f a ≤ f x := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => g i (w i)) Finset.univ_nonempty
  refine ⟨w i,?_⟩
  intro x
  obtain ⟨j,hj⟩ := h₂ x
  exact (h₁ i (w i)).trans ((hi j (Finset.mem_univ j)).trans ((h₃ j x).trans_eq hj))

end BioProblems.Proofs.ProtonPhaseEnvelope
