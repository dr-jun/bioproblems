import BioProblems.Statements.ReprogrammingPassage

noncomputable section
namespace BioProblems.Proofs.ReprogrammingPassage
open BioProblems.Statements.ReprogrammingPassage

theorem solution_absorption (x y z w : ℝ) (h : success x y z w) :
    x=31/128928 ∧ y=341/128928 ∧ z=4030/128928 ∧ w=9240/128928 := by
  obtain ⟨a,b,c,d⟩ := h
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩
theorem solution_first_step (x y z w : ℝ) (h : success x y z w) :
    0 < x ∧ x < y ∧ y < z ∧ z < 1 ∧ 0 < w ∧ w < 1 := by
  obtain ⟨a,b,c,d⟩ := solution_absorption _ _ _ _ h
  rw [a,b,c,d]
  norm_num
theorem solution_weighted_time (p q r a b : ℝ) (h : p=q+r) :
    2*r+(a+2*q)+b=a+b+2*p := by linarith
theorem solution_time_uniqueness (x y z w X Y Z W a b c d : ℝ)
    (h₁ : 11*x-y=a) (h₂ : 12*y-2*x-z=b) (h₃ : 69*z-20*x-2*y-16*w=c)
    (h₄ : 15*w-8*x-4*y-2*z=d)
    (k₁ : 11*X-Y=a) (k₂ : 12*Y-2*X-Z=b) (k₃ : 69*Z-20*X-2*Y-16*W=c)
    (k₄ : 15*W-8*X-4*Y-2*Z=d) : x=X ∧ y=Y ∧ z=Z ∧ w=W := by
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end BioProblems.Proofs.ReprogrammingPassage
