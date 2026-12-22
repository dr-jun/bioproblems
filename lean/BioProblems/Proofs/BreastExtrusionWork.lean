import BioProblems.Statements.BreastExtrusionWork

noncomputable section
namespace BioProblems.Proofs.BreastExtrusionWork
open BioProblems.Statements.BreastExtrusionWork

theorem solution_criterion (a b c d k l : ℝ) :
    work a b c k > work b a d l ↔ k-l<3*(a-b)+2*(c-d) := by
  unfold work; constructor <;> intro h <;> linarith

theorem solution_tie (a b c d k l : ℝ) :
    work a b c k = work b a d l ↔ k-l=3*(a-b)+2*(c-d) := by
  unfold work; constructor <;> intro h <;> linarith

theorem solution_counter :
    work 1 2 2 1 < work 2 1 1 1 ∧ work 1 1 2 3=work 1 1 1 1 := by norm_num [work]

theorem solution_common (x y w : ℝ) : (x+w<y+w ↔ x<y) := by simp

theorem solution_shape (A : ℝ) :
    A*(1+Real.sqrt 17)-14*A/3 + (4*A-A*(1+Real.sqrt 17)) = -2*A/3 := by ring

theorem solution_total (a b c k v : ℝ) :
    (b-a)*(-v)-c*(-(8*v/3)/2)+k*(-2*v/3)=v*work a b c k := by unfold work; ring

end BioProblems.Proofs.BreastExtrusionWork
