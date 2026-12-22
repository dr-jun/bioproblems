import BioProblems.Statements.RenalLactateExchange

noncomputable section
namespace BioProblems.Proofs.RenalLactateExchange
open BioProblems.Statements.RenalLactateExchange

theorem solution_budget (u f a b e j v w p i x : ℝ) :
    let z := losses u f a b e j v w p i x
    z.1+z.2.1+z.2.2 = -(u+f)*p-v*i-w*x := by simp only [losses]; ring

theorem solution_alias (u f a b e j v w p i x d : ℝ) :
    losses (u+d) (f-d) a b e j v w p i x = losses u f a b e j v w p i x := by
  simp only [losses,Prod.mk.injEq]; refine ⟨?_,trivial⟩; ring

theorem solution_hidden_exchange (u f a e j w p i x : ℝ) :
    let z := losses u f a 0 e j w w p i x
    z.2.1+z.2.2 = a*p-w*(i+x) := by simp only [losses]; ring

theorem solution_resolved_unique {i x k y e j E J : ℝ}
    (hd : i*y-k*x ≠ 0) (h : e*i-j*x=E*i-J*x) (l : e*k-j*y=E*k-J*y) :
    e=E ∧ j=J := by
  constructor
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (e-E)*(i*y-k*x)=0 by linear_combination y*h-x*l)).resolve_right hd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (j-J)*(i*y-k*x)=0 by linear_combination k*h-i*l)).resolve_right hd

theorem solution_flow_counter : -((1:ℝ)-2)*1>0 ∧ (losses 1 2 0 0 0 0 1 1 1 0 0).1<0 := by
  norm_num [losses]

theorem solution_correct_loss (u f p : ℝ) :
    (losses u f 0 0 0 0 0 0 p 0 0).1 = -(u+f)*p := by simp [losses]

end BioProblems.Proofs.RenalLactateExchange
