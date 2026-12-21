import BioProblems.Statements.BystanderDelayKernel
open BioProblems.Statements.BystanderDelayKernel

namespace BioProblems.Proofs.BystanderDelayKernel

/- Methods Eq. 1–9, direct and bystander effects, Results and discussion
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8560015.1/PMC8560015.1.xml -/

theorem solution_two_separate (x y u v d b D B : ℝ) (h : x*v-u*y ≠ 0)
    (f : killLog x y d b=killLog x y D B)
    (g : killLog u v d b=killLog u v D B) : d=D ∧ b=B := by
  unfold killLog at *
  have p : (x*v-u*y)*(d-D)=0 := by linear_combination v*f-y*g
  have q : (x*v-u*y)*(b-B)=0 := by linear_combination x*g-u*f
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left h),
         sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left h)⟩

theorem solution_confounded (x y d b t : ℝ) :
    killLog x y (d+t*y) (b-t*x) = killLog x y d b := by unfold killLog; ring

theorem solution_delay (a b x y : ℝ) :
    killLog x y a b + killLog (1-x) (1-y) a b = a+b := by unfold killLog; ring

end BioProblems.Proofs.BystanderDelayKernel
