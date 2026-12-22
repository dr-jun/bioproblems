import BioProblems.Statements.KinLineageHistory

noncomputable section
namespace BioProblems.Proofs.KinLineageHistory
open BioProblems.Statements.KinLineageHistory

theorem solution_transition (x y : ℝ) :
    stay x*stay y + (1-stay x)*(1-stay y) = stay (x*y) := by
  unfold stay; ring

theorem solution_all_distances (x : ℝ) (u : ℕ) :
    sib ((-x)^u) = sib (x^u) := by
  have h (y : ℝ) : sib y = (1+y^2)/4 := by unfold sib stay; ring
  rw [h,h,← pow_mul,← pow_mul,mul_comm u, pow_mul,pow_mul,neg_sq]

theorem solution_nonunique_history :
    parent (1/2) = 9/10 ∧ parent (-1/2) = 1/10 := by norm_num [parent,sib,stay]

theorem solution_cutoff_distance (x : ℝ) :
    2*(stay x-stay (-x))^2+2*((1-stay x)-(1-stay (-x)))^2 = 4*x^2 := by
  unfold stay; ring

theorem solution_outside_update (a b l r : ℝ) (h : 0 < a*l+b*r) :
    a*l/(a*l+b*r)+b*r/(a*l+b*r) = 1 := by rw [← add_div, div_self h.ne']

end BioProblems.Proofs.KinLineageHistory
