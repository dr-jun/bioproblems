import BioProblems.Statements.DualDamageTransitBalance

open BioProblems.Statements.DualDamageTransitBalance

namespace BioProblems.Proofs.DualDamageTransitBalance

noncomputable section

theorem solution_chain (a k x y z w : ℝ) : chain a k x y z w = a*x-k*w := by
  unfold chain
  ring

theorem solution_grid (a k : ℝ) (X : Fin 4 → Fin 4 → ℝ) :
    (∑ j, chain a k (X 0 j) (X 1 j) (X 2 j) (X 3 j)) =
      a*(∑ j, X 0 j) - k*(∑ j, X 3 j) := by
  simp only [solution_chain, Finset.sum_sub_distrib, ← Finset.mul_sum]

theorem solution_defect (f e a b h x u v : ℝ) :
    printed f e a b h x u v - (f-e) = off a b u v + h*x*(1-x) := by
  unfold printed off
  ring

theorem solution_counterexamples :
    printed 1 0 1 1 1 2 0 0 = -1 ∧ printed 1 0 1 1 0 1 2 0 = 3 ∧
    repaired 1 0 1 1 1 2 0 0 = 1 ∧ repaired 1 0 1 1 0 1 2 0 = 1 := by
  norm_num [printed, repaired, off]

theorem solution_conservation (f e a b h x u v : ℝ) :
    repaired f e a b h x u v = f-e := by
  unfold repaired off
  ring

/-- Even the balanced transfer can point out of the nonnegative cone
at an empty double-damage compartment when interaction is antagonistic. -/
theorem solution_face (a b h x y z : ℝ) (hx : 0 < x) :
    (0 ≤ a*y+b*z+h*x ↔ -(a*y+b*z)/x ≤ h) := by
  rw [div_le_iff₀ hx]
  constructor <;> intro h' <;> linarith

theorem solution_negative_face : (1:ℝ)*0+1*0+(-1/2)*2 < 0 := by norm_num

/-- One conservative alternative on the receiving face. This changes
the antagonism law and is not a statement about the fitted simulator. -/
theorem solution_face_repair (a b h x y z : ℝ) :
    0 ≤ a*y+b*z+max (h*x) (-(a*y+b*z)) ∧
    (max (h*x) (-(a*y+b*z)) = h*x ↔ 0 ≤ a*y+b*z+h*x) ∧
    -(max (h*x) (-(a*y+b*z))) + max (h*x) (-(a*y+b*z)) = 0 := by
  refine ⟨by linarith [le_max_right (h*x) (-(a*y+b*z))], ?_, neg_add_cancel _⟩
  rw [max_eq_left_iff]
  constructor <;> intro hv <;> linarith

end

end BioProblems.Proofs.DualDamageTransitBalance
