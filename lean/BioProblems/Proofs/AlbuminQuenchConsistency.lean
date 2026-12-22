import BioProblems.Statements.AlbuminQuenchConsistency

noncomputable section
namespace BioProblems.Proofs.AlbuminQuenchConsistency
open BioProblems.Statements.AlbuminQuenchConsistency

theorem solution_warfarin : loss 38.30 28.38 ≠ 32.5 ∧ loss 38.30 28.38 = 9920/383 := by
  norm_num [loss]
theorem solution_flufenamic : loss 38.30 24.55 ≠ 28.9 ∧ loss 38.30 24.55=13750/383 := by
  norm_num [loss]
theorem solution_correct_rate (a b : ℝ) (ha : 0 < a) :
    a*(1-loss a b/100)=b := by unfold loss; field_simp; ring
theorem solution_joint_fit (X Y a b n : ℝ) (h : X ≠ Y)
    (x : a+X=b+n*X) (y : a+Y=b+n*Y) : n=1 ∧ b=a := by
  have hn : n=1 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (n-1)*(X-Y)=0 by linarith)).resolve_right (sub_ne_zero.mpr h))
  subst n
  exact ⟨rfl,by linarith⟩
theorem solution_quench {q : ℝ} (hq : 0 < q) : 1-1/(1+q)=q/(1+q) := by
  field_simp
  ring

end BioProblems.Proofs.AlbuminQuenchConsistency
