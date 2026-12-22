import BioProblems.Statements.GraftBeatCoherence

noncomputable section
namespace BioProblems.Proofs.GraftBeatCoherence
open BioProblems.Statements.GraftBeatCoherence

theorem solution_sum_error : (∑ _i ∈ Finset.range 2, (1:ℝ)) = 2 ∧
    coher (fun _ => 1) 2=1 := by norm_num [coher]
theorem solution_unit (n : ℕ) (hn : 0 < n) : coher (fun _ => 1) n=1 := by
  simp [coher,hn.ne']
theorem solution_range (z : ℕ → ℝ) (n : ℕ) (hn : 0 < n) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1) :
    0 ≤ coher z n ∧ coher z n ≤ 1 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hz i).1) h.le,?_⟩
  rw [coher,div_le_iff₀ h,one_mul]
  simpa using (Finset.sum_le_sum (s:=Finset.range n) (g:=fun _ => (1:ℝ)) fun i _ => (hz i).2)
theorem solution_rotation (z w : ℂ) (hw : ‖w‖=1) : ‖w*z‖=‖z‖ := by simp [hw]
theorem solution_opposite (z : ℂ) : ‖z+(-z)‖=0 := by simp

end BioProblems.Proofs.GraftBeatCoherence
