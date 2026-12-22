import BioProblems.Statements.LymphFormulationShare

noncomputable section
namespace BioProblems.Proofs.LymphFormulationShare
open BioProblems.Statements.LymphFormulationShare

theorem solution_reversal {a b c d : ℝ} (h : 0 < a+b) (g : 0 < c+d) :
    share a b < share c d ↔ a*d<c*b := by
  unfold share
  rw [div_lt_div_iff₀ h g]
  constructor <;> intro t <;> linarith
theorem solution_table : share 2.6 21 < share 2 1.9 ∧ share 1.9 17 < share 0.24 0.24 ∧
    share 13 16 < share 4.6 2 ∧ share 9.9 20 < share 3.7 1.6 := by norm_num [share]
theorem solution_pooling : (share 1 1 + share 1 7)/2 = 5/16 ∧ share 2 8 = 1/5 ∧
    (5:ℝ)/16 ≠ 1/5 := by norm_num [share]
theorem solution_endpoints {x : ℝ} (h : 0<x) : share x 0 = 1 ∧ share 0 x=0 := by simp [share,h.ne']

end BioProblems.Proofs.LymphFormulationShare
