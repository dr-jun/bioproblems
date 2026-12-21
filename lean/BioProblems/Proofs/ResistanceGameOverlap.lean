import BioProblems.Statements.ResistanceGameOverlap
open BioProblems.Statements.ResistanceGameOverlap

namespace BioProblems.Proofs.ResistanceGameOverlap

/- PMC12338505, Eq. 1, Fig. 1b, Agent-based model and data acquisition · https://doi.org/10.1101/2025.07.09.664005 -/
theorem solution_game (A B C D x : ℝ) :
    advantage A B C D x = (1-x)*(B-D) - x*(C-A) := by unfold advantage; ring

theorem solution_no_update (p d : ℝ) (hp : p ≤ 1/10) (hd : d = 9/1000) :
    891/1000 ≤ 1-p-d := by linarith

theorem solution_testing_floor (p e f r : ℝ) (hp : 0 < p)
    (he : p*r ≤ e) (hf : p*(1-r) ≤ f) :
    p/2 ≤ (e+f)/2 ∧ 0 < e+f := by constructor <;> linarith

theorem solution_single_invader (p : ℝ) (h : p ≤ 1/10) :
    0 < (1-p)*(9/1000) := by linarith

end BioProblems.Proofs.ResistanceGameOverlap
