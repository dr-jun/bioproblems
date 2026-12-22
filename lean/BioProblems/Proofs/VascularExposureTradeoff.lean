import BioProblems.Statements.VascularExposureTradeoff

noncomputable section
namespace BioProblems.Proofs.VascularExposureTradeoff
open BioProblems.Statements.VascularExposureTradeoff

theorem solution_dominated (x y z : ℝ) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (h : 0 < x+y+z) :
    loss 162 1300 2500 x y z < loss 240 1670 5000 x y z := by
  unfold loss
  linarith
theorem solution_threshold (x y z : ℝ) :
    loss 263 1220 830 x y z < loss 162 1300 2500 x y z ↔
    101*x < 80*y+1670*z := by unfold loss; constructor <;> intro h <;> linarith
theorem solution_tie (x y z : ℝ) :
    loss 263 1220 830 x y z = loss 162 1300 2500 x y z ↔
    101*x = 80*y+1670*z := by unfold loss; constructor <;> intro h <;> linarith
theorem solution_joint_bounds (both a b neither : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hn : 0≤neither) (ht : both+a+b+neither=1) :
    (both+a)+(both+b)-1 ≤ both ∧ both ≤ min (both+a) (both+b) := by
  exact ⟨by linarith,le_min (by linarith) (by linarith)⟩
theorem solution_non_identification :
    (667:ℕ)+917-1000 < 667 ∧ (667:ℕ)+750-1000 < 584 := by decide

end BioProblems.Proofs.VascularExposureTradeoff
