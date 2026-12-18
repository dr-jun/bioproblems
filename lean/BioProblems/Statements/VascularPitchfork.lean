import Mathlib

/- System (A), shi, main1, Mn, Mn-sign and final theorem of Section 4
   https://arxiv.org/src/2502.15065 -/
namespace BioProblems.Statements.VascularPitchfork
noncomputable section

def radial (x r : ℝ) := 2*r/x-1+r^2
theorem nonvacuous : radial 1 (9/20) > 0 ∧ (2:ℝ)*(9/20)-1-(9/20)^2 < 0 := by
  norm_num [radial]

end
end BioProblems.Statements.VascularPitchfork
