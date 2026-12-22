import Mathlib

namespace BioProblems.Statements.CollagenKernelDirection

/- PMC11442770 · Methods Eqs. (1)–(7),(12)–(14), Fig. 4 and collagen migration · https://pmc.ncbi.nlm.nih.gov/articles/PMC11442770/ -/
noncomputable def step (x : ℝ) := if 0 ≤ x then (1:ℝ) else 0
noncomputable def disk (R r : ℝ) := if 0 < r then step (R-r) else 0
noncomputable def growth (g u L C b v : ℝ) := g*u*(u-L)*(C-u)-b*u*v

theorem nonvacuous : disk 1 1 = 1 ∧ disk 1 0 = 0 := by norm_num [disk,step]

end BioProblems.Statements.CollagenKernelDirection
