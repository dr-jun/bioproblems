import Mathlib

namespace BioProblems.Statements.InstabilityWindow

/- Homogeneous model (5) and C equation, heterogeneous integral update (6), (7), fitness and dirackernel
   https://arxiv.org/src/1401.7921 -/

noncomputable def growth (r b μ : ℝ) (n : ℕ) := (r + b*μ)*(1-μ)^n
noncomputable def nextMass (x T r m : ℝ) := x*(1+T*(m-((1-x)*r+x*m)))
theorem nonvacuous : growth 1 2 (1/2) 1 = 1 := by norm_num [growth]

end BioProblems.Statements.InstabilityWindow
