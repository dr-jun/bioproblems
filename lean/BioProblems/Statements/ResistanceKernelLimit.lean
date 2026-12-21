import Mathlib

namespace BioProblems.Statements.ResistanceKernelLimit

/- C_dea_targeted, Targeted_beta, eqB, treatment strengths and Figs. 11–13
   https://arxiv.org/src/2508.12297 -/

noncomputable def shapes (e x : ℝ) : Prop := 0 < e*x ∧ 0 < e*(1-x)
noncomputable def diversity (x : ℝ) := x*(1-x)
theorem nonvacuous : shapes 2 (1/2) ∧ 0 < diversity (1/2) := by
  norm_num [shapes,diversity]

end BioProblems.Statements.ResistanceKernelLimit
