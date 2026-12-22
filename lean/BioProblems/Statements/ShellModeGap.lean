import Mathlib

namespace BioProblems.Statements.ShellModeGap

/- 2111.12820 · Isotropic state on a sphere, qₙ and stability inequality, Discussion · https://arxiv.org/src/2111.12820 -/
noncomputable def modeGap (R l : ℝ) (n : ℕ) := (n:ℝ)*(n+1)-4-R^2/(2*l^2)
theorem nonvacuous : modeGap 2 1 2 = 0 := by norm_num [modeGap]

end BioProblems.Statements.ShellModeGap
