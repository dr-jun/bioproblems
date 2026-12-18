import Mathlib

/- KernelTranslateGauss, Nondim_AtriCellsDiff_nonlocal, lin_stability, lambda1_ss and Figs. 1–2
   https://arxiv.org/src/2003.00612 -/
namespace BioProblems.Statements.AdhesionFiniteSensing
noncomputable section

def cellRate (D k h a b x y r : ℝ) := -D*k^2+2*k*h*(a*x-b*y)-r
theorem nonvacuous : cellRate 1 1 2 1 0 1 0 1 = 2 := by norm_num [cellRate]

end
end BioProblems.Statements.AdhesionFiniteSensing
