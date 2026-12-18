import Mathlib

/- LaTeX contsyst, FunctionsR, Logistic, Competition, thm_asympt, cont_HC, cont_H, Cost and OCP
   https://arxiv.org/src/1612.04698 -/
namespace BioProblems.Statements.TraitInfusionLimit
noncomputable section

def burden (h c t : ℝ) := (1-t)*h-t*c
theorem nonvacuous : burden 1 1 (1/2) = 0 ∧ burden 1 2 (1/2) < 0 := by
  norm_num [burden]

end
end BioProblems.Statements.TraitInfusionLimit
