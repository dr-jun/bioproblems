import Mathlib

namespace BioProblems.Statements.DifferentiationGateCycles

/- PMC10776358, Eqs. 1–6, Figs. 2–6, perturbation radius 0.4 and feedback arc sets · https://doi.org/10.1093/pnasnexus/pgad454 -/
def margin (x y : ℝ) := x-y/4 ≥ 8/25
theorem nonvacuous : margin (2/5) 0 := by norm_num [margin]

end BioProblems.Statements.DifferentiationGateCycles
