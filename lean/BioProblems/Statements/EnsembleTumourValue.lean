import Mathlib

/- aff_ctrl_sys, pop_conservation, domain_invariance, def_ens_funct, exist_Gamma, grad_rep and def_TTP
   https://arxiv.org/src/2503.08927 -/
namespace BioProblems.Statements.EnsembleTumourValue
noncomputable section

def perCell (r d v n k w : ℝ) := r*(1-n/k)*(1-2*d*v)-w
theorem nonvacuous : (0:ℝ) < 1/2 ∧ (1:ℝ)/2 ≤ 1 ∧ perCell 1 1 1 (1/2) 1 0 < 0 := by
 norm_num [perCell]

end
end BioProblems.Statements.EnsembleTumourValue
