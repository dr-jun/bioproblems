import Mathlib

/- Reduced eqS, §§Equilibrium points, Stability analysis and bifurcations, Figs. 3–6 and Conclusions
   https://arxiv.org/src/1411.6531 -/
namespace BioProblems.Statements.MutationProjectiveExchange
noncomputable section

def drift (a b u z : ℝ) := z*(a-b-u*z)
theorem nonvacuous : (0:ℝ) < 27/100 ∧ drift (63/100) (63/100) (27/100) 0 = 0 := by
 norm_num [drift]

end
end BioProblems.Statements.MutationProjectiveExchange
