import Mathlib

/- eq:model through eq:avgdeath, equilibria and numerical simulations, regimes A and B
   https://arxiv.org/src/2511.05546 -/
namespace BioProblems.Statements.AcidResistanceEquilibria
noncomputable section

def fx (s m v x : ℝ) := x*(1-x)*s+m*(1-x)-v*x
def clearance (p k b g h x n : ℝ) :=
  p*n*(1+b*x)*k/(k+h)-g/(1+n/4)*(h-1)

theorem nonvacuous : fx (-1) 1 1 0>0 ∧ fx (-1) 1 1 1<0 ∧
    clearance 1 1 0 (3/16) 2 1 (1/2)=0 := by norm_num [fx,clearance]

end
end BioProblems.Statements.AcidResistanceEquilibria
