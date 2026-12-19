import Mathlib

/- G0 cell cycle, epiphi, numerical scheme, kinetic and parameter tables
   https://arxiv.org/src/2309.07356 -/
namespace BioProblems.Statements.EpigeneticRenewalLaw
noncomputable section

def phi (a b v : ℝ) := a+b*(4*v^2)/(1+4*v^2)
def offspring (p q survival : ℝ) := 2*p*survival/(p+q)

theorem nonvacuous : phi 0.08 1 1 = 0.88 ∧
    (0:ℝ)<0.04 ∧ offspring 0.04 0.01 1 = 1.6 := by norm_num [phi,offspring]

end
end BioProblems.Statements.EpigeneticRenewalLaw
