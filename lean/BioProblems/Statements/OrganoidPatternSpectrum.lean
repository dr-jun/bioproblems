import Mathlib

/- P1 and P2, nondimensional second phase, both pattern theorems and stability appendix
   https://arxiv.org/src/2007.12454 -/
namespace BioProblems.Statements.OrganoidPatternSpectrum
noncomputable section

def detMode (D r s q : ℝ) := (D*q+r)*(q+1)-s*q
def drugRate (m d w : ℝ) := -d*w/m

theorem nonvacuous : detMode 1 1 5 1<0 ∧ drugRate 1 0 1=0 := by
  norm_num [detMode,drugRate]

end
end BioProblems.Statements.OrganoidPatternSpectrum
