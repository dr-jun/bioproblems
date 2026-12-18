import Mathlib

/- linpde, bifurcation, bifurcation_point, lemma:L2 and the final kernel and range check
   https://arxiv.org/src/2212.06389 -/
namespace BioProblems.Statements.NecroticAnnulusTransfer
noncomputable section

def transfer (d f gap : ℝ) := gap - d*f
def curvatureTerm (s b r : ℝ) := s+(b-1/r)*b*(1-s)
theorem nonvacuous : curvatureTerm (1/10) (1/2) 1 = -1/8 := by norm_num [curvatureTerm]

end
end BioProblems.Statements.NecroticAnnulusTransfer
