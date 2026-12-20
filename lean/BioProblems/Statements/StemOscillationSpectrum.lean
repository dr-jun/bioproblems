import Mathlib

/- Equations (1)–(3) and appendix Analysis of mathematical concepts in the cross-repressilator.
   https://arxiv.org/src/2105.13702 -/
namespace BioProblems.Statements.StemOscillationSpectrum
noncomputable section

def gain (h a b : ℝ) := h*(a/(1+a)+b/(1+b))
def quad (h v w : ℝ) := (3-h)/2*(v^2+w^2)+v*w

theorem nonvacuous : gain 3 (1/2) (1/2) = 2 ∧ gain 3 1 (1/5) = 2 := by
  norm_num [gain]

end
end BioProblems.Statements.StemOscillationSpectrum
