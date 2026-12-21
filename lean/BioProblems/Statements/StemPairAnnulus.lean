import Mathlib

namespace BioProblems.Statements.StemPairAnnulus

/- Stem cell interaction, Fig. TwoSCRDF and TwoSCbetaV0 · https://arxiv.org/abs/2310.04272 -/
def printedBin (r d w : ℝ) := 0 ≤ r-d ∧ 0 ≤ d-(r+w)
def shell (r d w : ℝ) := 0 ≤ d-r ∧ 0 < r+w-d
theorem nonvacuous : shell 1 2 2 := by norm_num [shell]

end BioProblems.Statements.StemPairAnnulus
