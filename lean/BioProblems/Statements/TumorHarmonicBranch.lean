import Mathlib

/- eq:problem, eq:conditions, eq:symbol, uniculu, L:pre, eq:feri and BifTh
   https://arxiv.org/src/1003.1216 -/
namespace BioProblems.Statements.TumorHarmonicBranch
noncomputable section

def amplitude (n : ℝ) := n^3-n
theorem nonvacuous : 0 < amplitude 2 ∧ amplitude 1=0 := by norm_num [amplitude]

end
end BioProblems.Statements.TumorHarmonicBranch
