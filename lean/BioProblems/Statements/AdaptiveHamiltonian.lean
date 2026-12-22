import Mathlib

namespace BioProblems.Statements.AdaptiveHamiltonian

/- arXiv:1812.01805 · Supplement, Bellman, HJB_TS and bang, recovery and failure boundaries · https://arxiv.org/src/1812.01805 -/
def running (p P d base : ℝ) := base + (1-P*p*(1-p))*d
theorem nonvacuous : running (1/2) 4 3 2 = running (1/2) 4 0 2 := by norm_num [running]

end BioProblems.Statements.AdaptiveHamiltonian
