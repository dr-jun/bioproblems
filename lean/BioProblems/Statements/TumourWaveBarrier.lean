import Mathlib

namespace BioProblems.Statements.TumourWaveBarrier

/- eq:1.3, eq:3.27, conj:3.14 (Conjecture 3.17), eq:3.30, Supplement S2 · https://arxiv.org/abs/2107.11106 -/
def flux (n a b : ℝ) := n-(1-n)*a-b
theorem nonvacuous : flux (1/2) (1/4) (1/8) = 1/4 := by norm_num [flux]

end BioProblems.Statements.TumourWaveBarrier
