import Mathlib

namespace BioProblems.Statements.ImatinibPathMemory

/- arXiv:2504.14722 · TIS rate equation (eq:rate), Causes of REPPTIS sampling issues, Fig. S1 · https://arxiv.org/abs/2504.14722 -/
def rate (f w p q : ℝ) := f*(w*p+(1-w)*q)
theorem nonvacuous : rate 1 (1/2) 0 1 = 1/2 := by norm_num [rate]

end BioProblems.Statements.ImatinibPathMemory
