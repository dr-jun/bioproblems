import Mathlib

namespace BioProblems.Statements.HepaticTenderFrontier

/- PMC12250602 · Willingness-to-pay threshold, Tables 2–3, Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12250602/ -/
def net (w q c : ℝ) := w*q-c

theorem nonvacuous : net 12500 18.44 39803.98 > net 12500 18.37 39898.68 := by
  norm_num [net]

end BioProblems.Statements.HepaticTenderFrontier
