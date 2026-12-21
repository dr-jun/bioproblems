import Mathlib

namespace BioProblems.Statements.MitogenNicheDamping

/- PMC6327111 · Fig. 5B–E, Methods S1 Eqs. 1–9 and 16–17 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6327111/ -/
noncomputable def gap (g K H L r : ℝ) :=
  (g+K+r)*(r+K)*(g+2*r)+H*(K-g+r-L)
theorem nonvacuous : gap 1 2 (20/11) 20 0 < 0 := by norm_num [gap]

end BioProblems.Statements.MitogenNicheDamping
