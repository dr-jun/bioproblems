import Mathlib

namespace BioProblems.Statements.CemiplimabMixtureBound

/- PMC10880349 · Base-case analysis, Table 3, Fig. 3, supplementary PSA · https://pmc.ncbi.nlm.nih.gov/articles/PMC10880349/ -/
def gap (w q c : ℝ) := c-w*q

theorem nonvacuous : gap 150000 0.9223 174133.3 = 35788.3 := by norm_num [gap]

end BioProblems.Statements.CemiplimabMixtureBound
