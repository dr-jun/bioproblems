import Mathlib
-- Earlier statement retained in BioProblems.Statements.TherapyInducedDrugResistanceDIRF

namespace BioProblems.Statements.DisseminationExit

/- PMC4772546, Eqs. 1–5, 10–12 and 15, initial data, Supplementary Table S1 · https://doi.org/10.1038/srep22498 -/
def exitStep (S q K : ℝ) := S*(1-q*K)
theorem nonvacuous : exitStep (1/5) (1/10000) 11000 < 0 := by norm_num [exitStep]

end BioProblems.Statements.DisseminationExit
