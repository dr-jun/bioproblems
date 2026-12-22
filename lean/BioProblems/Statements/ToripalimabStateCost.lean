import Mathlib

namespace BioProblems.Statements.ToripalimabStateCost

/- PMC10258326 · Partitioned survival and willingness to pay, Tables 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10258326/ -/
noncomputable def lowerNet (c q : ℝ) := 37654*(q-1/200)-(c+1/2)

theorem nonvacuous : 0 < lowerNet 18501 (57/100) := by norm_num [lowerNet]

end BioProblems.Statements.ToripalimabStateCost
