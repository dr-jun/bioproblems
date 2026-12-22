import Mathlib

namespace BioProblems.Statements.TkiChannelAggregation

/- PMC10123273 · Methods, Mathematical modeling, Table 2, Scale Factor and Gion_new equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10123273/ -/
noncomputable def scale (a b x y : ℝ) := (a*x+b*y)/(x+y)

theorem nonvacuous : scale 2 (1/2) 3 1 = 13/8 := by norm_num [scale]

end BioProblems.Statements.TkiChannelAggregation
