import Mathlib

namespace BioProblems.Statements.PoseidonPerspective

/- PMC11194367 · Methods ICER, Results, Supplement eTables 2–4 (DataSheet1.PDF SHA256 b282ae0db88ec1d1aa19bdcfdef144ff046043798837be85b9e1927d8e87a39b) · https://pmc.ncbi.nlm.nih.gov/articles/PMC11194367/ -/
def wins (c q w : ℝ) : Prop := c < w*q
theorem nonvacuous : wins 7108 0.09 100000 ∧ ¬ wins 27779 0.02 100000 := by norm_num [wins]

end BioProblems.Statements.PoseidonPerspective
