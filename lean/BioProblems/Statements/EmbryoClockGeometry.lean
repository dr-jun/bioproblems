import Mathlib

namespace BioProblems.Statements.EmbryoClockGeometry

/- PMC7470844, main Eq. (1), Appendix 1 Eqs. (4)–(6) and Table 3, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7470844/ -/
noncomputable def linearDet (d t i : ℝ) := (d+t)*(d-t)-(-d-i)*(d-i)
theorem nonvacuous : linearDet (1/8) (1/8) (1/4)= -3/64 := by norm_num [linearDet]

end BioProblems.Statements.EmbryoClockGeometry
