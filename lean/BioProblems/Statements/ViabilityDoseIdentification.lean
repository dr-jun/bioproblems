import Mathlib

namespace BioProblems.Statements.ViabilityDoseIdentification

/- In vitro PK/PD process and structural identifiability, Eqs. (1)–(7), Fig. 1
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10933606.1/PMC10933606.1.xml -/

noncomputable def jet (L I r P a : ℝ) := P*I*a*r/L
noncomputable def curvature (L I r P a : ℝ) := 2*jet L I r P a*a*r/L
theorem nonvacuous : jet 1 1 1 1 1 = 1 := by norm_num [jet]

end BioProblems.Statements.ViabilityDoseIdentification
