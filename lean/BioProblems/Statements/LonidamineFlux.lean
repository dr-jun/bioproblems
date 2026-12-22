import Mathlib

namespace BioProblems.Statements.LonidamineFlux

/- PMC4814305 · Data fitting, Eqs 1–3 and Fig 1A–B · https://pmc-oa-opendata.s3.amazonaws.com/PMC4814305.1/PMC4814305.1.xml -/
noncomputable def flux (H b D q P x : ℝ) := H*x*(x+q)-b*(P-x)*(x+D)
theorem nonvacuous : flux 1 1 1 1 2 1 = 0 := by norm_num [flux]

end BioProblems.Statements.LonidamineFlux
