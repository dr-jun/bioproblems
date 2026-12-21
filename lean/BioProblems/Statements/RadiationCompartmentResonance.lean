import Mathlib

namespace BioProblems.Statements.RadiationCompartmentResonance

/- PMC6307263, (1)–(4) and CBCT volume comparison
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6307263.1/PMC6307263.1.xml -/

/-- The dead cell pool must receive the very same loss rate as the transit pool. -/
noncomputable def deadInput (ma rad v : ℝ) := (ma+rad)*v

theorem nonvacuous : deadInput 1 0 1 = 1 := by norm_num [deadInput]

end BioProblems.Statements.RadiationCompartmentResonance
