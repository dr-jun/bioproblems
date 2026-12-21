import Mathlib

namespace BioProblems.Statements.DialysisReleaseSpectrum

/- Eqs. (2)–(11), (13)–(21), Fig. 2b, Tables 2–3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8511114.1/PMC8511114.1.xml -/

noncomputable def modePoly (a b c d z : ℝ) :=
  z^2-(a+b+c+d)*z+b*(c+d)+a*d
noncomputable def shortfall (expected measured : ℝ) := (expected-measured)/expected
theorem nonvacuous : modePoly 1 1 1 1 1=0 ∧ modePoly 1 1 1 1 3=0 := by
  norm_num [modePoly]

end BioProblems.Statements.DialysisReleaseSpectrum
