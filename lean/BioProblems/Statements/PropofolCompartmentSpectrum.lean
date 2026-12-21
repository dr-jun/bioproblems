import Mathlib

namespace BioProblems.Statements.PropofolCompartmentSpectrum

/- Methods and Results, Eqs. (1)–(9) and parameter tables
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4355445.1/PMC4355445.1.xml -/

noncomputable def impedance (V L a b r q z : ℝ) :=
  V*z+L+a*z/(z+r)+b*z/(z+q)
theorem nonvacuous : impedance 1 1 1 1 1 1 1 = 3 := by norm_num [impedance]

end BioProblems.Statements.PropofolCompartmentSpectrum
