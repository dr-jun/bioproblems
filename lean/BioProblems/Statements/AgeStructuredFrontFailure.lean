import Mathlib

namespace BioProblems.Statements.AgeStructuredFrontFailure

/- Eqs. (1.2)–(1.3), (2.1)–(2.6), (3.7)–(3.11), Proposition 3.1 and the conjecture immediately following it, Fig. 8
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13053348.1/PMC13053348.1.xml -/

noncomputable def newbornMortalityUpper (e : ℝ) := 1/5 + 4/5*e
noncomputable def stationaryMortality (a : ℝ) := 1/(1+a)
theorem nonvacuous : stationaryMortality 4 < 1/2 ∧ stationaryMortality 1=1/2 := by
  norm_num [stationaryMortality]

end BioProblems.Statements.AgeStructuredFrontFailure
