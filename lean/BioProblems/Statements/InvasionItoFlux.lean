import Mathlib

namespace BioProblems.Statements.InvasionItoFlux

/- Sect. 2 critical question, Eqs. (1)–(5), (6)–(21), tests (22)–(26), (34)–(37).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10271912.1/PMC10271912.1.xml -/

noncomputable def FluxJet (a d u p : ℝ) := a*u-d*p

theorem nonvacuous : FluxJet 2 3 5 1 = 7 := by norm_num [FluxJet]

end BioProblems.Statements.InvasionItoFlux
