import Mathlib

namespace BioProblems.Statements.TumourPassageAmbiguity

/- Computing first passage time statistics, Methods, Eqs. (1)–(5), spatial sub-clonal growth simulations
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10035892.1/PMC10035892.1.xml -/

noncomputable def binFraction (a b c d : ℝ) := (a+b+c+d)/4
noncomputable def interfaces (a b c d : ℝ) := (a-b)^2+(b-d)^2+(a-c)^2+(c-d)^2
theorem nonvacuous : binFraction 1 0 0 1 = 1/2 := by norm_num [binFraction]

end BioProblems.Statements.TumourPassageAmbiguity
