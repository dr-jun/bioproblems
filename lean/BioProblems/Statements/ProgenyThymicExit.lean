import Mathlib

/- Eqs. (1)–(2), (13), progeny PGF, Tables 1–3 and Figs. 7–12
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11251179.1/PMC11251179.1.xml -/
namespace BioProblems.Statements.ProgenyThymicExit
noncomputable section

def terminalChance (p a b : ℝ) := p*b/(a+b)
theorem nonvacuous : terminalChance 1 11 14 = (14:ℝ)/25 := by
 norm_num [terminalChance]

end
end BioProblems.Statements.ProgenyThymicExit
