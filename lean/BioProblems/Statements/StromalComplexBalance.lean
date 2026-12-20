import Mathlib

/- Reactions (1)–(4), kinetic equations (5)–(14), conservation laws, steady reduction and tissue equations (15)–(24).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6421845.1/PMC6421845.1.xml -/
namespace BioProblems.Statements.StromalComplexBalance
noncomputable section

def PairFlux (onRate offRate act substrate bound : ℝ) := onRate * act * substrate - offRate * bound

theorem nonvacuous : PairFlux 1 1 1 2 1 = 1 := by norm_num [PairFlux]

end
end BioProblems.Statements.StromalComplexBalance
