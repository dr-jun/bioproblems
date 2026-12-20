import Mathlib

/- Path entropy (1)–(2), Galton–Watson extension, selection (3)–(7), Figs. 3–4.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9969436.1/PMC9969436.1.xml -/
namespace BioProblems.Statements.ClonalStagnationLimit
noncomputable section

def division (s : ℝ) (k : ℕ) := 1-(1-s)^k/2

theorem nonvacuous : division (1/2) 2 = 7/8 := by norm_num [division]

end
end BioProblems.Statements.ClonalStagnationLimit
