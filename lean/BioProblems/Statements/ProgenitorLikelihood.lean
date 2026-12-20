import Mathlib

/- Equations (1)–(7), Propositions 2.1–2.2, Corollary 2.1, TROUPE.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12712906.1/PMC12712906.1.xml -/
namespace BioProblems.Statements.ProgenitorLikelihood
noncomputable section

def score (L k r : ℝ) := L+k*(2*r)
theorem nonvacuous : score 0 1 2 = 4 ∧ score 1 1 0 = 1 := by norm_num [score]

end
end BioProblems.Statements.ProgenitorLikelihood
