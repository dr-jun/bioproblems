import Mathlib

/- Eqs. (4)–(5), (31)–(37), Lemma 4.1 and Theorem 4.5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12381137.1/PMC12381137.1.xml -/
namespace BioProblems.Statements.FractionalCoexistenceGaps
noncomputable section

def loss (t : ℝ) := 1+2*t-5*t^2/(1+t^2)
def net (t d : ℝ) := 11/10-t/5-1/loss t-d
theorem nonvacuous : net 0 0 > 0 ∧ loss 1 = 1/2 := by norm_num [net,loss]

end
end BioProblems.Statements.FractionalCoexistenceGaps
