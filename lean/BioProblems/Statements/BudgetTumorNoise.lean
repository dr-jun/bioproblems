import Mathlib

/- Boxes 4–6, Eqs. (2.10)–(2.15), (2.19)–(2.20), §3.2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11210878.1/PMC11210878.1.xml -/
namespace BioProblems.Statements.BudgetTumorNoise
noncomputable section

def corr (q p a b : ℝ) := -(1-p)^2*q*(1-q)*(a-b)*(q*a+(1-q)*b)
def printed (q p a b : ℝ) := (1-p)^2*q*(1-q)*(b^2*(1-q)-a^2*q+a*b)
theorem nonvacuous : printed (1/2) (1/2) (3/20) (3/20) = 9/6400 := by norm_num [printed]

end
end BioProblems.Statements.BudgetTumorNoise
