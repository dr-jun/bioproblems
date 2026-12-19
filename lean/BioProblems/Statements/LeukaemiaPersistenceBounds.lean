import Mathlib

/- Eqs. (1)–(7), (13)–(14), (23)–(25), treatment withdrawal
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9316854.1/PMC9316854.1.xml -/
namespace BioProblems.Statements.LeukaemiaPersistenceBounds
noncomputable section

def feed (k l x : ℝ) := k*x^2+l*x
def lowerBound (p a b : ℝ) := p-a-b
theorem nonvacuous : feed 1 2 1=3 ∧ lowerBound 5 1 2=2 := by
  norm_num [feed,lowerBound]

end
end BioProblems.Statements.LeukaemiaPersistenceBounds
