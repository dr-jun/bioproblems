import Mathlib

/- RBF-Galerkin method, Eqs. (1)–(18), flexibility claim after (18), MRHC (19)–(20).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6287741.1/PMC6287741.1.xml -/
namespace BioProblems.Statements.GlobalBasisFailure
noncomputable section

def price (x u : ℝ) := (x-1)^2+(u-1)^2
theorem nonvacuous : price 0 0 = 2 ∧ 0 < (1:ℝ)/100 := by norm_num [price]

end
end BioProblems.Statements.GlobalBasisFailure
