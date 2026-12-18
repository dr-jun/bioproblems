import Mathlib

/- Eqs. (1)–(5), (8), Figs. 2–4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8072066.1/PMC8072066.1.xml -/
namespace BioProblems.Statements.MarrowLabelFlux
noncomputable section

def label (a k n m l x : ℝ) := (a*l-k*x)*n-x*(a*m-k*n)
theorem nonvacuous : label 1 1 1 1 1 0 = 1 ∧ label 1 1 1 1 0 0=0 := by
  norm_num [label]

end
end BioProblems.Statements.MarrowLabelFlux
