import Mathlib

/- Eqs. (1)–(13), Supplement references A and B
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13235518.1/PMC13235518.1.xml -/
namespace BioProblems.Statements.HypoxiaDoseEnvelope
noncomputable section

def nextP (a b s p x : ℝ) := a*s*x + b*(p-s*x)
theorem nonvacuous : nextP 2 (1/2) 1 1 1 = 2 ∧ nextP 2 (1/2) 1 1 (1/2) = 5/4 := by
  norm_num [nextP]

end
end BioProblems.Statements.HypoxiaDoseEnvelope
