import Mathlib

/- Eqs. (1), (3)–(8), (20)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4551285.1/PMC4551285.1.xml -/
namespace BioProblems.Statements.BreastDelayedLqr
noncomputable section

def cost (r b p u : ℝ) := r*u^2/2+b*p*u
theorem nonvacuous : cost 1 2 1 (-2) < cost 1 2 1 (-4) := by norm_num [cost]

end
end BioProblems.Statements.BreastDelayedLqr
