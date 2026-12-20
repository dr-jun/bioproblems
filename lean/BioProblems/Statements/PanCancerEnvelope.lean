import Mathlib

/- Combination treatment optimization, Eqs. (1)–(8).
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8747684.1/PMC8747684.1.xml -/
namespace BioProblems.Statements.PanCancerEnvelope
noncomputable section

def worst (x y u v : ℝ) := max (x*u) (y*v)
theorem nonvacuous : worst (1/4) 1 1 (1/4) = 1/4 := by norm_num [worst]

end
end BioProblems.Statements.PanCancerEnvelope
