import Mathlib

/- Eqs. (1)–(19), boundary map and numerical projection.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7141575.1/PMC7141575.1.xml -/
namespace BioProblems.Statements.TissueMovingEdge
noncomputable section

def transport (v x b h : ℝ) := (v-x*b)/h
theorem nonvacuous : transport 2 1 2 3 = 0 ∧ transport 0 0 2 3 = 0 := by norm_num [transport]

end
end BioProblems.Statements.TissueMovingEdge
