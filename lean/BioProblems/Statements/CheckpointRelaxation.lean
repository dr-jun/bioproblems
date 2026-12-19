import Mathlib

/- Eqs. (1)–(7) and paragraph following (7), objective, bounds, days 7–50 and virtual cohort
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12571031.1/PMC12571031.1.xml -/
namespace BioProblems.Statements.CheckpointRelaxation
noncomputable section

def gate (a u : ℝ) := 1 / (1 + a*(1-u))
def invGate (a g : ℝ) := (1+a-1/g)/a
theorem nonvacuous : gate 4 (1/2)=1/3 ∧ gate 4 (4/5)=5/9 := by norm_num [gate]

end
end BioProblems.Statements.CheckpointRelaxation
