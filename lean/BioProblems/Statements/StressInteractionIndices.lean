import Mathlib

/- Synergism switch, Eqs. (18)–(19), Figs. 8–9.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3854132.1/PMC3854132.1.xml -/
namespace BioProblems.Statements.StressInteractionIndices
noncomputable section

def classify (x y z : ℝ) := max x y / z
theorem nonvacuous : 0 < classify (2/3) (4/5) (7/9) := by norm_num [classify]

end
end BioProblems.Statements.StressInteractionIndices
