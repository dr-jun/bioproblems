import Mathlib

/- Equations 1–5, clonal and fate analyses, Figs. 2–5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12475150.1/PMC12475150.1.xml -/
namespace BioProblems.Statements.EpidermalCloneConditioning
noncomputable section

def meanAlive (b d E : ℝ) := (b*E-d)/(b-d)
def survive (b d E : ℝ) := (b-d)*E/(b*E-d)

theorem nonvacuous : meanAlive 1 2 (1/2) = 3/2 ∧ survive 1 2 (1/2) = 1/3 := by
  norm_num [meanAlive,survive]

end
end BioProblems.Statements.EpidermalCloneConditioning
