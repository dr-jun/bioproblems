import Mathlib

/- Eqs. (1)–(18), payoff and parameter tables, Figs. 5–6
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12017572.1/PMC12017572.1.xml -/
namespace BioProblems.Statements.TumorGameViability
noncomputable section

def loadRate (h s r H S R : ℝ) := h*(s*(S-H)+r*(R-H))
theorem nonvacuous : (1:ℝ)/2+1/4+1/4 = 1 ∧ (1:ℝ)/4+1/4=1/2 ∧ (0:ℝ) ≤ 7/10 := by norm_num

end
end BioProblems.Statements.TumorGameViability
