import Mathlib

/- Eqs. (1)–(16), optimal control section after Fig. 4, integral with fourth power and 28-day horizon.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10101497.1/PMC10101497.1.xml -/
namespace BioProblems.Statements.StrictPeakPenalty
noncomputable section

def better (p : ℝ → ℝ) (m r : ℝ) :=
  0 < r ∧ r < 1 ∧ p r < 5 ∧ r*m < m

theorem nonvacuous : better (fun r => 6-2*r) 1 (3/4) := by norm_num [better]

end
end BioProblems.Statements.StrictPeakPenalty
