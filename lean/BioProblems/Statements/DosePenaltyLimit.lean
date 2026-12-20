import Mathlib

/- Eqs. (1)–(11) and Penalty methods, fixed finite coefficient versus limit.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11579100.1/PMC11579100.1.xml -/
namespace BioProblems.Statements.DosePenaltyLimit
noncomputable section

def penal (r x : ℝ) := 1-x+r*x^2/6
theorem nonvacuous : penal 6 (1/2) < penal 6 0 ∧ (0:ℝ) < 1/2 := by norm_num [penal]

end
end BioProblems.Statements.DosePenaltyLimit
