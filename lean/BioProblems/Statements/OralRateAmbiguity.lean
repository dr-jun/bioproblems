import Mathlib

/- Models based solely on oral data, Eqs. (1)–(9), Bateman and IG input, Discussion.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10547630.1/PMC10547630.1.xml -/
namespace BioProblems.Statements.OralRateAmbiguity
noncomputable section

def oral (a b k t : ℝ) := k*(Real.exp (-b*t) - Real.exp (-a*t))
theorem nonvacuous : oral 2 1 2 0 = 0 ∧ (1:ℝ)/2 ≠ 1/1 := by norm_num [oral]

end
end BioProblems.Statements.OralRateAmbiguity
