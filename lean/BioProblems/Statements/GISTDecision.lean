import Mathlib

/- TrackBNine · Eqs. 1–16 and Table 2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6542538.1/PMC6542538.1.xml -/
namespace BioProblems.Statements.GISTDecision
noncomputable section

def drift (q a m p r d e w : ℝ) := q - (a+m)*((1-w)*d*p+w*e*(p+r))
def gain (a m p r d e : ℝ) := (a+m)*(e*(p+r)-d*p)

theorem nonvacuous : gain 0 1 1 1 1 (1/4) < 0 ∧ 0 < gain 0 1 1 1 1 1 := by
  norm_num [gain]

end
end BioProblems.Statements.GISTDecision
