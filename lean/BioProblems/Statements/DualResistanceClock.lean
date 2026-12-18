import Mathlib

/- TrackBNine · Eqs. 1–2, 23–30
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12913912.1/PMC12913912.1.xml -/
namespace BioProblems.Statements.DualResistanceClock
noncomputable section

def margin (k cap : ℝ) := 1 - cap/k
def demand (g r a b : ℝ) := g*r - a - b

theorem nonvacuous : margin 2 1 = 1/2 ∧ demand (margin 2 1) 1 (1/8) (1/8) > 0 := by
  norm_num [margin,demand]

end
end BioProblems.Statements.DualResistanceClock
