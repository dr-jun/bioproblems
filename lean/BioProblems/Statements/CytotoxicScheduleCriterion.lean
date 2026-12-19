import Mathlib

/- Equations 1–8, Selection between MTD and LDHF, Figs. 4–6
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6505692.1/PMC6505692.1.xml -/
namespace BioProblems.Statements.CytotoxicScheduleCriterion
noncomputable section

def diffKill (z w d : ℝ) := z/(1+z)-d*z/(w+z)
def gate (z w d : ℝ) := (1-d)*z+w-d

theorem nonvacuous : diffKill 1 (1/4) (1/2) > 0 ∧ diffKill (1/16) (1/4) (1/2) < 0 := by
  norm_num [diffKill]

end
end BioProblems.Statements.CytotoxicScheduleCriterion
