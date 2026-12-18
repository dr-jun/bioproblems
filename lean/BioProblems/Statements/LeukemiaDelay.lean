import Mathlib

/- TrackBNine · Eqs. 1–5 and 18–19, Prop. 1–3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13511911.1/PMC13511911.1.xml -/
namespace BioProblems.Statements.LeukemiaDelay
noncomputable section

def reward (a l u : ℝ) := l*u-a*u^2
def dose (a l : ℝ) := min 1 (max 0 (l/(2*a)))
def damp (w k : ℝ) := 1-w+w*k

theorem nonvacuous : dose 1 1 = 1/2 ∧ (1/2:ℝ) < 2/(1+2) ∧ 1 < damp (1/2) 2 := by
  norm_num [dose,damp]

end
end BioProblems.Statements.LeukemiaDelay
