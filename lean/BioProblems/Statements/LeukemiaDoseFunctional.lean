import Mathlib

/- Eqs. (1)–(21), §§3.3–4, CT4TD scenarios (i) and (ii)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7270334.1/PMC7270334.1.xml -/
namespace BioProblems.Statements.LeukemiaDoseFunctional
noncomputable section

def loss (x target G : ℝ) := if x < target then G else |x-target|
def tail (lam tau gamma a b p q : ℝ) :=
  b*q + gamma*a*(p-q)/(lam-tau)

theorem nonvacuous : (0:ℝ) < 1 ∧ loss 0 1 2 = 2 ∧ loss 1 1 2 = 0 ∧
    tail (-1) (-2) 1 1 0 1 1 = 0 := by norm_num [loss, tail]

end
end BioProblems.Statements.LeukemiaDoseFunctional
