import Mathlib

namespace BioProblems.Statements.LidocaineBlockCycle

/- PMC8274935 · Eqs. (1)–(6), Fig. 6 and restitution discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC8274935/ -/
def step (a d p q x : ℝ) := q + d*(p+a*(x-p)-q)
noncomputable def fixed (a d p q : ℝ) := ((1-d)*q+(1-a)*d*p)/(1-a*d)
theorem nonvacuous : step (1/2) (1/2) 1 0 (1/3) = 1/3 := by norm_num [step]

end BioProblems.Statements.LidocaineBlockCycle
