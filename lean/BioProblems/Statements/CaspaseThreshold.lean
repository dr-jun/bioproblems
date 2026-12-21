import Mathlib

namespace BioProblems.Statements.CaspaseThreshold

/- PMC4461398, EQ1–2, Fig 1D, Methods m1–m2 · https://doi.org/10.15252/msb.20145584 -/
def peak (k t lag : ℝ) := 2*k*max (t-lag) 0
theorem nonvacuous : peak 1 4 1 = 6 := by norm_num [peak]

end BioProblems.Statements.CaspaseThreshold
