import Mathlib

namespace BioProblems.Statements.CsfDepotRecovery

/- PMC3507764, (3)–(9), Fig. 3 and Discussion
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3507764.1/PMC3507764.1.xml -/

/-- Cumulative recovery from an isolated depot, including the zero-dose endpoint. -/
noncomputable def recovered (k K V x : ℝ) :=
  x - V/k * (Real.log (k*(K+x)+V)-Real.log (k*K+V))

theorem nonvacuous : recovered 1 1 1 0 = 0 := by simp [recovered]

end BioProblems.Statements.CsfDepotRecovery
