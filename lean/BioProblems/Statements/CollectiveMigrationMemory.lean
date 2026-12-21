import Mathlib

namespace BioProblems.Statements.CollectiveMigrationMemory

/- PMC5460121, (1)–(4b), confluent migration and treatment comparisons
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5460121.1/PMC5460121.1.xml -/

/-- Distance response inside the interaction range, with z = exp(-a(r-rc)). -/
noncomputable def pairResponse (z : ℝ) := 2*(z^2-z)

theorem nonvacuous : pairResponse 1 = 0 ∧ pairResponse (1/2) = -1/2 := by
  norm_num [pairResponse]

end BioProblems.Statements.CollectiveMigrationMemory
