import Mathlib

namespace BioProblems.Statements.ClonalFitnessClock

/- Development of PACER, Estimation of passenger mutation rate, clone fitness and age, Extended Data
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10360040.1/PMC10360040.1.xml -/

noncomputable def meanCount (m T s t a : ℝ) := m*T+s*(t-T)+a
theorem nonvacuous : meanCount 1 20 2 60 0 = 100 ∧ (20:ℝ) < 60 := by
  norm_num [meanCount]

end BioProblems.Statements.ClonalFitnessClock
