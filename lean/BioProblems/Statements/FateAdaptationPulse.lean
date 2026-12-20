import Mathlib

namespace BioProblems.Statements.FateAdaptationPulse

/- PMC7562916, (1)–(6), Fig. 2–4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7562916.1/PMC7562916.1.xml -/

noncomputable def feedback (b x : ℝ) := (1-b+b*x)*x

noncomputable def delta (b R : ℝ) := (R+1)^2-4*R*(1+b)

theorem nonvacuous : delta 0 2 > 0 ∧ feedback 0 1 = 1 := by
  norm_num [delta, feedback]

end BioProblems.Statements.FateAdaptationPulse
