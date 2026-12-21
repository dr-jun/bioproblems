import Mathlib

namespace BioProblems.Statements.LineageDelayFeedback

/- Methods, modelling chimerism in seven lineages and coefficient of variation in linear and feedback compartments
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13278965.1/PMC13278965.1.xml -/

noncomputable def downstream (u d x E : ℝ) := u+(d-u-u*x)*E
noncomputable def sensitivity (k g p : ℝ) := (k*p-g)/(2*k*p-g)
theorem nonvacuous : downstream 1 0 0 1=0 := by norm_num [downstream]

end BioProblems.Statements.LineageDelayFeedback
