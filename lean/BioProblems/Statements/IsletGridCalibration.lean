import Mathlib

namespace BioProblems.Statements.IsletGridCalibration

/- Methods, Ising energy model and resolution scaling Eqs. (1)–(12), prostate data
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12458594.2/PMC12458594.2.xml -/

noncomputable def speedRatio (scale fac timeRatio : ℝ) := scale*fac/timeRatio
theorem nonvacuous : speedRatio 1 1 1=1 := by norm_num [speedRatio]

end BioProblems.Statements.IsletGridCalibration
