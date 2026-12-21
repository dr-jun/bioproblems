import Mathlib

namespace BioProblems.Statements.StemCellArrestTransfer

/- Methods, physiologically based kinetic model and sensitivity analysis, Eqs. (1)–(6), Fig. 2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4770280.1/PMC4770280.1.xml -/

noncomputable def totalKernel (q a r d z : ℝ) :=
  (z+r+d+a) / ((z+q+a)*(z+r+d)-a*r)
noncomputable def trapKernel (q a r d z : ℝ) :=
  a / ((z+q+a)*(z+r+d)-a*r)
theorem nonvacuous : totalKernel 1 1 4 3 1 = 9/20 := by norm_num [totalKernel]

end BioProblems.Statements.StemCellArrestTransfer
