import Mathlib

namespace BioProblems.Statements.IronCommitmentBalance

/- Methods, model development Eqs. (1)–(29), baseline steady-state equations (22)–(29)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12171892.1/PMC12171892.1.xml -/

noncomputable def platelet (K M E F : ℝ) := M*K/(M+E*F)
noncomputable def erythroid (K M E F : ℝ) := E*F*K/(M+E*F)
theorem nonvacuous : platelet 2 1 1 1=1 ∧ erythroid 2 1 1 1=1 := by
  norm_num [platelet,erythroid]

end BioProblems.Statements.IronCommitmentBalance
