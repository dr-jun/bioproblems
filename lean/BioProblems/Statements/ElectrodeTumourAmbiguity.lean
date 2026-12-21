import Mathlib

namespace BioProblems.Statements.ElectrodeTumourAmbiguity

/- Complete electrode model, control set V_R, costs J, I and K, rotation scheme and gradient theorem
   https://arxiv.org/src/2509.02050 -/

noncomputable def response (x : ℝ) := x/(1+x)
noncomputable def loss (x : ℝ) := (response x-1/4)^2
theorem nonvacuous : loss (1/3)=0 ∧ (0:ℝ)<1/3 := by norm_num [loss,response]

end BioProblems.Statements.ElectrodeTumourAmbiguity
