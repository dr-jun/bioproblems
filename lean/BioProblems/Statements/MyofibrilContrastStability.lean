import Mathlib

namespace BioProblems.Statements.MyofibrilContrastStability

/- PMC13574337 · Results, Fig. 4C, equations (1)–(7), force–velocity interpretation · https://pmc.ncbi.nlm.nih.gov/articles/PMC13574337/ -/
noncomputable def force (c b f g d v : ℝ) := c*(b*v+f*v^2+g*v^3)-d*v
theorem nonvacuous : ∃ c d k u : ℝ, 0 < c ∧ 0 < d ∧ 0 < k ∧ 0 < u ∧ c*(-2)-d < 0 :=
  ⟨1,1,1,1,by norm_num⟩

end BioProblems.Statements.MyofibrilContrastStability
