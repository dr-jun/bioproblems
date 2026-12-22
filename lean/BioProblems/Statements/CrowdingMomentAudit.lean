import Mathlib

namespace BioProblems.Statements.CrowdingMomentAudit

/- PMC12806026 · Fig. 1, Eqs. (1)–(2), (10)–(11), first moments · https://pmc.ncbi.nlm.nih.gov/articles/PMC12806026/ -/
noncomputable def bad (c n S : ℝ) := c*(S-n)*S
noncomputable def good (c S : ℝ) := c*S*(S-1)
theorem nonvacuous : bad 1 3 1 = -2 ∧ good 1 1 = 0 := by norm_num [bad,good]

end BioProblems.Statements.CrowdingMomentAudit
