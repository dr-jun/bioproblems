import Mathlib

namespace BioProblems.Statements.RegenerationDrift

/- PMC13824067 · Fig 4B–G, Fig 5, Wright–Fisher variance and statistical analysis · https://pmc-oa-opendata.s3.amazonaws.com/PMC13824067.1/PMC13824067.1.xml -/
noncomputable def diversity (p : ℝ) := p*(1-p)
theorem nonvacuous : diversity (1/2)/8 = 1/32 := by norm_num [diversity]

end BioProblems.Statements.RegenerationDrift
