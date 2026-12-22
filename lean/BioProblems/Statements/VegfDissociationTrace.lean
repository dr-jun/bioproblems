import Mathlib

namespace BioProblems.Statements.VegfDissociationTrace

/- PMC6262836 · Surface plasmon resonance, Eqs. 1–4, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6262836/ -/
noncomputable def wash (b r d t : ℝ) := b + (r-b)*Real.exp (-(d*t))
noncomputable def printed (b r d t : ℝ) := b + r*Real.exp (d*t)
theorem nonvacuous : wash 1 2 1 0 = 2 := by norm_num [wash]

end BioProblems.Statements.VegfDissociationTrace
