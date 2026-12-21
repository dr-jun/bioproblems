import Mathlib

namespace BioProblems.Statements.EmbryoFateCoupling

/- PMC12327801, Eqs 1–3, Figs 3–4, synthetic embryos and fusion · https://doi.org/10.1242/dev.204717 -/
def mismatch (p : ℝ) := 2*p*(1-p)
theorem nonvacuous : mismatch (1/2)=1/2 := by norm_num [mismatch]

end BioProblems.Statements.EmbryoFateCoupling
