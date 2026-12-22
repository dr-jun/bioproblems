import Mathlib

namespace BioProblems.Statements.StemLandscapePitchfork

/- PMC4136825 · Eq. (1), Figs. 1D, 3A–B, 4–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4136825/ -/
noncomputable def hill (x : ℝ) := x^4/(1+x^4)
noncomputable def rhs (A b x y : ℝ) := A*hill x+b*(1-hill y)-x

theorem nonvacuous : rhs 1 1 1 1 = 0 := by norm_num [rhs, hill]

end BioProblems.Statements.StemLandscapePitchfork
