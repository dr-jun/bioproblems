import Mathlib

namespace BioProblems.Statements.BasalLineageCubic

/- PMC9729105 · Fig. 3, Fig. 4h, Supplementary Fig. 9b, Cdkn1b cubic linear models · https://pmc.ncbi.nlm.nih.gov/articles/PMC9729105/ -/
noncomputable def cubic (a b c d t : ℝ) := a+b*t+c*t^2+d*t^3
theorem nonvacuous : cubic 0 2 (-3) 1 0=0 ∧ cubic 0 2 (-3) 1 1=0 ∧
    cubic 0 2 (-3) 1 2=0 ∧ cubic 0 2 (-3) 1 3=6 := by norm_num [cubic]

end BioProblems.Statements.BasalLineageCubic
