import Mathlib

namespace BioProblems.Statements.MigrationFeedbackNullclines

/- PMC4667179 · Eq. 1 and input equation in Methods, Figs. 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4667179/ -/
noncomputable def drift (x T A d : ℝ) := T*A-(A+d)*x

theorem nonvacuous : drift 1 2 3 3 = 0 := by norm_num [drift]

end BioProblems.Statements.MigrationFeedbackNullclines
