import Mathlib

namespace BioProblems.Statements.StentFluxInterface

/- PMC2781163, Eqs. (4)–(7), boundary conditions and Figs. 1–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2781163/ -/
noncomputable def flux (v c d g : ℝ) := v*c-d*g
theorem nonvacuous : flux 2 3 1 4=2 := by norm_num [flux]

end BioProblems.Statements.StentFluxInterface
