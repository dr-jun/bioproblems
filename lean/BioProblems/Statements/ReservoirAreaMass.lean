import Mathlib

namespace BioProblems.Statements.ReservoirAreaMass

/- PMC9610229 · Eqs. 1–4, Figs. 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9610229/ -/
noncomputable def flux (D k C L : ℝ) := D*k*C/L
noncomputable def mass (A D k C L t : ℝ) := A*flux D k C L*t

theorem nonvacuous : mass 2 1 1 1 1 1 = 2 := by norm_num [mass,flux]

end BioProblems.Statements.ReservoirAreaMass
