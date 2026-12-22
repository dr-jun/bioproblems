import Mathlib

namespace BioProblems.Statements.SkinFluxBalance

/- PMC13038671 · Dermal model Eqs. (1)–(5), Figs. 5–7, Tables 2–4 -/
noncomputable def faceFlux (p q r a b : ℝ) := p*q*(r*a-b)/(p+r*q)
theorem nonvacuous : faceFlux 1 1 1 1 0=1/2 := by norm_num [faceFlux]

end BioProblems.Statements.SkinFluxBalance
