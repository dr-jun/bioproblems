import Mathlib

namespace BioProblems.Statements.NecrosisWave

/- Sections 3–4, thm:3.1, thm:3.2, eq:46, dRdt, invitrothm and invivothm · https://arxiv.org/abs/2309.00065 -/
noncomputable def rimPressure (a L x : ℝ) := (a^2*x^2 - (x-(1-a)*L)^2)/2
theorem nonvacuous : rimPressure (1/2) 2 1 = 1/8 := by norm_num [rimPressure]

end BioProblems.Statements.NecrosisWave
