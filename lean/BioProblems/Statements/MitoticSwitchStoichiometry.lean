import Mathlib

namespace BioProblems.Statements.MitoticSwitchStoichiometry

/- PMC13578713, supplementary 41540_2026_766_MOESM1_ESM.pdf, §§1–3, pp. 2–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13578713/ -/
noncomputable def published (r1 r2 r3 r4 r5 r27 : ℝ) :=
  (r3+r27-r2-r5)+(r1+r2-r4-r27-r5)
theorem nonvacuous : published 0 0 1 0 0 0 = 1 := by norm_num [published]

end BioProblems.Statements.MitoticSwitchStoichiometry
