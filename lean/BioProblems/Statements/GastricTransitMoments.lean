import Mathlib

namespace BioProblems.Statements.GastricTransitMoments

/- PMC9608908 · Eqs. (1)–(4), Results 3.2, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9608908/ -/
noncomputable def moment (t v c : ℝ) := t+v/c
theorem nonvacuous : moment (1.9*0.27) 22.1 16.7 < moment 1.9 22.1 16.7 := by
  norm_num [moment]

end BioProblems.Statements.GastricTransitMoments
