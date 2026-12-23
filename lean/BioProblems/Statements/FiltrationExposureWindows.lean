import Mathlib

namespace BioProblems.Statements.FiltrationExposureWindows

/- PMC8614878 · Eqs 1–8, Table 2, Monte Carlo simulation and Fig 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8614878/ -/
def reaches (low high cl d : ℝ) : Prop := low*cl ≤ d ∧ d ≤ high*cl

theorem nonvacuous : reaches 400 600 1 600 ∧ reaches 400 600 (3/2) 600 := by
  norm_num [reaches]

end BioProblems.Statements.FiltrationExposureWindows
