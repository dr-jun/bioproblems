import Mathlib

namespace BioProblems.Statements.TafamidisTurnoverBalance

/- PMC13029652 · QSP model (1)–(11), Appendix A (A1) · https://pmc.ncbi.nlm.nih.gov/articles/PMC13029652/ -/
noncomputable def turnover (g e u : ℝ) := g*(1+u)/(g+e*u)
theorem nonvacuous : turnover 133 67 1 = 133/100 := by norm_num [turnover]

end BioProblems.Statements.TafamidisTurnoverBalance
