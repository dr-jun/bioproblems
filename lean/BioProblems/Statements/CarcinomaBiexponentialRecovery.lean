import Mathlib

namespace BioProblems.Statements.CarcinomaBiexponentialRecovery

/- PMC6533572, Eq. (3), Eqs. (4)–(6), Tables 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6533572/ -/
noncomputable def sample (a b x y : ℝ) (n : ℕ) := a*x^n+b*y^n
theorem nonvacuous : sample 1 1 (1/2) (1/4) 1=3/4 := by norm_num [sample]

end BioProblems.Statements.CarcinomaBiexponentialRecovery
