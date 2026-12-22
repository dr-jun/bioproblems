import Mathlib

namespace BioProblems.Statements.TumorSourceSeparation

/- PMC2835777 · Eqs. (1)–(4), Figs. 1–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2835777/ -/
noncomputable def first (x g q : ℝ) := (g-q)*x
noncomputable def second (x y d q : ℝ) := q*x+d*y
noncomputable def curve (x y g d q : ℝ) := g*first x g q+d*second x y d q
theorem nonvacuous : curve 1 1 1 2 1 = 6 ∧ curve 1 1 1 2 0 = 5 := by
  norm_num [curve,first,second]

end BioProblems.Statements.TumorSourceSeparation
