import Mathlib

namespace BioProblems.Statements.TumourReactionCriterion

/- PMC3256631 · §§3.1–3.2, Eqs. (9)–(30), Figs. 9–11, Conclusions · https://pmc.ncbi.nlm.nih.gov/articles/PMC3256631/ -/
noncomputable def host (b c : ℝ) := b*(9-b-4*c)/(2*(1+b))
noncomputable def organ (a : ℝ) := a*(9-a)/(2*(1+a))
noncomputable def tumour (a : ℝ) := (10-a)/9
noncomputable def step (x : ℝ) :=
  x*(20+77*x+112*x^2-17*x^3)/(36*(x+2)*(12+9*x-x^2))
theorem nonvacuous : host (7/3) 0=7/3 ∧ organ (7/3)=7/3 ∧ host (7/3) (1/7)=32/15 := by
  norm_num [host,organ]

end BioProblems.Statements.TumourReactionCriterion
