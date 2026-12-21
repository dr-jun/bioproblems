import Mathlib

namespace BioProblems.Statements.CaspaseRecurrentGate

/- PMC4771203 · Fig. 3C, S1 Text Table C p. 7, S1 Code complete and modular apoptotic models · https://pmc.ncbi.nlm.nih.gov/articles/PMC4771203/ -/
noncomputable def switch (a b x : ℝ) := (a+b*x^2)*(1-x)-x
theorem nonvacuous : switch 0 (100/3) 0=0 ∧ switch 0 (100/3) (1/2)>0 := by
  norm_num [switch]

end BioProblems.Statements.CaspaseRecurrentGate
