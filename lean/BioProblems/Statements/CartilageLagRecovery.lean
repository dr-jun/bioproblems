import Mathlib

namespace BioProblems.Statements.CartilageLagRecovery

/- PMC7412864 · Drug uptake and diffusion measurements, equations (1)–(4) in ugt1, ugt2, ugt4, ugt6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7412864/ -/
noncomputable def signal (k l t : ℝ) := k*max (t-l) 0
theorem nonvacuous : ∃ a b : ℝ, 0 < a ∧ a < b ∧ signal 2 1 a=2 ∧ signal 2 1 b=4 :=
  ⟨2,3,by norm_num [signal]⟩

end BioProblems.Statements.CartilageLagRecovery
