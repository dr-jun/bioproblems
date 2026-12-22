import Mathlib

namespace BioProblems.Statements.ZooClockDecay

/- PMC10321541 · STAR Methods, HES7 protein half-life, HES7 intron delay assay, Simulations of HES7 oscillations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10321541/ -/
def signal (a b r s : ℝ) (n : ℕ) := a*r^n + b*s^n

theorem nonvacuous : signal 2 1 (1/2) (1/4) 1 = 5/4 := by norm_num [signal]

end BioProblems.Statements.ZooClockDecay
