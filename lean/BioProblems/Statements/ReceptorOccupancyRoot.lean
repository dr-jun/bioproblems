import Mathlib

namespace BioProblems.Statements.ReceptorOccupancyRoot

/- PMC9897460 · Fluorescence anisotropy, binding fits and mutant free energy equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC9897460/ -/
def balance (k l t c : ℝ) : Prop := (l-c)*(t-c)=k*c
theorem nonvacuous : balance 2 2 3 1 ∧ balance 2 2 3 6 := by norm_num [balance]

end BioProblems.Statements.ReceptorOccupancyRoot
