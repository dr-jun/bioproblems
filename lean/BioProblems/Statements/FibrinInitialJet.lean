import Mathlib

namespace BioProblems.Statements.FibrinInitialJet

/- PMC8237246, (1)–(20), parameter subset selection · https://pmc.ncbi.nlm.nih.gov/articles/PMC8237246/ -/
def balances (x y z w p q v : ℝ) : Prop :=
  -x-y+2*z-w+p+q=0 ∧ x+y-z+w+v=0
theorem nonvacuous : balances 0 0 0 (-1) (-1) 0 1 := by norm_num [balances]

end BioProblems.Statements.FibrinInitialJet
