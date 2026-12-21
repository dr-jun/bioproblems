import Mathlib

namespace BioProblems.Statements.LeukaemiaPersistence

/- PMC11734627, Eqs 2.1–2.2, Table 1, Figs. 7–8 · https://doi.org/10.1098/rsos.241202 -/
def misses (a b c : Bool) :=
  (if a then 25 else 4)+(if b then 20 else 20)+(if c then 14 else 26)
theorem nonvacuous : misses false false true = 38 := by rfl

end BioProblems.Statements.LeukaemiaPersistence
