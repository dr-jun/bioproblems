import Mathlib

namespace BioProblems.Statements.TumourDamageFates

/- PMC10093226, Table S1 p. 2, sections 2.1, 3.2–3.7 and Figs. 2–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10093226/ -/
def arrestRule (sirt killer p inp : Bool) : Bool :=
  !sirt && !killer && (p || !inp)
theorem nonvacuous : arrestRule false false true true = true := rfl

end BioProblems.Statements.TumourDamageFates
