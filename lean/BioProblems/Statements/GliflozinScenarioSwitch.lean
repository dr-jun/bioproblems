import Mathlib

namespace BioProblems.Statements.GliflozinScenarioSwitch

/- PMC9240120 · Sensitivity analysis, Tables 6–8, Figs. 3–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9240120/ -/
def surplus (w h c : ℝ) := w*h-c

theorem nonvacuous : surplus 5000000 0.219 (-186227) = 1281227 := by norm_num [surplus]

end BioProblems.Statements.GliflozinScenarioSwitch
