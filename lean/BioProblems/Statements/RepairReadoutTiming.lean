import Mathlib

namespace BioProblems.Statements.RepairReadoutTiming

/- PMC10036098 · Clonogenic assay, Table 1, Figs. 4–5, reported 12 h regression equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10036098/ -/
noncomputable def logSurv (a b D : ℝ) := -a*D-b*D^2
theorem nonvacuous : logSurv (-23/1000) (89/1000) 2 = -31/100 ∧
    logSurv (23/100) (56/1000) 2 = -171/250 := by norm_num [logSurv]

end BioProblems.Statements.RepairReadoutTiming
