import Mathlib

namespace BioProblems.Statements.PaeoniflorinExposureAudit

/- PMC6713085 · Intestinal transport, metabolic stability, Table 1 and Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6713085/ -/
noncomputable def exposure (dose f cl : ℝ) := dose*f/cl
noncomputable def apparent (dose auc : ℝ) := dose/auc

theorem nonvacuous : exposure 20000 (1/2) 50 = 200 ∧ apparent 20000 200 = 100 := by
  norm_num [exposure,apparent]

end BioProblems.Statements.PaeoniflorinExposureAudit
