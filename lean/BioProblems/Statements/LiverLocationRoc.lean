import Mathlib

namespace BioProblems.Statements.LiverLocationRoc

/- PMC5643269 · Fig. 1, Tables 2–3 and ROC thresholds · https://pmc.ncbi.nlm.nih.gov/articles/PMC5643269/ -/
noncomputable def loc (x width : ℝ) := x/width
theorem nonvacuous : loc 4 5 = 0.8 := by norm_num [loc]

end BioProblems.Statements.LiverLocationRoc
