import Mathlib

namespace BioProblems.Statements.OxaliplatinTail

/- PMC11968489 · Pharmacokinetic analysis (C24h/kel and ln2/kel), Table 1, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11968489/ -/
noncomputable def total (a c k : ℝ) := a+c/k

theorem nonvacuous : total 1 1 1 = 2 := by norm_num [total]

end BioProblems.Statements.OxaliplatinTail
