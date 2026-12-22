import Mathlib

namespace BioProblems.Statements.CrizotinibPreference

/- PMC4683072 · Eqs. (1)–(5), Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4683072/ -/
noncomputable def parts (a b c d e : ℝ) := a+b+c+d+e

theorem nonvacuous : parts (-15417) (-4643) (-641) 16717 1507 = -2477 := by
  norm_num [parts]

end BioProblems.Statements.CrizotinibPreference
