import Mathlib

namespace BioProblems.Statements.ReceiverResistanceSplit

/- PMC12958299 · Eqs. 1–18, reduced-resistances model · https://pmc.ncbi.nlm.nih.gov/articles/PMC12958299/ -/
noncomputable def perm (a b h : ℝ) := h/(a*h+b)
theorem nonvacuous : perm 2 3 2 = 2/7 := by norm_num [perm]

end BioProblems.Statements.ReceiverResistanceSplit
