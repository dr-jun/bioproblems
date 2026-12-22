import Mathlib

namespace BioProblems.Statements.TumorCycleDesynchrony

/- PMC10313040 · Eqs. (1)–(5), Figs. 2–3, S2–S4 and period variability · https://pmc.ncbi.nlm.nih.gov/articles/PMC10313040/ -/
noncomputable def spread (hi lo : ℝ) := hi-lo
noncomputable def center (p e : ℝ) := (2*p+e)/3
noncomputable def mid (p e : ℝ) := 2*(p+e)/3
noncomputable def dna (a t m : ℝ) := a*(1+1/(1+Real.exp (-24*(t-m))))

theorem nonvacuous : 0 < (24:ℝ)+3 ∧ center 24 3 = 17 ∧ mid 24 3 = 18 := by
  norm_num [center,mid]

end BioProblems.Statements.TumorCycleDesynchrony
