import Mathlib

namespace BioProblems.Statements.LungControlRankEquivalence

/- PMC11788688 · Tables 1, 3–5, Fig. 2 and discrimination analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC11788688/ -/
noncomputable def g (x : ℝ) := (x+1)/80
noncomputable def s (x : ℝ) := (10*x+602)/1133
noncomputable def o (x l : ℝ) := (x-10*l)/31
noncomputable def score (x y : ℝ) := if x>y then (1:ℝ) else if x=y then 1/2 else 0
theorem nonvacuous : g 100 < g 110 ∧ o 110 3 < o 100 1 := by norm_num [g,o]

end BioProblems.Statements.LungControlRankEquivalence
