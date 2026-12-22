import Mathlib

namespace BioProblems.Statements.MidazolamMassScaling

/- PMC12075740 · §2.2, Table 2, supplemental equations S1–S2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12075740/ -/
/-- u is the fourth root of the positive weight ratio, r the positive random multiplier. -/
noncomputable def cl (c u r : ℝ) := c*u^3*r
noncomputable def mass (u : ℝ) := 70*u^4

theorem nonvacuous : mass 1=70 ∧ cl (149/10) 1 1=149/10 ∧ 0 < cl (149/10) 2 1 := by
  norm_num [cl,mass]

end BioProblems.Statements.MidazolamMassScaling
