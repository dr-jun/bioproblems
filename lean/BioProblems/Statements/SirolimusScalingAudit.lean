import Mathlib

namespace BioProblems.Statements.SirolimusScalingAudit

/- PMC3660960 · Pharmacokinetic analysis, Statistical analysis, Table 2 and Figure 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3660960/ -/
noncomputable def score (q : ℝ) := 42*q/(1-q)
noncomputable def scaled (c s a : ℝ) := c*(a/s)^3

theorem nonvacuous : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ score q = 14 :=
  ⟨1/4,by norm_num [score]⟩

end BioProblems.Statements.SirolimusScalingAudit
