import Mathlib

namespace BioProblems.Statements.MelanomaMixtureReadout

/- PMC6838387 · Mathematical model for personalized adaptive xenograft treatment, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6838387/ -/
noncomputable def rate (s r u v a b : ℝ) :=
  (u*s-a*s+b*r)+(v*r+a*s-b*r)
theorem nonvacuous : rate 2 3 (-1) 1 1 2=1 := by norm_num [rate]

end BioProblems.Statements.MelanomaMixtureReadout
