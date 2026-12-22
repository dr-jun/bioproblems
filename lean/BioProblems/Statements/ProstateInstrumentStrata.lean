import Mathlib

namespace BioProblems.Statements.ProstateInstrumentStrata

/- PMC3361681 · Statistical Analyses, latent probit equations, Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3361681/ -/
noncomputable def pop (a n d u v x y : ℝ) := d + a*(u-x) + n*(y-v)

theorem nonvacuous : ∃ a c n : ℝ, 0 < a ∧ 0 < n ∧ 0 < c ∧ a+c+n = 1 :=
  ⟨1/4,1/2,1/4,by norm_num⟩

end BioProblems.Statements.ProstateInstrumentStrata
