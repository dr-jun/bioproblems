import Mathlib

namespace BioProblems.Statements.RegorafenibCovariateContrast

/- PMC6662550, Eqs. (1)–(4), Table 3, Fig. 3 and covariate analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC6662550/ -/
noncomputable def covariate (p a b i j : ℝ) := p*(1+a*i)*(1+b*j)
theorem nonvacuous : covariate 1 (234/100) (569/100) 1 1=223446/10000 := by norm_num [covariate]

end BioProblems.Statements.RegorafenibCovariateContrast
