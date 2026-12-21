import Mathlib

namespace BioProblems.Statements.FamilyFrailtyPosterior

/- PMC3963469 · §§3.1–3.2, Models 1–2, posterior formulas before and after Eqs. 3–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3963469/ -/
noncomputable def post (a b : ℝ) := a/(a+b)
theorem nonvacuous : post (1/8) (1/8)=1/2 := by norm_num [post]

end BioProblems.Statements.FamilyFrailtyPosterior
