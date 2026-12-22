import Mathlib

namespace BioProblems.Statements.SkinCohesionDebonding

/- PMC6562193, Drying stress profiles and Corneocyte cohesion tests, Eqs. (1)–(3) · https://pmc.ncbi.nlm.nih.gov/articles/PMC6562193/ -/
noncomputable def fracture (p a h b e : ℝ) := 12*p^2*(a+16*h/25)^2/(e*b^2*h^3)
theorem nonvacuous : fracture 1 (9/25) 1 1 1=12 := by norm_num [fracture]

end BioProblems.Statements.SkinCohesionDebonding
