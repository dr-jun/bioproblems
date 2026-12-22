import Mathlib

namespace BioProblems.Statements.IntestinalFluxReconstruction

/- PMC7007416 · Methods Equa, verapamil Table 1, epimer comparison · https://pmc.ncbi.nlm.nih.gov/articles/PMC7007416/ -/
theorem nonvacuous : ∃ a c v f p z : ℝ, 0 < a ∧ 0 < c ∧ 0 < v ∧ 0 < f ∧
    0 < p ∧ 0 < z ∧ v*1 + f*z = p*a*c := ⟨1,1,1,1,2,1,by norm_num⟩

end BioProblems.Statements.IntestinalFluxReconstruction
