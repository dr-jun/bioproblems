import Mathlib

namespace BioProblems.Statements.CystineExposureEnvelope

/- PMC8572678 · Response factor (ufd1), Fig. 3 and Table 2, tissue distribution · https://pmc.ncbi.nlm.nih.gov/articles/PMC8572678/ -/
theorem nonvacuous : ∃ a b u f c : ℝ, 0<a ∧ 0<u ∧ 0<f ∧ 0<c ∧ a*c=u*f-b :=
  ⟨2,1,3,1,1,by norm_num⟩

end BioProblems.Statements.CystineExposureEnvelope
