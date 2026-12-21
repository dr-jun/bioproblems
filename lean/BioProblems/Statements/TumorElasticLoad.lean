import Mathlib

namespace BioProblems.Statements.TumorElasticLoad

/- PMC11643224, Eq. 15, Fig. 8 and Eqs. 63–66, incompressible β=0 · https://pubmed.ncbi.nlm.nih.gov/39679269/ -/
noncomputable def loadLoss (q : ℝ) := (1/q^2+2*q-3)/2+2/3*(1/q^2-q)
theorem nonvacuous : loadLoss (1/2)=10/3 := by norm_num [loadLoss]

end BioProblems.Statements.TumorElasticLoad
