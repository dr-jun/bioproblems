import Mathlib

namespace BioProblems.Statements.CabozantinibEndpointAudit

/- PMC8645912, Pharmacokinetic analysis, Results and Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8645912/ -/
def roundsTo (i n t : ℕ) : Prop := (2*t-1)*n ≤ 2000*i ∧ 2000*i < (2*t+1)*n
theorem nonvacuous : roundsTo 27 42 643 := by unfold roundsTo;omega

end BioProblems.Statements.CabozantinibEndpointAudit
