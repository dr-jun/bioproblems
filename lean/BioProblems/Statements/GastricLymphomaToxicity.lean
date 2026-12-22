import Mathlib

namespace BioProblems.Statements.GastricLymphomaToxicity

/- PMC8003236 · §§2.3–2.6, Eqs. (1)–(4), §3.3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8003236/ -/
open MeasureTheory Set
noncomputable def normFactor := Real.sqrt (2*Real.pi)
noncomputable def tail (t : ℝ) :=
  (∫ x in Set.Ioi t, Real.exp (-(1/2:ℝ)*x^2)) / normFactor
noncomputable def corrected (t : ℝ) := 1 - tail t
theorem nonvacuous : 0 < normFactor := by unfold normFactor; positivity

end BioProblems.Statements.GastricLymphomaToxicity
