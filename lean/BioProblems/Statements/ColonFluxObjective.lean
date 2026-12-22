import Mathlib

namespace BioProblems.Statements.ColonFluxObjective

/- PMC8614794 · §§2.2–2.4, Eqs. (1)–(8) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8614794/ -/
noncomputable def blend (x y : ℝ) := ((x+y)/2+min x y)/2
noncomputable def priority (c d : ℝ) := (c+min c d)/2
noncomputable def energy {ι : Type} (I : Finset ι) (f : ι → ℝ) := ∑ i ∈ I, (f i)^2

theorem nonvacuous : blend (1/2) (1/2)=1/2 := by norm_num [blend]

end BioProblems.Statements.ColonFluxObjective
