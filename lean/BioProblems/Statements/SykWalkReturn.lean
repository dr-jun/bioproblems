import Mathlib

namespace BioProblems.Statements.SykWalkReturn

/- PMC5376343 · Random walk transition, stationary equation and reweighted distance · https://pmc.ncbi.nlm.nih.gov/articles/PMC5376343/ -/
noncomputable def jump {ι : Type} [Fintype ι] (P : ι → ι → ℝ)
    (q : ℝ) (v x : ι → ℝ) (j : ι) :=
  q*v j + (1-q)*(∑ i, x i * P i j)

theorem nonvacuous : ∃ q : ℝ, 0 < q ∧ q < 1 := ⟨1/3,by norm_num⟩

end BioProblems.Statements.SykWalkReturn
