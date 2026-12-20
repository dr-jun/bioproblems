import Mathlib

/- PBN intervention, Eqs. (3)–(16), Theorem 1 and tie rule.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC5270461.1/PMC5270461.1.xml -/
namespace BioProblems.Statements.PrognosisOccupancy
noncomputable section

def Mass {I : Type} [Fintype I] (v : I → ℝ) := ∑ i, v i
theorem nonvacuous : Mass (fun _ : Fin 2 => (1:ℝ)/2) = 1 := by
  norm_num [Mass,Fin.sum_univ_two]

end
end BioProblems.Statements.PrognosisOccupancy
