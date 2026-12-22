import BioProblems.Statements.AllometricExposureCheck
open BioProblems.Statements.AllometricExposureCheck

namespace BioProblems.Proofs.AllometricExposureCheck

/- PMC10925492 · Final population pharmacokinetic model, CL/F and V/F, simulations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10925492/ -/
theorem solution_ratio (u : ℝ) (hu : 0 < u) :
    clAri u 1/clAri u 0 = 76/125 ∧
    (1/clAri u 1)/(1/clAri u 0) = 125/76 := by
  unfold clAri
  constructor <;> field_simp <;> norm_num
theorem solution_elimination (u : ℝ) (hu : 0 < u) :
    clAri u 0/volAri u = 69/(2135*u) := by
  unfold clAri volAri; field_simp; ring
theorem solution_scaling (u v : ℝ) (hu : 0 < u) (h : u < v) :
    u^4/clAri u 0 < v^4/clAri v 0 := by
  have hv : 0 < v := by linarith
  unfold clAri
  norm_num
  field_simp
  linarith

end BioProblems.Proofs.AllometricExposureCheck
