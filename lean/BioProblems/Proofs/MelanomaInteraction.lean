import BioProblems.Statements.MelanomaInteraction
open BioProblems.Statements.MelanomaInteraction

namespace BioProblems.Proofs.MelanomaInteraction

/- PMC10496669, E1–E4 and the core and extended networks · https://doi.org/10.1136/jitc-2023-006766 -/
theorem solution_interaction (x y l m : ℝ) (hx : 0≤x) (hy : 0≤y) :
    shifted x l * shifted y m - shifted x l - shifted y m + 1 =
    (l-1)*(m-1)*x*y/((1+x)*(1+y)) := by
  unfold shifted
  field_simp
  ring
theorem solution_fold (a b c d : ℝ) : (a*b)*(c*d)=(a*d)*(c*b) := by ring

end BioProblems.Proofs.MelanomaInteraction
