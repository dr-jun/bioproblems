import BioProblems.Statements.PthClearanceEnvelope
open BioProblems.Statements.PthClearanceEnvelope

namespace BioProblems.Proofs.PthClearanceEnvelope

/- PMC9289454 · Final population model, displayed V/F and CL/F, Tables 3–4 and Fig. 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9289454/ -/
theorem solution_exchange (a h p d : ℝ) : expo (a+d) h (p-d) = expo a h p := by
  unfold expo
  ring
theorem solution_combined (a h p a' h' p' : ℝ) :
    expo a' h' p'-expo a h p=22*((a'-a)+(p'-p))+35*(h'-h) := by unfold expo; ring
theorem solution_extrema (a h p a' h' p' : ℝ) (u : a ≤ a') (v : h ≤ h')
    (w : p ≤ p') : expo a h p ≤ expo a' h' p' := by unfold expo; linarith
theorem solution_slope (a h p p' : ℝ) (w : p < p') :
    Real.exp (-expo a h p'/100) < Real.exp (-expo a h p/100) := by
  rw [Real.exp_lt_exp]
  unfold expo
  linarith
theorem solution_pth_inverse (a h p c : ℝ) (e : expo a h p=c) :
    p=(c-35*h)/22-a := by unfold expo at e; linarith
theorem solution_uncertain (a h p n z : ℝ) :
    n-expo a h p/100 = (n+22*z/100)-expo a h (p+z)/100 := by unfold expo; ring

end BioProblems.Proofs.PthClearanceEnvelope
