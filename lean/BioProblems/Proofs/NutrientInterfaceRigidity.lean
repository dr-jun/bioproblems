import BioProblems.Statements.NutrientInterfaceRigidity

open BioProblems.Statements.NutrientInterfaceRigidity

/- NewSystem, optimal growth theorem, blow-up limit, rigidity, joint blowup and equality of regular sets
   https://arxiv.org/src/2610.37144 -/
namespace BioProblems.Proofs.NutrientInterfaceRigidity
noncomputable section

theorem solution_degree (g b : ℝ) (hg : 0 < g) (hb : 0 < b) :
    2 < profileScale g b := by unfold profileScale; nlinarith
theorem solution_amplitude (a c : ℝ) (ha : 2 < a) :
    c/(a*(a-1))*a*(a-1)=c := by
  have h : 0 < a := by linarith
  have k : 0 < a-1 := by linarith
  field_simp
theorem solution_rigidity (a integral trace : ℝ) (ha : 2 < a)
    (hi : 0 ≤ integral) (ht : 0 ≤ trace) (he : (1-a)*integral=2*trace) :
    integral=0 := by nlinarith
theorem solution_source (g b : ℝ) : profileScale g b-2=g*b := by unfold profileScale; ring

end
end BioProblems.Proofs.NutrientInterfaceRigidity
