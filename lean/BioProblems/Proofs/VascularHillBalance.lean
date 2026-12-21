import BioProblems.Statements.VascularHillBalance
open BioProblems.Statements.VascularHillBalance

namespace BioProblems.Proofs.VascularHillBalance

/- PMC6445957, Eq 1, Figs 4–5, Dll4 threshold and receptor transcription · https://doi.org/10.3389/fphys.2019.00288 -/
theorem solution_counter : response 2 1 ≠ 1/2 ∧ response 2 1=3/4 := by norm_num [response]
theorem solution_midpoint (a : ℝ) : response a 1=(1/a+1)/2 := by unfold response;norm_num
theorem solution_half (a x : ℝ) (hx : 0≤x) :
    response a x=1/2 ↔ x=1-2/a := by
  rw [response,div_eq_iff (by positivity),show (2:ℝ)/a=2*(1/a) by ring]
  constructor <;> intro h <;> linarith
theorem solution_sprout (a x t : ℝ) (hx : 0≤x) (ht : t<1) :
    t<response a x ↔ (t-1/a)/(1-t)<x := by
  rw [response,lt_div_iff₀ (by positivity),div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.VascularHillBalance
