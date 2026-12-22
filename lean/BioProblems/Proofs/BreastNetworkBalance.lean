import BioProblems.Statements.BreastNetworkBalance
open BioProblems.Statements.BreastNetworkBalance

namespace BioProblems.Proofs.BreastNetworkBalance

/- PMC10645512, Methods, influence matrix, team strength, RACIPE and BC · https://pmc.ncbi.nlm.nih.gov/articles/PMC10645512/ -/
theorem solution_bounds (p m : ℝ) (hp : 0 ≤ p) (hm : 0 ≤ m) (h : 0 < p+m) :
    -1 ≤ ratioWalk p m ∧ ratioWalk p m ≤ 1 := by
  unfold ratioWalk
  rw [le_div_iff₀ h,div_le_iff₀ h]
  constructor <;> linarith

theorem solution_fidelity (p m : ℝ) (h : 0 < p+m) :
    ratioWalk p m = 1 ↔ m=0 := by
  rw [ratioWalk,div_eq_iff h.ne']
  constructor <;> intro he <;> linarith

theorem solution_composition (a b c d : ℤ) :
    (a-b)*(c-d)=(a*c+b*d)-(a*d+b*c) ∧ (a+b)*(c+d)=a*c+b*d+(a*d+b*c) := by
  constructor <;> ring

theorem solution_BC_counter :
    (81:ℕ)>16 ∧ (16:ℕ)>1 ∧ (1090689768160:ℝ)/1342221667721 > 55/100 := by norm_num

theorem solution_BC_bound (s k f : ℝ) (hp : 1+s^2 ≤ k) (hf : 0 < f) :
    (1+s^2)/(k+f) < 1 := by
  rw [div_lt_iff₀ (by nlinarith [sq_nonneg s] : 0 < k+f)]
  linarith

theorem solution_no_walk : (0:ℝ)*1 = 0*0 ∧ (1:ℝ) ≠ 0 := by norm_num

end BioProblems.Proofs.BreastNetworkBalance
