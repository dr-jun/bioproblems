import BioProblems.Statements.ProstateBasinMass
open BioProblems.Statements.ProstateBasinMass

namespace BioProblems.Proofs.ProstateBasinMass

/- PMC5693902 · Eqs. (3)–(7), (9)–(18), Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5693902/ -/
theorem solution_stretch (x : ℝ) (hx : 0 < x) : well (2*x)=well (-x) := by
  rw [well, well, if_neg (by linarith : ¬ 2*x ≤ 0), if_pos (by linarith : -x ≤ 0)]
  ring
theorem solution_basin (m : ℝ) (hm : 0 < m) : 2*m/m=2 ∧ m < 2*m := by
  constructor
  · field_simp
  · linarith
theorem solution_lyapunov (d e q x y : ℝ) :
    x*(-d*x-q*y)+y*(q*x-e*y)= -d*x^2-e*y^2 := by ring
theorem solution_action (d q x u : ℝ) (hd : 0 < d) :
    ((u+d*x+q)^2-(u-d*x+q)^2)/(4*d) = u*x+q*x := by
  field_simp
  ring
theorem solution_rotation (q x y : ℝ) : q*y*x+(-q*x)*y=0 := by ring

end BioProblems.Proofs.ProstateBasinMass
