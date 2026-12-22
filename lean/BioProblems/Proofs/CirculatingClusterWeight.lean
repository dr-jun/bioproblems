import BioProblems.Statements.CirculatingClusterWeight
open BioProblems.Statements.CirculatingClusterWeight

namespace BioProblems.Proofs.CirculatingClusterWeight

/- PMC4369918 · Methods, predicted cluster viability, relative coordinates and motility · https://pmc.ncbi.nlm.nih.gov/articles/PMC4369918/ -/
theorem solution_monotone (p : ℝ) (hp : 0≤p) (hu : p≤1) : Monotone (viable p) := by
  intro a b h
  exact sub_le_sub_left (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-p) (by linarith) h) _
theorem solution_weight (u v a b : ℝ) (hu : 0<u) (hv : 0<v) :
    (2*u*a+3*v*b)/(2*u+3*v)-(u*a+v*b)/(u+v)=u*v*(b-a)/((2*u+3*v)*(u+v)) := by
  field_simp
  ring
theorem solution_strict (u v p : ℝ) (hu : 0<u) (hv : 0<v) (hp : 0<p) (hl : p<1) :
    (u*viable p 2+v*viable p 3)/(u+v) <
      (2*u*viable p 2+3*v*viable p 3)/(2*u+3*v) := by
  rw [← sub_pos,solution_weight u v _ _ hu hv]
  have h : viable p 3-viable p 2=p*(1-p)^2 := by unfold viable; ring
  rw [h]
  have := sub_pos.mpr hl
  positivity
theorem solution_bounds (p : ℝ) (hp : 0≤p) (hu : p≤1) : p ≤ viable p 2 ∧ viable p 2 ≤ 2*p := by
  unfold viable
  constructor <;> nlinarith
theorem solution_unequal : ((3/4:ℝ)+7/8)/2 ≠ (2*(3/4:ℝ)+3*(7/8))/5 := by norm_num
theorem solution_dist (a b c : ℝ) : (a-c)-(b-c) = a-b := by ring

end BioProblems.Proofs.CirculatingClusterWeight
