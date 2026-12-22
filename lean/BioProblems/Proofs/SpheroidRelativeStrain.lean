import BioProblems.Statements.SpheroidRelativeStrain
open BioProblems.Statements.SpheroidRelativeStrain

namespace BioProblems.Proofs.SpheroidRelativeStrain

/- PMC10183055 · Calculation of λ, Dev and ΔDev, mechanical comparisons · https://pmc.ncbi.nlm.nih.gov/articles/PMC10183055/ -/
theorem solution_local (u r v : ℝ) (hu : u ≠ 0) (hr : 0 < r) :
    strainRatio u r v=r*(v-u)/(20*u) := by
  unfold strainRatio
  field_simp
theorem solution_average (a b c d : ℝ) (hb : 0 < b) (hd : 0 < d) :
    (a/b+c/d)/2-(a+c)/(b+d)=(d-b)*(a*d-b*c)/(2*b*d*(b+d)) := by
  field_simp
  ring
theorem solution_relative (p q x y : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hy : 0 < y) :
    (p/x)/(q/y)=(p/q)*(y/x) := by field_simp
theorem solution_compress (p x y : ℝ) (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) :
    dev (-(p/x)) (-(p/y))=100*(1-y/x) := by
  rw [dev,abs_neg,abs_of_pos (by positivity : 0 < p/y)]
  field_simp
  ring
theorem solution_bulk (p x y z : ℝ) (hp : 0 < p) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) :
    dev (-(p/x)) (-(p/z)) < dev (-(p/y)) (-(p/z)) ↔ x < y := by
  rw [solution_compress p x z hp hx hz,solution_compress p y z hp hy hz,
    mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 100),sub_lt_sub_iff_left,
    div_lt_div_iff₀ hy hx, mul_lt_mul_iff_right₀ hz]
theorem solution_change (x y : ℝ) (hx : x ≠ 0) :
    0 < (y-x)/|x| ↔ x < y := by
  rw [lt_div_iff₀ (abs_pos.mpr hx),zero_mul,sub_pos]
theorem solution_counter :
    ((1:ℝ)/1)/(1/2)=(2/2)/(3/6) ∧ (2:ℝ)/1 ≠ 6/2 ∧
    ((1:ℝ)/1+6/3)/2 ≠ (1+6)/(1+3) := by norm_num

end BioProblems.Proofs.SpheroidRelativeStrain
