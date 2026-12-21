import BioProblems.Statements.OrganoidPressureBudget
open BioProblems.Statements.OrganoidPressureBudget

namespace BioProblems.Proofs.OrganoidPressureBudget

/- PMC10873332, Fig 1, wall shear equation IEq2 and Discussion of deposited layer · https://doi.org/10.1038/s41467-024-45710-4 -/
theorem solution_increment (a b h : ℝ) (ha : 0<a) (hb : 0<b) (hh : 0≤h) :
    stageR (a+h) b-stageR a b=h*b^2/((a+b)*(a+h+b)) := by
  unfold stageR
  field_simp
  ring
theorem solution_drop (a b q : ℝ) (ha : 0<a) (hb : 0<b) :
    (q*b/(a+b))*a=q*stageR a b ∧ (q*a/(a+b))*b=q*stageR a b := by
  unfold stageR
  constructor <;> field_simp
theorem solution_serial (r s p : ℝ) (hr : 0<r) (hs : r<s) (hp : 0<p) :
    p/s<p/r := by
  exact div_lt_div_of_pos_left hp hr hs
theorem solution_film (x y r : ℝ) (h : x<y) (k : y<r) :
    1/(r-x)^4 < 1/(r-y)^4 := by
  exact one_div_lt_one_div_of_lt (pow_pos (by linarith) 4)
    (pow_lt_pow_left₀ (by linarith) (by linarith) (by decide))

end BioProblems.Proofs.OrganoidPressureBudget
