import BioProblems.Statements.AmmoniaProxy
open BioProblems.Statements.AmmoniaProxy

namespace BioProblems.Proofs.AmmoniaProxy

/- PMC2905228 · PK and PD analysis, Table 3, Discussion on 24 h PAGN · https://pmc-oa-opendata.s3.amazonaws.com/PMC2905228.1/PMC2905228.1.xml -/
theorem solution_pooled (a b x y : ℝ) :
    recovery a x + recovery b y - recovery (a+b) ((x+y)/2) = (a-b)*(x-y)/2 := by
  unfold recovery; ring
theorem solution_weights (a b x y z : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a*(x+y)/2+b*(y+z)/2)/(a+b)-(x+2*y+z)/4=(a-b)*(x-z)/(4*(a+b)) := by
  field_simp; ring
theorem solution_all_tables (j : ℕ) (hj : j ≤ 11) :
    ((7:ℝ)/9 > (j:ℝ)/11 ↔ j ≤ 8) ∧ (7:ℝ)/9 ≠ (j:ℝ)/11 ∧
    (7:ℝ)/18 ≤ 7/(7+(j:ℝ)) ∧ (7:ℝ)/(7+(j:ℝ)) ≤ 1 := by
  interval_cases j <;> norm_num
theorem solution_attain :
    ((7:ℝ)/9 > 0/11 ∧ (7:ℝ)/9 < 11/11) ∧ (7:ℝ)/(7+11)=7/18 ∧ (7:ℝ)/(7+0)=1 := by norm_num
theorem solution_scale (q x a b : ℝ) (ha : 0 < a) (hb : a < b) (hp : 0 < q) (hx : 0 < x) :
    q/(x*b) < q/(x*a) := by
  exact div_lt_div_of_pos_left hp (by positivity) (by gcongr)

end BioProblems.Proofs.AmmoniaProxy
