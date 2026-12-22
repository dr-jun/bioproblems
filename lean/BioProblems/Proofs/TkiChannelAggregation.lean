import BioProblems.Statements.TkiChannelAggregation

namespace BioProblems.Proofs.TkiChannelAggregation

/- PMC10123273 · Methods, Mathematical modeling, Table 2, Scale Factor and Gion_new equations · https://pmc.ncbi.nlm.nih.gov/articles/PMC10123273/ -/
open BioProblems.Statements.TkiChannelAggregation

theorem solution_hull (a b x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 0 < x+y)
    (hab : a ≤ b) : a ≤ scale a b x y ∧ scale a b x y ≤ b := by
  unfold scale
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> nlinarith

theorem solution_masked (u v d : ℝ) :
    (u+d)+(v-d)=u+v := by ring

theorem solution_lost_direction (x y d : ℝ) :
    x*(d*y)+y*(-d*x)=0 := by ring

theorem solution_common_factor (a b x y k : ℝ) (hk : 0 < k) :
    scale a b (k*x) (k*y) = scale a b x y := by
  unfold scale
  rw [← mul_add,show a*(k*x)+b*(k*y)=k*(a*x+b*y) by ring,mul_div_mul_left _ _ hk.ne']

theorem solution_donor_sign : 1 < scale 2 (1/2) 3 1 ∧ scale 2 (1/2) 1 3 < 1 := by
  norm_num [scale]

theorem solution_uncertainty (s c a b : ℝ) (hc : 0 < c) (h : 0 < c-b) :
    (s+a)/(c-b)-s/c=(a*c+s*b)/(c*(c-b)) := by field_simp; ring

theorem solution_new_expression : (1+2:ℝ)/(0+1) ≠ 2 := by norm_num

end BioProblems.Proofs.TkiChannelAggregation
