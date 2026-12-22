import BioProblems.Statements.RenalSaturationAmbiguity
open BioProblems.Statements.RenalSaturationAmbiguity

namespace BioProblems.Proofs.RenalSaturationAmbiguity

/- PMC7437879 · Methods, rat and porcine kidney clearance ratios, Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC7437879/ -/
theorem solution_table (U C T H q m : ℝ) (hc : 0 < C) (ht : 0 < T)
    (hh : 0 < H) (hq : 0 < q) (hm : 0 < m) :
    (q*U/C/m)/(q*T/H/m) = U*H/(T*C) := by
  field_simp
theorem solution_alias (G V K C : ℝ) (hk : 0 < K) (hc : 0 < C) :
    rate G V K C = G + (V/K)/(1+C/K) := by
  unfold rate
  field_simp
theorem solution_decoupling (G V K x y : ℝ) (hG : 0 ≤ G) (hV : 0 < V)
    (hk : 0 < K) (hx : 0 < x) (hy : x < y) :
    rate G V K y < rate G V K x ∧ x*rate G V K x < y*rate G V K y := by
  have h := hx.trans hy
  have a : x*(V/(K+x)) < y*(V/(K+y)) := by
    field_simp
    nlinarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hy hk) hV]
  unfold rate
  exact ⟨add_lt_add_right (div_lt_div_of_pos_left hV (by positivity) (by linarith)) _,
    by nlinarith [mul_le_mul_of_nonneg_right hy.le hG]⟩
theorem solution_history (V K C a x y : ℝ) (hV : 0 < V) (hk : 0 < K) (hc : 0 < C)
    (ha : 0 < a) (hx : 0 ≤ x) (hy : x < y) :
    V/(K+C)/(1+a*y) < V/(K+C)/(1+a*x) := by
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (by nlinarith [mul_lt_mul_of_pos_left hy ha])

end BioProblems.Proofs.RenalSaturationAmbiguity
