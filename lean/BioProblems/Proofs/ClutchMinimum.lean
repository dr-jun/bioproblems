import BioProblems.Statements.ClutchMinimum
open BioProblems.Statements.ClutchMinimum

namespace BioProblems.Proofs.ClutchMinimum

/- PMC10393167 · Eqs 1–5 and Table 1, integrin binding and substrate motion · https://pmc-oa-opendata.s3.amazonaws.com/PMC10393167.1/PMC10393167.1.xml -/
open Real
theorem solution_total (k h n D : ℝ) (hk : 0 < k) (hh : 0 < h) (hn : 0 ≤ n) :
    k*(D-n*offset k h n D)=h*offset k h n D := by
  unfold offset; field_simp; ring
theorem solution_recruit (k h n D x : ℝ) (hk : 0 < k) (hh : 0 < h) (hn : 0 ≤ n) :
    offset k h n D < offset k h (n+1) (D+x) ↔ offset k h n D < x := by
  unfold offset
  rw [div_lt_div_iff₀ (by positivity) (by positivity),div_lt_iff₀ (by positivity)]
  have e : k*(D+x)*(h+n*k)-k*D*(h+(n+1)*k)=k*(x*(h+n*k)-k*D) := by ring
  rw [← sub_pos,e,mul_pos_iff_of_pos_left hk,sub_pos]
theorem solution_turn (a b u v x : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) :
    a/u*exp (x/u)-b/v*exp (-x/v) < 0 ↔
    x < log ((b/v)/(a/u))/(1/u+1/v) := by
  have g : 0 < a/u := by positivity
  rw [sub_neg,lt_div_iff₀ (by positivity)]
  conv_rhs => rw [← exp_lt_exp,exp_log (by positivity),
    lt_div_iff₀ g]
  have e : x*(1/u+1/v) = x/u+x/v := by ring
  rw [e, exp_add, neg_div, exp_neg]
  rw [← div_eq_mul_inv,lt_div_iff₀ (exp_pos _)]
  rw [mul_assoc,mul_comm (a/u)]
theorem solution_interior (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (hv : 0 < v) :
    0 < log ((b/v)/(a/u))/(1/u+1/v) ↔ a*v < b*u := by
  rw [lt_div_iff₀ (by positivity),zero_mul,log_pos_iff (by positivity),
    lt_div_iff₀ (by positivity),one_mul,div_lt_div_iff₀ hu hv]

end BioProblems.Proofs.ClutchMinimum
