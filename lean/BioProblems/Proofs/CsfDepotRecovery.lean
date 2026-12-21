import BioProblems.Statements.CsfDepotRecovery
open BioProblems.Statements.CsfDepotRecovery

namespace BioProblems.Proofs.CsfDepotRecovery

/- PMC3507764, (3)–(9), Fig. 3 and Discussion
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3507764.1/PMC3507764.1.xml -/

theorem solution_recovery (k K V x : ℝ) (hk : 0 < k) (hK : 0 < K)
    (hv : 0 ≤ V) (hx : 0 ≤ x) :
    HasDerivAt (recovered k K V) (k*(K+x)/(k*(K+x)+V)) x := by
  have hn : 0 < k*(K+x)+V := by positivity
  have h := (((hasDerivAt_id' x).const_add K).const_mul k).add_const V
  have hd := (hasDerivAt_id' x).sub (((h.log hn.ne').sub_const
    (Real.log (k*K+V))).const_mul (V/k))
  unfold recovered
  convert! hd using 1
  field_simp
  ring

theorem solution_depot_balance (k K V x u : ℝ) (hk : 0 < k) (hK : 0 < K)
    (hv : 0 ≤ V) (hx : 0 ≤ x) :
    k*(K+x)/(k*(K+x)+V)*(u-k*x-V*x/(K+x)) =
    k*(K+x)/(k*(K+x)+V)*u-k*x := by
  have h : 0 < k*(K+x)+V := by positivity
  field_simp
  ring

theorem solution_marginal_increase (k K V x y : ℝ) (hk : 0 < k) (hK : 0 < K)
    (hv : 0 < V) (hx : 0 ≤ x) (hxy : x < y) :
    k*(K+x)/(k*(K+x)+V) < k*(K+y)/(k*(K+y)+V) := by
  have hy := hx.trans_lt hxy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (mul_pos hk hv) (sub_pos.mpr hxy)]

end BioProblems.Proofs.CsfDepotRecovery
