import BioProblems.Statements.ImmuneBalance
open BioProblems.Statements.ImmuneBalance

/- Model (1)–(5), (6)–(10), Results on scheduling and drug resistance.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7338613.1/PMC7338613.1.xml -/
namespace BioProblems.Proofs.ImmuneBalance
noncomputable section

theorem solution_clearance (k K C u : ℝ) (hk : 0 < k) (hK : 0 < K) (hc : 0 ≤ C)
    (h : u = k*C/(K+C)) : u < k ∧ C = u*K/(k-u) := by
  have hp : 0 < K+C := by positivity
  rw [eq_div_iff hp.ne'] at h
  have h1 : u < k := (mul_lt_mul_iff_left₀ hp).mp (by nlinarith [mul_pos hk hK])
  exact ⟨h1,(eq_div_iff (sub_pos.mpr h1).ne').mpr (by linarith)⟩
theorem solution_immune (r j k g L P y z : ℝ) (hr : 0 < r) (hj : 0 < j)
    (hk : 0 < k) (hg : 0 < g) (hl : 0 < L) (hL : L < P)
    (hy : 0 < y) (hz : 0 < z) (e : need r j k L g y = need r j k P g z) :
    z < y := by
  by_contra! h
  have h1 : need r j k L g y ≤ need r j k L g z := by
    unfold need
    gcongr
  have h2 : need r j k L g z < need r j k P g z := by
    unfold need
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  linarith
theorem solution_escape (a b C c d r T U y z : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hC : 0 < C) (hd : 0 < d) (hr : 0 < r) (ht : 0 ≤ T) (hu : T < U)
    (hy : z < y) : perCapita a b C c d r T y < perCapita a b C c d r U z := by
  have h := div_lt_div_of_pos_left (mul_pos hb hC) (show 0 < c+T by positivity)
    (show c+T < c+U by linarith)
  unfold perCapita
  linarith [mul_lt_mul_of_pos_left hy (mul_pos hd hr)]
theorem solution_hurwitz (A B D R W : ℝ) (ha : 0 < A) (hb : 0 < B) (hd : 0 < D)
    (hr : 0 ≤ R) (hw : W < A*B*D) :
    A*B*D+A*R+W < (A+B+D)*(A*B+A*D+B*D+R) := by
  have t : 0 < A^2*B+A^2*D+A*B^2+A*D^2+B^2*D+B*D^2+A*B*D+B*R+D*R := by positivity
  linarith

end
end BioProblems.Proofs.ImmuneBalance
