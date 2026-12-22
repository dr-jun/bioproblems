import BioProblems.Statements.SilencingLimit

namespace BioProblems.Proofs.SilencingLimit
open BioProblems.Statements.SilencingLimit

theorem solution_total (a c s m r t f g : ℝ) :
    (s-a*m-f-g)+(f-(a+c)*r)+(g-(a+c)*t) =
    s-(a+c)*(m+r+t)+c*m := by ring

theorem solution_steady (a c m r T : ℝ) (ha : 0 < a) (hc : 0 < c) (hm : 0 ≤ m)
    (ht : 0 < T) (h : a*T=(a+c)*r-c*m) :
    minimumRE a c ≤ r/T ∧ (minimumRE a c = r/T ↔ m = 0) := by
  have hp := add_pos ha hc
  unfold minimumRE
  rw [div_le_div_iff₀ hp ht, div_eq_div_iff hp.ne' ht.ne']
  constructor
  · nlinarith
  · constructor
    · intro he
      exact (mul_eq_zero.mp (show c*m=0 by nlinarith)).resolve_left hc.ne'
    · intro he
      rw [he, mul_zero, sub_zero] at h
      nlinarith

theorem solution_transient (a c T y m E : ℝ) (ha : 0 < a) (hc : 0 < c)
    (he : 0 < E) (hm : 0 ≤ m) :
    let w := a+c
    let L := minimumRE a c * T
    let dy := a*T-w*y+c*m
    w*E*(y-L) + E*dy = E*c*m ∧ 0 ≤ E*c*m := by
  have hp := add_pos ha hc
  dsimp [minimumRE]
  constructor
  · field_simp
    ring
  · positivity

theorem solution_turnover (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    minimumRE a c < minimumRE b c ↔ a < b := by
  unfold minimumRE
  rw [div_lt_div_iff₀ (add_pos ha hc) (add_pos hb hc)]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_right _ hc.le
    nlinarith
  · intro h
    nlinarith [mul_lt_mul_of_pos_right h hc]

theorem solution_disjoint_pools (k s r m : ℝ) (hk : 0 < k) (hr : s < r) (hm : 0 < m) :
    bindRate k s r m < 0 ∧ bindRate k (s+r) r m = k*s*m := by
  unfold bindRate
  constructor
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hk (sub_neg.mpr hr)) hm
  · ring

end BioProblems.Proofs.SilencingLimit
