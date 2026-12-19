import BioProblems.Statements.LeukaemiaPersistenceBounds

open BioProblems.Statements.LeukaemiaPersistenceBounds

/- Eqs. (1)–(7), (13)–(14), (23)–(25), treatment withdrawal
   https://pmc-oa-opendata.s3.amazonaws.com/PMC9316854.1/PMC9316854.1.xml -/
namespace BioProblems.Proofs.LeukaemiaPersistenceBounds
noncomputable section

theorem solution_threshold (k l x y : ℝ) (hk : 0<k) (hl : 0<l)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : feed k l x < feed k l y ↔ x<y := by
  have h : 0 < k*(x+y)+l := by positivity
  have e : feed k l y-feed k l x=(y-x)*(k*(x+y)+l) := by unfold feed; ring
  rw [← sub_pos,e,mul_pos_iff_of_pos_right h,sub_pos]

theorem solution_kill (r b a t x q : ℝ) (_hb : 0 ≤ b) (hx : 0<x)
    (hq : 0 ≤ q) (h : r ≤ a*t) : x*(r-b*x-a*t-q) ≤ -b*x^2 := by
  nlinarith [mul_nonneg (show 0 ≤ a*t+q-r by linarith) hx.le]

theorem solution_lower (p a b w : ℝ) (hw : w=p-a-b) :
    w=lowerBound p a b ∧ ((0<b) → w<p-a+b) := by
  unfold lowerBound
  exact ⟨hw,fun h => by linarith⟩

theorem solution_false_sign :
    (4:ℝ)-1+2>4 ∧ lowerBound 4 1 2 ≤ 4 := by norm_num [lowerBound]

theorem solution_withdrawal (A D T v m c a k u : ℝ)
    (hd : 0 < D) (ht : 0 < T) (hv : 0 < v) (hm : 0 < m)
    (ha : 0 ≤ a) (hx : 0 ≤ A) :
    v*A-u-k*T-v/m*((D*(m*A-c)+a*A*T)/D) ≤ v*(c/m)-u-k*T := by
  have hs : 0 ≤ v/m*(a*A*T/D) := by positivity
  rw [add_div,mul_div_cancel_left₀ _ hd.ne']
  have he : v/m*(m*A-c)=v*A-v*(c/m) := by field_simp
  rw [mul_add,he]
  linarith

theorem solution_invasion (m c v u : ℝ) (hm : 0 < m) (hc : 0<c) :
    0<v*(c/m)-u ↔ m*u/c<v := by
  rw [div_lt_iff₀ hc,← mul_div_assoc,sub_pos,lt_div_iff₀ hm]
  constructor <;> intro h <;> linarith

end
end BioProblems.Proofs.LeukaemiaPersistenceBounds
