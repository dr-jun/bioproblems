import BioProblems.Statements.TissueClosureLaw

namespace BioProblems.Proofs.TissueClosureLaw
open BioProblems.Statements.TissueClosureLaw

open Real Filter
open scoped Topology

theorem solution_local (r k κ D h a : ℝ) (hr : 0 < r) (hk : 0 < k) :
    0 < -r*(k*r)*κ+D*h-a*r ↔ κ < (D*h-a*r)/(k*r^2) := by
  rw [lt_div_iff₀ (by positivity : 0 < k*r^2)]
  constructor <;> intro q <;> linarith

theorem solution_surface (r k f a b : ℝ) :
    (f-r*a)*b+r*(a*b)=f*b ∧ -r*(k*r)*a=-(k*r^2*a) := by constructor <;> ring

theorem solution_evolution (b L a t : ℝ) (ha : 0 < a) :
    HasDerivAt (radiusBalance b L a) (-2*L*exp (-a*t)) t := by
  have h := ((hasDerivAt_id' t).const_mul (-a)).exp
  convert! (((((h.const_sub 1).const_mul (2*L)).div_const a)).const_sub b) using 1
  field_simp

theorem solution_finite (b L a : ℝ) (hb : 0 < b) (hl : 0 < L) (ha : 0 < a) :
    (∃ t, 0 < t ∧ radiusBalance b L a t=0) ↔ a*b < 2*L := by
  constructor
  · rintro ⟨t,_,ht⟩
    unfold radiusBalance at ht
    rw [sub_eq_zero,eq_div_iff ha.ne'] at ht
    linarith [mul_pos hl (exp_pos (-a*t))]
  · intro h
    let c := 1-a*b/(2*L)
    have hc : 0 < c := sub_pos.mpr ((div_lt_one (by positivity : 0 < 2*L)).mpr h)
    have hc' : c < 1 := sub_lt_self _ (by positivity)
    refine ⟨-log c/a,div_pos (neg_pos.mpr (log_neg hc hc')) ha,?_⟩
    unfold radiusBalance
    rw [show -a*(-log c/a)=log c by field_simp,exp_log hc]
    unfold c
    field_simp
    ring

theorem solution_critical (b L a t : ℝ) (ha : 0 < a) (h : a*b=2*L) :
    radiusBalance b L a t=b*exp (-a*t) := by
  unfold radiusBalance
  rw [← h]
  field_simp
  ring

theorem solution_final (b L a : ℝ) (ha : 0 < a) :
    Tendsto (radiusBalance b L a) atTop (𝓝 (b-2*L/a)) := by
  have h : Tendsto (fun t : ℝ => exp (-a*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
  unfold radiusBalance
  simpa using (((h.const_sub 1).const_mul (2*L)).div_const a).const_sub b

theorem solution_zero_loss (b L t : ℝ) (hl : 0 < L) :
    b-2*L*t=0 ↔ t=b/(2*L) := by
  rw [sub_eq_zero,eq_div_iff (by positivity : 2*L ≠ 0)]
  constructor <;> intro h <;> linarith

theorem solution_scaling (r k z : ℝ) (hz : 0 < z) : (k*z)*(r/z)=k*r := by field_simp

end BioProblems.Proofs.TissueClosureLaw
