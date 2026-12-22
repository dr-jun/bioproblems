import BioProblems.Statements.StemCellMixingCorrection

noncomputable section
namespace BioProblems.Proofs.StemCellMixingCorrection
open BioProblems.Statements.StemCellMixingCorrection

theorem solution_correct (a x y z : ℝ) :
    left a x y z+right a x y z=x+y ∧ left a x y 1=x ∧ right a x y 1=y ∧
    right a x y z=(1-a)*(1-z)*x+(1-a+a*z)*y := by
  unfold left right
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem solution_error : (1-(1/2:ℝ)-(1/2)*1)≠1 ∧
    left (1/2) 0 1 1 ≠ (1/2+(1-1/2)*1) ∧ right (1/2) 0 1 1=1 := by
  norm_num [left,right]

theorem solution_state (v w x y z : ℝ) (hv : 0<v) (hw : 0<w) :
    left (v/(v+w)) x y z/v-right (v/(v+w)) x y z/w=(x/v-y/w)*z := by
  unfold left right
  field_simp
  ring

theorem solution_dynamics (a x y k t : ℝ) :
    HasDerivAt (fun u => left a x y (Real.exp (-k*u)))
      (-k*(left a x y (Real.exp (-k*t))-a*(x+y))) t := by
  have h := (((hasDerivAt_id' t).const_mul (-k)).exp.const_mul
    (x-a*(x+y))).const_add (a*(x+y))
  unfold left
  convert h using 1 <;> first | rfl | ring

theorem solution_finite (k t : ℝ) (x : ℝ) (hx : x≠0) :
    x*Real.exp (-k*t)≠0 := mul_ne_zero hx (Real.exp_pos _).ne'

theorem solution_tolerance (k t e : ℝ) (hk : 0<k) (he : 0<e) :
    Real.exp (-k*t)≤e ↔ -Real.log e/k≤t := by
  rw [← Real.le_log_iff_exp_le he,div_le_iff₀ hk]
  constructor <;> intro h <;> linarith

theorem solution_rate (k t : ℝ) (ht : 0<t) :
    -Real.log (Real.exp (-k*t))/t=k := by rw [Real.log_exp]; field_simp

theorem solution_equal_initial (a x y z : ℝ) (h : x=a*(x+y)) :
    left a x y z=x := by unfold left; rw [← h]; ring


theorem solution_semigroup (a x y z w : ℝ) :
    left a (left a x y z) (right a x y z) w=left a x y (z*w) ∧
    right a (left a x y z) (right a x y z) w=right a x y (z*w) := by
  unfold left right
  constructor <;> ring

theorem solution_cone (a x y z : ℝ) (ha : 0≤a) (hb : a≤1) (hx : 0≤x)
    (hy : 0≤y) (hz : 0≤z) (hw : z≤1) :
    0≤left a x y z ∧ 0≤right a x y z := by
  have h := sub_nonneg.mpr hb
  have g := sub_nonneg.mpr hw
  rw [show left a x y z=x*z+a*(x+y)*(1-z) by unfold left; ring,
      show right a x y z=y*z+(1-a)*(x+y)*(1-z) by unfold right; ring]
  constructor <;> positivity

end BioProblems.Proofs.StemCellMixingCorrection
