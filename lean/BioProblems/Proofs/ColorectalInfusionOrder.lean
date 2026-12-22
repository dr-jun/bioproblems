import BioProblems.Statements.ColorectalInfusionOrder

noncomputable section
namespace BioProblems.Proofs.ColorectalInfusionOrder
open BioProblems.Statements.ColorectalInfusionOrder

theorem solution_join (a T : ℝ) : loadAt a T = tailAt a T T := by simp [tailAt]
theorem solution_rise (a t : ℝ) (ha : 0<a) :
    HasDerivAt (loadAt a) (1-a*loadAt a t) t := by
  have h := (((hasDerivAt_id' t).const_mul a).neg.exp.const_sub 1).div_const a
  convert h using 1 <;> first | rfl | (unfold loadAt; simp only [Pi.neg_apply]; field_simp; ring)
theorem solution_fall (a T t : ℝ) :
    HasDerivAt (tailAt a T) (-a*tailAt a T t) t := by
  have h := ((((hasDerivAt_id' t).sub_const T).const_mul a).neg.exp).const_mul (loadAt a T)
  convert h using 1 <;> first | rfl | (unfold tailAt; simp only [Pi.neg_apply]; ring)
theorem solution_exposure (a T : ℝ) (_ha : 0<a) :
    (T-loadAt a T)/a + tailAt a T T/a=T/a := by
  rw [← solution_join]; ring

theorem solution_lag (a T t s : ℝ) (ha : 0<a) (hT : 0<T) (_ht : T≤t) (hg : t<s) :
    tailAt a T s < tailAt a T t := by
  have hx : Real.exp (-(a*T))<1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hy : 0<loadAt a T := div_pos (by linarith) ha
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hy

theorem solution_weights (a b k w : ℝ) (h : b<a) (hw : 0<w) :
    (a-k)/(w*(a-b))+(k-b)/(w*(a-b))=1/w := by
  have hb := sub_pos.mpr h
  field_simp; ring

theorem solution_schedule (a b k w : ℝ) (ha : 0<a) (hb : 0<b)
    (h : b<a) (hw : 0<w) :
    (a-k)/(w*(a-b))/a+(k-b)/(w*(a-b))/b=k/(w*(a*b)) := by
  have hp := sub_pos.mpr h
  field_simp; ring

end BioProblems.Proofs.ColorectalInfusionOrder
