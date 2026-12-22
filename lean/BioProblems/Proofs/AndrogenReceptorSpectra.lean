import BioProblems.Statements.AndrogenReceptorSpectra

noncomputable section
namespace BioProblems.Proofs.AndrogenReceptorSpectra
open BioProblems.Statements.AndrogenReceptorSpectra

theorem solution_identify (a b u v : ℝ) (h : u ≠ v) :
    (mix a b u v - v*(a+b))/(u-v) = a ∧
    (u*(a+b)-mix a b u v)/(u-v) = b := by
  unfold mix
  constructor <;> apply (div_eq_iff (sub_ne_zero.mpr h)).mpr <;> ring
theorem solution_alias (a b x t : ℝ) :
    mix (a+t) (b-t) x x = mix a b x x := by unfold mix; ring
theorem solution_rotation (c s x y : ℝ) (h : c^2+s^2=1) :
    (x*c-y*s)^2 + (x*s+y*c)^2 = x^2+y^2 := by
  linear_combination (x^2+y^2)*h
theorem solution_threshold (h a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    0 < h/a^2-4/b-2/c ↔ a^2*(4*c+2*b) < h*b*c := by
  field_simp
  constructor <;> intro e <;> linarith
theorem solution_opposite :
    (1:ℝ)/2^2-4/5-2/5 < 0 ∧ 0 < (8:ℝ)/2^2-4/5-2/5 := by norm_num

end BioProblems.Proofs.AndrogenReceptorSpectra
