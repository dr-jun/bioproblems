import BioProblems.Statements.WoundHairGeometry

noncomputable section
namespace BioProblems.Proofs.WoundHairGeometry
open BioProblems.Statements.WoundHairGeometry

theorem solution_length (a : ℝ) (h : 0≤a) (ha : a^2=100) : 4*a=40 := by
  nlinarith

theorem solution_perimeter : (4:ℝ)*10≠4 ∧ 4*10=(40:ℝ) := by norm_num

theorem solution_change :
    aspect 1.56 1=56 ∧ aspect 2.26 1=126 ∧ aspect 1.42 1=42 ∧
    aspect 1.56 1≠156 := by norm_num [aspect]

theorem solution_rotate (x y : ℝ) :
    ((x-y)/Real.sqrt 2)^2+((x+y)/Real.sqrt 2)^2=x^2+y^2 := by
  rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  ring

theorem solution_hertz (F h r e : ℝ) (hh : 0<h) (hr : 0<r) :
    (F=16/9*r*e*h^3 ↔ e=9*F/(16*r*h^3)) := by
  rw [eq_div_iff (by positivity : 16*r*h^3≠0)]
  constructor <;> intro g <;> linarith

theorem solution_order (x y A B : ℝ) (h : 0<A) (g : 0<B) (hx : x*A=1) (hy : y*B=1) :
    x<y ↔ B<A := by
  rw [show x=1/A from (eq_div_iff h.ne').mpr hx,show y=1/B from (eq_div_iff g.ne').mpr hy]
  exact one_div_lt_one_div h g

theorem solution_zone (t : ℝ) :
    (10.7<t ∧ 11.3<t ∧ 13.6<t ∧ t<25) ↔ 13.6<t ∧ t<25 := by
  constructor
  · exact fun h => h.2.2
  · rintro ⟨h,g⟩; exact ⟨by linarith,by linarith,h,g⟩

end BioProblems.Proofs.WoundHairGeometry
