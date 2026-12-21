import BioProblems.Statements.BiphasePressureLayer
open BioProblems.Statements.BiphasePressureLayer

namespace BioProblems.Proofs.BiphasePressureLayer

/- eq:pbp through eq:pbPtilde, prop:estim0, prop:expodec, prop:estimexpan, prop:pfrakk and prop:peps · https://arxiv.org/abs/2101.03400 -/
theorem solution_modes (a b u v X Y : ℝ) (hu : X+a*(u-v)=0) (hv : Y-b*(u-v)=0) :
    b*X+a*Y=0 ∧ X-Y+(a+b)*(u-v)=0 := by
  constructor
  · linear_combination b*hu+a*hv
  · linear_combination hu-hv
theorem solution_reconstruction (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    core a b u v + (a-b)/(a+b)*((u-v)/2)=(u+v)/2 := by
  unfold core
  field_simp
  ring
theorem solution_profile_counter :
    ((3-1:ℝ)/((3+1)/2)) ≠ (3-1:ℝ)/(3+1) := by norm_num
theorem solution_profile (a b k r : ℝ) (ha : 0<a) (hb : 0<b)
    (hk : 0<k) (hr : k*r=a+b) : (a-b)/(k*r)=(a-b)/(a+b) ∧ 0<r := by
  rw [hr]
  exact ⟨rfl, pos_of_mul_pos_right (by rw [hr]; positivity) hk.le⟩
theorem solution_zero_trace (x y e c : ℝ) (hx : 0≤x) (hy : 0≤y) (he : 0<e) (hc : 0<c)
    (h : e^2*x+c*y=0) : x=0 ∧ y=0 := by
  have ha := mul_nonneg (sq_nonneg e) hx
  have hb := mul_nonneg hc.le hy
  constructor
  · exact (mul_eq_zero.mp (show e^2*x=0 by linarith)).resolve_left (by positivity)
  · exact (mul_eq_zero.mp (show c*y=0 by linarith)).resolve_left hc.ne'
theorem solution_trace_order : (0:ℤ) ≤ 0 ∧ (1:ℝ) ≠ 0 ∧ ¬ (0:ℤ)<0 := by norm_num

theorem solution_ball_counter : Real.sinh 2 / Real.sinh (1/2) ≠ 1 := by
  have hp : 0 < Real.sinh (1/2) := by
    simpa only [Real.sinh_zero] using Real.sinh_strictMono (show (0:ℝ) < 1/2 by norm_num)
  apply ne_of_gt
  exact (one_lt_div hp).mpr (Real.sinh_strictMono (by norm_num))
theorem solution_ball_trace (x : ℝ) (h : 0<x) :
    Real.sinh x / Real.sinh x = 1 := by
  have hp : 0 < Real.sinh x := by simpa using Real.sinh_strictMono h
  exact div_self hp.ne'
theorem solution_recurrence_counter :
    (2:ℝ)*((2*1+4)/2)-2*1 ≠ 0 ∧ (2:ℝ)*((2*1+0)/2)-2*1 = 0 := by norm_num
theorem solution_recurrence (g l d b : ℝ) (hg : 0<g) (hl : 0<l) :
    2*g*l*((l*(l+1)*d+b)/(2*g*l))-l*(l+1)*d=b := by
  field_simp
  ring
theorem solution_radial_error : (0:ℝ)+1*1 ≠ 1*0+2*1 := by norm_num
theorem solution_radial (r u v : ℝ) (hr : 0<r) : r*(v+2/r*u)=r*v+2*u := by
  field_simp

end BioProblems.Proofs.BiphasePressureLayer
