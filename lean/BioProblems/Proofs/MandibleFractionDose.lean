import BioProblems.Statements.MandibleFractionDose

noncomputable section
namespace BioProblems.Proofs.MandibleFractionDose
open BioProblems.Statements.MandibleFractionDose

theorem solution_strict (n r x y : ℝ) (hn : 0<n) (hr : 0<r) (hx : 0≤x) (hy : x<y) :
    bed n x r < bed n y r := by
  unfold bed
  have h : 0<n*(y-x)*(r+y+x) := by
    have hp : 0<y := by linarith
    have ht : 0<y-x := by linarith
    positivity
  field_simp
  nlinarith [mul_pos (sub_pos.mpr hy) (show 0<r+y+x by linarith)]

theorem solution_inverse (n r x b : ℝ) (hn : 0<n) (hr : 0<r) (hx : 0≤x) (hb : 0≤b) :
    bed n x r=b ↔ 2*x+r=Real.sqrt (r^2+4*r*b/n) := by
  rw [eq_comm (a:=2*x+r),Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity : 0≤2*x+r)]
  unfold bed
  field_simp
  constructor <;> intro h <;> linarith

theorem solution_dose :
    bed 5 (591/100) 3=175527/2000 ∧ bed 5 7 3=350/3 ∧
    bed 5 (889/100) 3=1057021/6000 ∧ bed 5 (591/100) 3>3/4*bed 5 7 3 ∧
    bed 5 (889/100) 3>3/2*bed 5 7 3 := by norm_num [bed]

theorem solution_missing (m a x : ℝ) : (2*a+x)/3 < m ↔ x<3*m-2*a := by
  constructor <;> intro h <;> linarith

theorem solution_limits : (3:ℝ)*211-2*141=351 ∧ (3:ℝ)*136-2*69=270 := by norm_num


theorem solution_qbound (e y v n : ℝ) (he : 0<e) (hy : 0<y) (hv : v≤n*(e*y/2)) :
    v/(e*y/2)≤n := (div_le_iff₀ (by positivity)).mpr hv

theorem solution_breaking :
    let e : ℝ := (3*(40.175)^2+4*(24.515)^2+22.275^2)/8
    (71:ℝ)^2/(e*(1/5+1/2)/2)<31/2 ∧
    (75:ℝ)^2/(e*(1/4+1/2)/2)<31/2 := by norm_num

theorem solution_yield :
    let e : ℝ := (3*(30.665)^2+4*(29.435)^2+14.335^2)/8
    (68:ℝ)^2/(e*(1/5+1/2)/2)<407/25 := by norm_num

end BioProblems.Proofs.MandibleFractionDose
