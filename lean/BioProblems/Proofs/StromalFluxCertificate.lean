import BioProblems.Statements.StromalFluxCertificate

noncomputable section
namespace BioProblems.Proofs.StromalFluxCertificate
open BioProblems.Statements.StromalFluxCertificate

theorem solution_mass (c s t : ℝ) : c+delta c s t=c*(t/s) := by unfold delta; ring
theorem solution_calibration (c s t a : ℝ) (ha : 0 < a) :
    delta c (a*s) (a*t)=delta c s t := by
  rw [delta,delta,mul_div_mul_left _ _ ha.ne']
theorem solution_bound (x y z : ℝ) (h : x+y=1) (hz : z=2) :
    3 ≤ |x|+|y|+|z| := by linarith [le_abs_self x,le_abs_self y,le_abs_self z]
theorem solution_face (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    t+(1-t)=1 ∧ |t|+|1-t|+|(2:ℝ)|=3 := by
  rw [abs_of_nonneg ht,abs_of_nonneg (by linarith : 0 ≤ 1-t),abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> ring
theorem solution_delete {x y : ℝ} (h : x+y=1) (hx : x=0) : y=1 := by linarith
theorem solution_time_unit (u : ℝ) : 24*(u/24)=u ∧ (u/24=u ↔ u=0) := by
  refine ⟨by ring,?_⟩
  constructor <;> intro h <;> linarith
theorem solution_volume_unit : (1000:ℝ)*(1/10^6)^3*1000=1/10^12 ∧
    (24:ℝ)/24≠24 := by norm_num

end BioProblems.Proofs.StromalFluxCertificate
