import BioProblems.Statements.FapiKineticContrast

noncomputable section
namespace BioProblems.Proofs.FapiKineticContrast
open BioProblems.Statements.FapiKineticContrast

theorem solution_split (a b c d : ℝ) : vt a b c d = a/b + a/b*(c/d) := by unfold vt; ring
theorem solution_vt_ratio (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    (vt a b c d-a/b)/(a/b)=c/d := by unfold vt; field_simp; ring
theorem solution_ki_ratio (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    influx a b c/(a-influx a b c)=c/b := by
  unfold influx
  rw [show a-a*c/(b+c)=a*b/(b+c) by field_simp; ring]
  field_simp
theorem solution_joint_collision :
    vt 2 1 1 1 = vt 3 1 0.5 1.5 ∧ influx 2 1 1 = influx 3 1 0.5 := by
  norm_num [vt,influx]
theorem solution_family {x : ℝ} (hx : 1 < x) (hu : x < 4) :
    vt x 1 (1/(x-1)) (x/((x-1)*(4-x)))=4 ∧ influx x 1 (1/(x-1))=1 := by
  have h : 0 < x-1 := by linarith
  have h' : 0 < 4-x := by linarith
  have hp : 0 < x := by linarith
  unfold vt influx
  constructor <;> field_simp <;> ring

end BioProblems.Proofs.FapiKineticContrast
