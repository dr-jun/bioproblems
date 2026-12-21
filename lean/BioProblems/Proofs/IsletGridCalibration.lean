import BioProblems.Statements.IsletGridCalibration
open BioProblems.Statements.IsletGridCalibration

namespace BioProblems.Proofs.IsletGridCalibration

/- Methods, Ising energy model and resolution scaling Eqs. (1)–(12), prostate data
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12458594.2/PMC12458594.2.xml -/

theorem solution_printed (r f : ℝ) (hr : 0<r) (hf : 0<f) :
    speedRatio r f (r/f) = f^2 := by
  unfold speedRatio
  field_simp

theorem solution_correction (r f : ℝ) (hr : 0<r) (hf : 0<f) :
    speedRatio r f (r*f) = 1 := by
  unfold speedRatio
  exact div_self (by positivity)

theorem solution_counterexample (r : ℝ) (hr : 0<r) :
    speedRatio r (1/2) (r/(1/2)) = 1/4 ∧ speedRatio r (1/2) (r*(1/2))=1 := by
  rw [solution_printed _ _ hr (by norm_num), solution_correction _ _ hr (by norm_num)]
  norm_num

theorem solution_escape (E z r : ℝ) (he : 0<E) :
    E*(z-(z-4*r/E))=4*r := by field_simp; ring

theorem solution_threshold (E z r : ℝ) (he : 0<E) :
    0<z-4*r/E ↔ 4*r<E*z := by
  rw [sub_pos,div_lt_iff₀ he,mul_comm z]

end BioProblems.Proofs.IsletGridCalibration
