import BioProblems.Statements.RadialTissueThreshold
open BioProblems.Statements.RadialTissueThreshold

namespace BioProblems.Proofs.RadialTissueThreshold

/- eq:model, eq:regular-data, eq:remodeling-condition, thm:boundedness, thm:decay, thm:mass · https://arxiv.org/abs/2611.41518 -/
theorem solution_sign (m k : ℝ) (hm : 0< m) : 0<loadGap m k ↔ 8*Real.pi< m*k := by
  unfold loadGap
  rw [mul_pos_iff_of_pos_left hm,sub_pos]
theorem solution_coercive (m k : ℝ) (h : m*k<8*Real.pi) :
    ∃ s : ℝ, m*k < 8*Real.pi*s ∧ s<1 := by
  let s := (m*k/(8*Real.pi)+1)/2
  have h1 : m*k/(8*Real.pi) < 1 := (div_lt_one (by positivity)).mpr h
  exact ⟨s,(div_lt_iff₀ (by positivity : 0<(8*Real.pi))).mp
    (by unfold s; linarith) |>.trans_eq (mul_comm _ _), by unfold s;linarith⟩
theorem solution_renewal (m e w : ℝ) (hm : e< m) (he : 0≤e) (hw : 0<w) :
    -m*w+e*w*(1-w) ≤ -(m-e)*w ∧ -(m-e)*w<0 := by
  constructor
  · nlinarith [mul_nonneg he (sq_nonneg w)]
  · exact mul_neg_of_neg_of_pos (by linarith) hw
theorem solution_energy (u v w k e : ℝ) :
    -k*u*(-v*w+e*w*(1-w))=k*u*w*(v-e+e*w) := by ring

end BioProblems.Proofs.RadialTissueThreshold
