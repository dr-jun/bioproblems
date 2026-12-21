import BioProblems.Statements.FollicleColourNull
open BioProblems.Statements.FollicleColourNull

namespace BioProblems.Proofs.FollicleColourNull

/- PMC4649262, Fig. 2E and Supplemental Experimental Procedures, Simulation strategy for IFE–PSU color correlation · https://doi.org/10.1016/j.stemcr.2015.09.013 -/
theorem solution_trichotomy (m g h : ℝ) (hm : 0 ≤ m) (hgh : g ≤ h) (hh : h ≤ 1) :
    0 < miss m g ∧ 0 ≤ miss m h - miss m g ∧ 0 ≤ 1 - miss m h ∧
    (1-miss m h)+(miss m h-miss m g)+miss m g = 1 := by
  refine ⟨Real.exp_pos _, sub_nonneg.mpr (Real.exp_le_exp.mpr ?_),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr ?_), by ring⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) hm
  · exact mul_nonpos_of_nonneg_of_nonpos hm (by linarith)

theorem solution_colour_inversion (m g : ℝ) (hm : 0 < m) :
    1 + Real.log (miss m g) / m = g := by
  rw [miss, Real.log_exp, mul_div_cancel_left₀ _ hm.ne']
  ring

theorem solution_shared_origin (observed baseline : ℝ) (h : baseline < 1) :
    ∀ w : ℝ, observed = w + (1-w)*baseline ↔ w=(observed-baseline)/(1-baseline) := by
  intro w
  rw [eq_div_iff (by linarith : 1-baseline ≠ 0)]
  constructor <;> intro he <;> linarith

end BioProblems.Proofs.FollicleColourNull
