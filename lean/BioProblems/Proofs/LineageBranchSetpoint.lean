import BioProblems.Statements.LineageBranchSetpoint
open BioProblems.Statements.LineageBranchSetpoint

namespace BioProblems.Proofs.LineageBranchSetpoint

/- PMC4378012 · Eqs. 1–4, Figs. 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4378012/ -/
theorem solution_setpoint (r k a x : ℝ) (h : r+k+a ≠ 0) (hx : 0 < x) :
    (2*(r/(r+k+a))-1)*x=0 ↔ a=r-k := by
  rw [mul_eq_zero, or_iff_left hx.ne']
  field_simp
  constructor <;> intro g <;> linarith

theorem solution_branch (v d x dp dr : ℝ)
    (hv : 0 < v) (hd : 0 < d) (hx : 0 < x) (hp : dp ≤ 0) (hr : dr < 0) :
    traceAt v d x dp < 0 ∧ 0 < -(2*v*x*dr)*(2*v) := by
  unfold traceAt
  exact ⟨sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp) hd),
    mul_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hr)) (by positivity)⟩

theorem solution_transfer (v d x dr : ℝ) :
    traceAt v d x (-dr) < 0 ↔ -2*v*x*dr < d := by
  unfold traceAt
  constructor <;> intro h <;> linarith


theorem solution_dissipation (x xstar f h : ℝ) (hf : f*(h-xstar) ≤ 0) :
    (x-xstar)*f-f*(x-h) ≤ 0 := by linarith

end BioProblems.Proofs.LineageBranchSetpoint
