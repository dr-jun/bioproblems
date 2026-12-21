import BioProblems.Statements.VesselSinkBalance
open BioProblems.Statements.VesselSinkBalance

namespace BioProblems.Proofs.VesselSinkBalance

/- PMC4687979, protein steady-state equation after Eq. 5 and zero Neumann boundary · https://doi.org/10.4137/CIN.S35374 -/
theorem solution_counterexample (p : ℝ) (hp : 0 ≤ p) : net 1 2 1 p < 0 := by
  unfold net
  linarith
theorem solution_balance (a b d p : ℝ) (h : 0 < a+d) :
    net a b d p = 0 ↔ p = (a-b)/(a+d) := by
  unfold net
  rw [eq_div_iff h.ne']
  constructor <;> intro k <;> linarith

theorem solution_proportional (a b d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 < d) :
    let p := a/(a+b+d)
    0 ≤ p ∧ p ≤ 1 ∧ net a (b*p) d p = 0 := by
  have h : 0 < a+b+d := by positivity
  refine ⟨div_nonneg ha h.le,(div_le_one h).mpr (by linarith),?_⟩
  unfold net
  field_simp
  ring

end BioProblems.Proofs.VesselSinkBalance
