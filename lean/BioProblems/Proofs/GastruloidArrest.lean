import BioProblems.Statements.GastruloidArrest
open BioProblems.Statements.GastruloidArrest

namespace BioProblems.Proofs.GastruloidArrest

/- eq:activator, eq:repressor, eq:boundary_a/b, Figs 1 and 3 · https://arxiv.org/abs/2507.18887 -/
theorem solution_equality (a : ℝ) (ha : 0 < a) (n : ℕ) :
    production a a n = 1/2 ∧ production a a n ≠ 0 := by
  have h : production a a n = 1/2 := by
    unfold production
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  exact ⟨h,by rw [h]; norm_num⟩
theorem solution_growth (v w k : ℝ) (hv : 0<v) (hw : v<w) (hk : 0<k) :
    k/w < k/v := div_lt_div_of_pos_left hk hv hw
theorem solution_rate : (0.25:ℝ)*0.14=0.035 := by norm_num

end BioProblems.Proofs.GastruloidArrest
