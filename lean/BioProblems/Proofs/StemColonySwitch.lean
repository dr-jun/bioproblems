import BioProblems.Statements.StemColonySwitch
open BioProblems.Statements.StemColonySwitch

namespace BioProblems.Proofs.StemColonySwitch

/- PMC11178500, Fig. 7 and Methods Eqs 1–8 · https://doi.org/10.1038/s41556-024-01415-w -/
theorem solution_switch (z : ℝ) (h : 0≤z) : activity z ≥ 1/2 ↔ z ≤ 1 := by
  unfold activity
  rw [ge_iff_le,le_div_iff₀ (by positivity)]
  constructor <;> intro h' <;> linarith
theorem solution_order (x y : ℝ) (hx : 0 ≤ x) (hy : x<y) :
    activity y < activity x := by
  apply one_div_lt_one_div_of_lt (by linarith) (by linarith)
theorem solution_midpoint (n : ℕ) (hn : 0<n) : (0:ℝ)^n = 0 ∧ activity ((1:ℝ)^n)=1/2 := by
  simp [zero_pow (Nat.ne_of_gt hn), activity]
  norm_num

end BioProblems.Proofs.StemColonySwitch
