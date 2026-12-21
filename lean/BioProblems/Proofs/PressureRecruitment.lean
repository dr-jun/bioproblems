import BioProblems.Statements.PressureRecruitment
open BioProblems.Statements.PressureRecruitment

namespace BioProblems.Proofs.PressureRecruitment

/- PMC11614875, multiscale model, pressure-dependent S transition, velocity and recruitment equations · https://doi.org/10.1038/s41540-024-00472-z -/
theorem solution_gate (x : ℝ) : 0 ≤ gate x ∧ gate x ≤ 1 := by
  exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
theorem solution_different_fields :
    gate 0 + gate 1 = gate (1/2)+gate (1/2) ∧ gate 2 = gate 1 := by norm_num [gate]
theorem solution_cancel (b u : ℝ) (hb : 0 ≤ b) (hh : b ≤ 1) (hu : -1 ≤ u) :
    (1-2*b)^2 ≤ (1-b)^2+b^2+2*b*(1-b)*u := by
  nlinarith [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hh))
    (show 0 ≤ 1+u by linarith)]
theorem solution_probability (r t : ℝ) (hr : 0 < r) :
    r*t ≤ 1 ↔ t ≤ 1/r := by rw [le_div_iff₀ hr,mul_comm]

end BioProblems.Proofs.PressureRecruitment
