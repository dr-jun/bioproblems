import Mathlib

namespace BioProblems.Statements.BranchingHazardTail

/- Immediate risk, m3, (4)–(5), Tables 1–2, both concluding conjectures
   https://arxiv.org/src/2006.13131 -/

noncomputable def heavy (W : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ M T : ℝ, ∃ t, T ≤ t ∧ M < Real.exp (c*t) * W t


theorem nonvacuous : heavy (fun t => 1/(1+t)) := by
  intro c hc M T
  let t := max T (max 1 (8*(|M|+1)/c^2))
  have h1 : 1 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2 : 8*(|M|+1)/c^2 ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
  have h3 := (div_le_iff₀ (sq_pos_of_pos hc)).mp h2
  have ht : 0 < t := by linarith
  have h4 : 2 * |M| * t < (c*t/2)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right h3 ht.le]
  have h5 : c*t/2 ≤ Real.exp (c*t/2) := by linarith [Real.add_one_le_exp (c*t/2)]
  have he : (c*t/2)^2 ≤ Real.exp (c*t) := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ c*t/2) h5 2
    rw [sq (Real.exp _), ← Real.exp_add,show c*t/2+c*t/2=c*t by ring] at hp
    exact hp
  refine ⟨t,le_max_left _ _,?_⟩
  rw [← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity : 0 < 1+t)]
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self M) (show 0 ≤ 1+t by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg M)]

end BioProblems.Statements.BranchingHazardTail
