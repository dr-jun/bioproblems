import BioProblems.Statements.BtkActivityIntegral
open BioProblems.Statements.BtkActivityIntegral

namespace BioProblems.Proofs.BtkActivityIntegral

/- PMC5417014, Eqs. 1–4, Modeling target occupancy and efficacy · https://doi.org/10.1039/c6sc03306g -/
theorem solution_occupancy_integral (y t a : ℝ) (g : ℝ → ℝ) (h : HasDerivAt g a t) :
    HasDerivAt (excess y g) (a*excess y g t) t := by
  have e : a*excess y g t = y*(Real.exp (g t)*a) := by unfold excess; ring
  rw [e]
  exact h.exp.const_mul y

theorem solution_order (y t : ℝ) (hy : 0 < y) (g f : ℝ → ℝ) :
    excess y g t < excess y f t ↔ g t < f t := by
  unfold excess
  rw [mul_lt_mul_iff_right₀ hy, Real.exp_lt_exp]

theorem solution_reversal (K D x h : ℝ) (hD : 0 < D) (hh : 0 < h) (hx : 0 ≤ x) :
    K*h/(h+x)-D < 0 ↔ h*(K/D-1) < x := by
  rw [sub_neg, div_lt_iff₀ (by linarith : 0 < h+x)]
  rw [show h*(K/D-1) = h*K/D-h by ring, sub_lt_iff_lt_add, div_lt_iff₀ hD]
  constructor <;> intro e <;> linarith

end BioProblems.Proofs.BtkActivityIntegral
