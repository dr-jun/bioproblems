import BioProblems.Statements.FateSupplyRecovery
open BioProblems.Statements.FateSupplyRecovery

namespace BioProblems.Proofs.FateSupplyRecovery

/- eq.reaction.field, eq.bifurcation.param, eq.mf.oscillations, eq.mf.eigenvalues, spatial and clone analyses
   https://arxiv.org/src/1901.03903 -/

theorem solution_lyapunov (x h p y m : ℝ) (hx : 0 < x) (hh : 0 < h) :
    (1-2*p*m/x)*growth x h+(2*h-1)/h*support x h p y m =
      (2*h-1)/h*(p-y+2*p*m*(1/2-h)) := by
  unfold growth support
  field_simp
  ring

theorem solution_decay (h p y m : ℝ) (hh : 0 < h) (hp : 0 < p) (hm : 0 ≤ m)
    (ho : (2*h-1)*(y-p) > 0) :
    (2*h-1)/h*(p-y+2*p*m*(1/2-h)) < 0 := by
  rw [div_mul_eq_mul_div, div_neg_iff]
  right
  exact ⟨by nlinarith [mul_nonneg (mul_nonneg hp.le hm) (sq_nonneg (2*h-1))], hh⟩

theorem solution_frequency (u t : ℝ) (hu : 0 < u) :
    0 < 8*u*t-(u+2)^2 ↔ (u+2)^2/(8*u)<t := by
  rw [div_lt_iff₀ (by positivity : 0 < 8*u)]
  constructor <;> intro h <;> linarith

theorem solution_reflection (A : ℝ) (ha : 0 < A) :
    A * Real.cosh (Real.pi - -Real.pi) ≠ A * Real.cosh (Real.pi - Real.pi) := by
  rw [sub_self, Real.cosh_zero, mul_one]
  exact ne_of_gt (lt_mul_of_one_lt_right ha (Real.one_lt_cosh.mpr (by linarith [Real.pi_pos])))

theorem solution_corrected_periodic (A : ℝ) :
    A*Real.cosh (Real.pi - |-Real.pi|) = A*Real.cosh (Real.pi - |Real.pi|) := by
  rw [abs_neg]

end BioProblems.Proofs.FateSupplyRecovery
