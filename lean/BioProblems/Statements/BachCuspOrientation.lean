import Mathlib

namespace BioProblems.Statements.BachCuspOrientation

/- Metastatic cell transition ODE, five-equation cusp test, Fig. 9 and Appendix B
   https://arxiv.org/src/2203.15888 -/

noncomputable def polynomial (x r k : ℝ) :=
  (1+200*x)*(1+32*r^5*(1+x)^5)*((1-50*x)*x^3+50*(20-x)*k^3)-10000000*x*(k^3+x^3)

theorem nonvacuous : ∃ x r k : ℝ, 0<x ∧ 0<r ∧ 0<k ∧
    0.04350 < x ∧ x < 0.04351 ∧ 1.02807 < r ∧ r < 1.02808 ∧ 0.13435 < k ∧ k < 0.13436 := by
  exact ⟨0.043501,1.028071,0.134353,by norm_num⟩

end BioProblems.Statements.BachCuspOrientation
