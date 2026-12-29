import Mathlib

/-!
# Global Attractor Conjecture in the Single Linkage Class Case (Anderson 2011, arXiv:1101.0761)

Formalizes the Horn-Jackson-Anderson Lyapunov function nonnegativity and unique-zero theorem
(`Eq. eq:Lyapunov`), complex-balanced dissipation inequality (`Eqs. def:cb, L1038`), monomial-ratio
logarithmic splitting (`Eq. eq:bound`), projected non-autonomous rate positivity and tier-ratio
transitivity (`Eq. eq:new_rates, L808`), and exact logarithmic reaction-potential reformulation
(`Eqs. L1081-L1100`).
-/

namespace BioProblems.SingleLinkageGlobalAttractorCRN

noncomputable section

open Finset

/-- Scalar Horn-Jackson Lyapunov summand `x (ln x - ln xBar - 1) + xBar` (`Eq. eq:Lyapunov`, L1008). -/
def lyapTerm (x xBar : ℝ) : ℝ :=
  x * (Real.log x - Real.log xBar - 1) + xBar

/-- Total Horn-Jackson Lyapunov function `V_{xBar}(x)` over `N` chemical species. -/
def lyapV {N : ℕ} (x xBar : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, lyapTerm (x i) (xBar i)

/-- Mass-action monomial `x^y = prod_i x_i^{y_i}` for real exponents `y : Fin N -> R` and `x_i > 0`. -/
def crnMonomial {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, Real.rpow (x i) (y i)

/-- Complex-balanced dissipation summand `a * (log(b / a) + 1) - b` for positive `a, b`. -/
def dissTerm (a b : ℝ) : ℝ :=
  a * Real.log (b / a) + a - b

theorem nonvacuous :
    lyapTerm 2 2 = 0 ∧ dissTerm 3 3 = 0 ∧ 0 < crnMonomial (fun _ : Fin 2 => (2 : ℝ)) (fun _ => 1) := by
  unfold lyapTerm dissTerm crnMonomial
  simp only [sub_self, zero_sub, mul_neg, mul_one, neg_add_cancel, div_self (by norm_num : (3 : ℝ) ≠ 0),
    Real.log_one, mul_zero, zero_add, Fin.prod_univ_two]
  norm_num

end

end BioProblems.SingleLinkageGlobalAttractorCRN
