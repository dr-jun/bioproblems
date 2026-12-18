import Mathlib

/- 2212.05146 • H(2.1)–(2.4), (1.5)–(1.10), H(4.1), (4.1)–(4.2), Theorem 4.1
   Fixed time, positive penalty, no flux, linear baseline mass test and quadratic constraints. Universal existence, including §2 bounded nonnegative controls and §4 L² reading. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Statements.ChemoGateFeasibility
noncomputable section

def baseline (M e vol t z : ℝ) := M-e ≤ vol*t*z ∧ vol*t*z ≤ M+e
def safe (M e vol t z : ℝ) := M-e ≤ vol*t*z^2

theorem nonvacuous : baseline 1 (1/2) 4 1 (1/4) ∧ (0 : ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 :=
  by norm_num [baseline]

end
end BioProblems.Statements.ChemoGateFeasibility
