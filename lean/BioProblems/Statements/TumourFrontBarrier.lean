import Mathlib

namespace BioProblems.Statements.TumourFrontBarrier

/- PMC12314015, Eqs. 1–10, travelling coordinate and auxiliary derivative · https://doi.org/10.1038/s41598-025-13088-y -/
def recursion (D : ℕ → ℝ) (l : ℝ) := ∀ n, D (n+2)=l^2*D n
theorem nonvacuous : recursion (fun n => 2^n) 2 := by
  intro n
  simp [pow_add,mul_comm]

end BioProblems.Statements.TumourFrontBarrier
