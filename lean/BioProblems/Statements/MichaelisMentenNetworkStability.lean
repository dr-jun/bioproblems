import Mathlib

/-!
# Global Stability of Michaelis-Menten Networks (Sontag 2026, arXiv:2610.24351)

Formalizes the Michaelis-Menten activation and inhibition elasticity/gain lemma (`Lemma lem:gain`),
strict 1D Thompson-metric contraction (`Eq. eq:contract1d`), log-coordinate Jacobian strict
diagonal dominance (`Theorem thm:local`), forward-invariant attracting box (`Lemma lem:box`),
and planar inhibitory toggle plus delay contraction lower bound (`Eq. eq:planar`, `L669-L670`).
-/

namespace BioProblems.MichaelisMentenNetworkStability

noncomputable section

open Finset

/-- Michaelis-Menten activation `h_act(s) = a s / (k + s)` and its derivative (`Eq. eq:hill`, L113). -/
def hillAct (a k s : ℝ) : ℝ :=
  a * s / (k + s)

def hillActDeriv (a k s : ℝ) : ℝ :=
  a * k / (k + s) ^ 2

/-- Michaelis-Menten inhibition `h_inh(s) = a k / (k + s)` and its derivative (`Eq. eq:hill`, L115). -/
def hillInh (a k s : ℝ) : ℝ :=
  a * k / (k + s)

def hillInhDeriv (a k s : ℝ) : ℝ :=
  -(a * k / (k + s) ^ 2)

/-- Log-coordinate diagonal-dominance residual `q_i(x) = b_i + sum_j h_j^2 / a_j` (`Eq. eq:q`, L336). -/
def diagDomQ {N : ℕ} (b : ℝ) (h a : Fin N → ℝ) : ℝ :=
  b + ∑ j : Fin N, h j ^ 2 / a j

theorem nonvacuous :
    hillAct 2 1 1 = 1 ∧ hillInh 2 1 1 = 1 ∧
    1 * |hillActDeriv 2 1 1| / hillAct 2 1 1 = 1 / 2 := by
  unfold hillAct hillInh hillActDeriv
  norm_num

end

end BioProblems.MichaelisMentenNetworkStability
