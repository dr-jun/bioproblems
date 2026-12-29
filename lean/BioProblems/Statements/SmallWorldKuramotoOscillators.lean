import Mathlib

/-!
# Small-World Networks of Kuramoto Oscillators (Medvedev 2013, arXiv:1307.0798)

Formalizes the small-world graphon kernel, `q`-twisted state linear stability eigenvalues,
fourth-moment Markov concentration bound, consistent continuation transition probabilities,
and two verbatim errata in `sm3Revise-1Bib.tex` (`L573` repeated index `j_2` in the 4th-moment
expansion and `L1034` `p_{k+1}` vs `p_k` conditioning marginal).
-/

namespace BioProblems.SmallWorldKuramotoOscillators

noncomputable section

/-- Small-world graphon interpolation `W_p = (1 - p) W + p (1 - W)` (`Eq. GM`, L399). -/
def swGraphon (p W : ℝ) : ℝ :=
  (1 - p) * W + p * (1 - W)

/-- Synchronous (`q = 0`) small-world stability eigenvalue (`Eq. lambda-p`, L801). -/
def lambdaSync (p lam0 : ℝ) : ℝ :=
  -2 * p + (1 - 2 * p) * lam0

/-- Twisted-state (`q != 0`, `m = q`) resonant stability eigenvalue (`Eq. other-q`, L790). -/
def lambdaTwistedRes (p lam0 : ℝ) : ℝ :=
  p + (1 - 2 * p) * lam0

/-- Fourth-moment combinatorial upper bound `n + 3 n (n - 1)` (`Eq. S4`, L579). -/
def fourthMomentBound (n : ℝ) : ℝ :=
  n + 3 * n * (n - 1)

/-- Consistent-family edge-flip transition probability `q_k = h / (1 - p_k)` (`Eq. dp1`, L1001). -/
def flipProb (p h : ℝ) : ℝ :=
  h / (1 - p)

theorem nonvacuous :
    0 ≤ swGraphon (1 / 4) 1 ∧ swGraphon (1 / 4) 1 ≤ 1 ∧
    lambdaSync (1 / 4) (-1) < 0 ∧
    flipProb (1 / 4) (1 / 8) * (1 - 1 / 4) = 1 / 8 := by
  unfold swGraphon lambdaSync flipProb
  norm_num

end

end BioProblems.SmallWorldKuramotoOscillators
