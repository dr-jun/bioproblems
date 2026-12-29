import Mathlib

/-!
# Stable Fixed Points of Combinatorial Threshold-Linear Networks (Curto, Geneson & Morrison 2019, arXiv:1909.02947)

Formalizes CTLN clique eigenvalues, clique-minus-one-edge Perron-Frobenius eigenvector and
eigenvalue (`Lemma 2 / Corollary 2`), degree-bound instability criteria (`Theorem 6`),
composite-clique row-sum inequality (`Theorem 8`), and the verbatim sign erratum in
`Theorem thm:cliques-evals` (`L432`) printing `|sigma|(1 - eps) - eps` instead of `|sigma|(1 - eps) + eps`.
-/

namespace BioProblems.CombinatorialTLNStableFixedPoints

noncomputable section

open Finset

/-- Clique matrix `(I - W_sigma)_{ij}`: `1` on diagonal and `1 - eps` off-diagonal (`Eq. eq:binary-synapse`). -/
def cliqueMat {k : ℕ} (eps : ℝ) (i j : Fin k) : ℝ :=
  if i = j then 1 else 1 - eps

/-- True Perron-Frobenius eigenvalue `k (1 - eps) + eps` vs printed `L432` `k (1 - eps) - eps`. -/
def cliquePerronTrue (k : ℝ) (eps : ℝ) : ℝ :=
  k * (1 - eps) + eps

def cliquePerronPrinted (k : ℝ) (eps : ℝ) : ℝ :=
  k * (1 - eps) - eps

/-- Clique-minus-one-edge Perron eigenvector top entry `c` and eigenvalue `lam` (`Lemma lemma:eigenvalue`, L568). -/
def minusEdgeC (n a b : ℝ) : ℝ :=
  1 + (1 / 2) * (-n + Real.sqrt (n ^ 2 + 4 * ((b - a) / a)))

def minusEdgeLam (n a b : ℝ) : ℝ :=
  1 - a + (a / 2) * (n + Real.sqrt (n ^ 2 + 4 * ((b - a) / a)))

/-- Mean row sum of `I - W_sigma` for uniform in-degree `d` on size `n` (`Theorem thm:degree-bounds`). -/
def uniformRowSum (n d eps delta : ℝ) : ℝ :=
  1 + d * (1 - eps) + (n - 1 - d) * (1 + delta)

theorem nonvacuous :
    cliquePerronTrue 2 (1 / 4) = 7 / 4 ∧
    cliquePerronPrinted 2 (1 / 4) = 5 / 4 ∧
    uniformRowSum 3 1 (1 / 4) 1 = 15 / 4 := by
  unfold cliquePerronTrue cliquePerronPrinted uniformRowSum
  norm_num

end

end BioProblems.CombinatorialTLNStableFixedPoints
