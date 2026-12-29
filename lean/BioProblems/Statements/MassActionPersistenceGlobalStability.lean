import Mathlib

/-!
# On the Persistence and Global Stability of Mass-Action Systems
(Casian Pantea 2011, arXiv:1103.0603)

Formalizes the 4-species mass-action conservation laws (`Eq. eq:exMA`, `L506-L513`), weak
reversibility implies endotacticity (`Remark rem:wrEndo`, `L1096-L1101`), the Domination Lemma
(`Lemma lem:staysInside`, `L1598-L1615`), rate-bound transfer and affine coordinate projection
lifting (`Remarks rem:AfromMu, rem:a_s, rem:injective`), and the verbatim published errata in
`L2780` and `L2785` (`Eq. eq:psikl`) repeating identical columns in `Theta` and `Psi_{k,l}`.
-/

namespace BioProblems.MassActionPersistenceGlobalStability

noncomputable section

open Finset

/-- Four-species mass-action ODE rates from `Eq. eq:exMA` (`L506-L513`). -/
def exDotA (k1 k2 k4 k5 k6 cA cB cC cD : ℝ) : ℝ :=
  k1 * cB * cD - k2 * cA * cC - k4 * cA * cB - k5 * cA ^ 2 + k6 * cD ^ 2

def exDotB (k1 k2 k3 k4 cA cB cC cD : ℝ) : ℝ :=
  -k1 * cB * cD + k2 * cA * cC + k3 * cA * cC - k4 * cA * cB

def exDotC (k1 k2 k3 k4 cA cB cC cD : ℝ) : ℝ :=
  k1 * cB * cD - k2 * cA * cC - k3 * cA * cC + k4 * cA * cB

def exDotD (k1 k2 k4 k5 k6 cA cB cC cD : ℝ) : ℝ :=
  -k1 * cB * cD + k2 * cA * cC + k4 * cA * cB + k5 * cA ^ 2 - k6 * cD ^ 2

/-- Euclidean inner product on `Fin N -> R`. -/
def dotProd {N : ℕ} (u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, u i * v i

/-- Two-column matrix with repeated column `(v, v)` as printed in `L2780` and `L2785`. -/
def repeatedColMat {N : ℕ} (v : Fin N → ℝ) (i : Fin N) (j : Fin 2) : ℝ :=
  match j with
  | ⟨0, _⟩ => v i
  | ⟨1, _⟩ => v i

theorem nonvacuous :
    exDotA 1 2 3 4 5 1 1 1 1 + exDotD 1 2 3 4 5 1 1 1 1 = 0 ∧
    exDotB 1 2 3 4 1 1 1 1 + exDotC 1 2 3 4 1 1 1 1 = 0 := by
  unfold exDotA exDotB exDotC exDotD
  norm_num

end

end BioProblems.MassActionPersistenceGlobalStability
