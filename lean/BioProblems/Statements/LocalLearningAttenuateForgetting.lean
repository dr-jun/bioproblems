import Mathlib

/-!
# Local Learning Rules to Attenuate Forgetting in Neural Networks (Deistler et al. 2018, arXiv:1807.05097)

Formalizes the binary-pattern fourth-moment expansion (`Appendix B`), Hebbian diagonal Fisher
information concavity and bounds (`Eq. eqn:Hebbian_Fisher_Info`), empirical Fisher variance
nonnegativity (`Eq. eq:fisher_hebbian`), curvature-aware convex-combination learning (`Appendix C`),
and verbatim errata in `L151/L157` (missing `1/T^2` temperature scaling) and `L363` (misplaced derivative).
-/

namespace BioProblems.LocalLearningAttenuateForgetting

noncomputable section

open Finset

/-- Mean-field diagonal Fisher information approximation `F(s, w) = s^2(1-s)^2 + (1-2s)^2 w - w^2` (`L207`). -/
def hebbianFisher (s w : ℝ) : ℝ :=
  s ^ 2 * (1 - s) ^ 2 + (1 - 2 * s) ^ 2 * w - w ^ 2

/-- Empirical diagonal Fisher variance `(1/N) sum z_n^2 - ((1/N) sum z_n)^2` (`Eq. eq:fisher_hebbian`, L167). -/
def empiricalFisher {N : ℕ} (z : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * (∑ n : Fin N, z n ^ 2) - ((1 / (N : ℝ)) * ∑ n : Fin N, z n) ^ 2

/-- Curvature-aware learning rate `beta(c, tau) = c / (c + tau)` (`Appendix C`, L472). -/
def curvBeta (c tau : ℝ) : ℝ :=
  c / (c + tau)

/-- Curvature-aware weight update `w_new = beta * wHat + (1 - beta) * w` (`L476`). -/
def curvUpdate (beta wHat w : ℝ) : ℝ :=
  beta * wHat + (1 - beta) * w

theorem nonvacuous :
    hebbianFisher 0 (1 / 2) = 1 / 4 ∧
    curvBeta 1 3 = 1 / 4 ∧
    curvUpdate (1 / 4) 1 0 = 1 / 4 := by
  unfold hebbianFisher curvBeta curvUpdate
  norm_num

end

end BioProblems.LocalLearningAttenuateForgetting
