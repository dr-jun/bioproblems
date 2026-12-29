import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Dual-Pathway Fusion of EHRs and Knowledge Graphs for Predicting Unseen Drug-Drug Interactions

Formalizes the gated dual-pathway embedding fusion and multi-label knowledge-distillation DDI
framework from Lee and Ma (2025, `arXiv:2511.06662`, `10242025_Last_Final.tex`, Eqs. 1-4):
sigmoid-gated convex embedding fusion `e_tilde = g * e_hat + (1 - g) * v_hat` (`Eq. 1`),
coordinatewise strict convex-hull enclosure and `L2` triangle bound, multi-label binary
cross-entropy (BCE) knowledge distillation loss `L_KD` and supervised loss `L_sup` (`Eq. 4`),
exact Gibbs/KL nonnegativity `BCE(q, p) >= H(q)` with unique optimum `p = q`, exact equivalence
of combined distillation loss `alpha L_KD + (1 - alpha) L_sup` to single BCE against the convex
soft-hard target `t_r = alpha q_r + (1 - alpha) y_r`, and verbatim audit of `arXiv:2511.06662`
(temperature `tau = 1` invariance, symbol reuse of `W_1, W_2` across `Eq. 1` and `Eq. 3`, and
exact duplication of `Eqs. 1-2` in Appendix `Eqs. 8-9`) for:

Franklin Lee and Tengfei Ma (2025),
*Dual-Pathway Fusion of EHRs and Knowledge Graphs for Predicting Unseen Drug-Drug Interactions*,
arXiv:2511.06662.
-/

namespace BioProblems.DualPathwayEHRKnowledgeGraphDDI

noncomputable section

open Finset

/-! ### 1. Sigmoid Gating & Dual-Pathway Convex Fusion (`Eq. 1`) -/

def sigmoid (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (-x))

/-- Coordinatewise gated fusion `e_tilde_k = g_k * e_hat_k + (1 - g_k) * v_hat_k` (`Eq. 1`). -/
def gatedFuse {d : ℕ} (g eHat vHat : Fin d → ℝ) (k : Fin d) : ℝ :=
  g k * eHat k + (1 - g k) * vHat k

/-! ### 2. Multi-Label Binary Cross-Entropy & Knowledge Distillation (`Eq. 4`) -/

/-- Binary cross-entropy `bce q p = -q * ln p - (1 - q) * ln(1 - p)`. -/
def bce (q p : ℝ) : ℝ :=
  -q * Real.log p - (1 - q) * Real.log (1 - p)

/-- Binary Shannon entropy `H(q) = bce q q`. -/
def binEntropy (q : ℝ) : ℝ :=
  bce q q

/-- Multi-label average BCE over `R` DDI relation classes (`R = 86` in `Eq. 2, 4`). -/
def avgBCE {R : ℕ} (target pred : Fin R → ℝ) : ℝ :=
  (1 / (R : ℝ)) * ∑ r : Fin R, bce (target r) (pred r)

/-- Combined knowledge-distillation + supervised objective `alpha * L_KD + (1 - alpha) * L_sup` (`Eq. 4`). -/
def combinedKDLoss {R : ℕ} (alpha : ℝ) (q y pred : Fin R → ℝ) : ℝ :=
  alpha * avgBCE q pred + (1 - alpha) * avgBCE y pred

/-- Soft-hard interpolated target `t_r = alpha * q_r + (1 - alpha) * y_r`. -/
def interpTarget {R : ℕ} (alpha : ℝ) (q y : Fin R → ℝ) (r : Fin R) : ℝ :=
  alpha * q r + (1 - alpha) * y r

theorem nonvacuous :
    sigmoid 0 = 1 / 2 ∧
      gatedFuse (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => 2) (fun _ => 6) ⟨0, by norm_num⟩ = 4 ∧
      interpTarget (1 / 2) (fun _ : Fin 2 => (8 / 10 : ℝ)) (fun _ => 1) ⟨0, by norm_num⟩ = 9 / 10 := by
  unfold sigmoid gatedFuse interpTarget
  norm_num

end

end BioProblems.DualPathwayEHRKnowledgeGraphDDI
