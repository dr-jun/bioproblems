import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Interpreting the Mechanism of Synergism for Drug Combinations Using Attention-Based Hierarchical Graph Pooling

Formalizes the random-walk normalized graph convolution (`Eq. 1`), attention-based hierarchical
graph pooling (`Eq. 2`), ReLU-MLP pooled edge weights (`Eq. 4`), symmetric positive-semidefinite
bilinear drug-combination synergy decoder (`Eq. 6`), and the verbatim published `Eq. (2)` norm
exponent erratum (`||p^t||^{1/2} ||H_i^t||^{1/2}` instead of `||p^t||_2 ||H_i^t||_2`) present in
both `PMC10486573.xml` (*Cancers*) and `arXiv:2209.09245` (`cancers-2471026-english.tex`) for:

Zehao Dong, Heming Zhang, Yixin Chen, Philip R. O. Payne, and Fuhai Li (2023),
*Interpreting the Mechanism of Synergism for Drug Combinations Using Attention-Based Hierarchical
Graph Pooling*,
*Cancers* 15(17):4210 (arXiv:2209.09245),
DOI:10.3390/cancers15174210, PMID:37686486, PMCID:PMC10486573.
-/

namespace BioProblems.HierarchicalGraphDrugSynergyAttention

noncomputable section

open Finset

/-! ### 1. Random-Walk Graph Convolution (`Eq. 1`) -/

/-- Random-walk normalized adjacency entry `(\tilde{D}^{-1} \tilde{A})_{i,j}` (`Eq. 1`). -/
def rwNormEntry {n : ℕ} (a : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  a i j / (∑ k : Fin n, a i k)

/-- One random-walk propagation step `((\tilde{D}^{-1} \tilde{A}) x)_i` (`Eq. 1`). -/
def rwPropagate {n : ℕ} (a : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, rwNormEntry a i j * x j

/-! ### 2. Attention Scoring (`Eq. 2`, Printed vs Corrected Cosine Similarity) -/

/-- Euclidean inner product `<u, v> = sum_k u_k * v_k`. -/
def dotProd {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, u k * v k

/-- Squared Euclidean norm `||u||_2^2 = sum_k u_k^2`. -/
def sqNorm {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, (u k) ^ 2

/-- Euclidean `L2` norm `||u||_2 = sqrt(sum_k u_k^2)`. -/
def l2Norm {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  Real.sqrt (sqNorm u)

/-- Verbatim printed `Eq. (2)` attention score `(p^T H) / (||p||_2^(1/2) * ||H||_2^(1/2))`. -/
def attPrinted {d : ℕ} (p h : Fin d → ℝ) : ℝ :=
  dotProd p h / (Real.sqrt (l2Norm p) * Real.sqrt (l2Norm h))

/-- Corrected cosine-similarity attention score `(p^T H) / (||p||_2 * ||H||_2)`. -/
def attCorrected {d : ℕ} (p h : Fin d → ℝ) : ℝ :=
  dotProd p h / (l2Norm p * l2Norm h)

/-! ### 3. ReLU Edge Scoring (`Eq. 4`) & Bilinear Drug Synergy Decoder (`Eq. 6`) -/

/-- ReLU edge weight activation `e_{i,j} = max(0, z)` (`Eq. 4`). -/
def reluEdge (z : ℝ) : ℝ :=
  max 0 z

/-- Symmetric bilinear drug-combination synergy score `u_1^T D^T D u_2 = <D u_1, D u_2>` (`Eq. 6`). -/
def bilinearSynergy {m d : ℕ} (D : Fin m → Fin d → ℝ) (u1 u2 : Fin d → ℝ) : ℝ :=
  ∑ r : Fin m, (∑ j : Fin d, D r j * u1 j) * (∑ j : Fin d, D r j * u2 j)

/-- Concrete 2D witness vector `![4, 0]` demonstrating the printed `Eq. (2)` norm-exponent erratum. -/
def erratumVec : Fin 2 → ℝ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 0

theorem nonvacuous :
    dotProd erratumVec erratumVec = 16 ∧
      l2Norm erratumVec = 4 ∧
      attCorrected erratumVec erratumVec = 1 ∧
      attPrinted erratumVec erratumVec = 4 := by
  have hdot : dotProd erratumVec erratumVec = 16 := by
    unfold dotProd erratumVec; simp [Fin.sum_univ_two]; norm_num
  have hsq : sqNorm erratumVec = 16 := by
    unfold sqNorm erratumVec; simp [Fin.sum_univ_two]; norm_num
  have hl2 : l2Norm erratumVec = 4 := by
    unfold l2Norm; rw [hsq]; norm_num
  have hsr : Real.sqrt (l2Norm erratumVec) = 2 := by
    rw [hl2]; norm_num
  refine ⟨hdot, hl2, ?_, ?_⟩
  · unfold attCorrected; rw [hdot, hl2]; norm_num
  · unfold attPrinted; rw [hdot, hsr]; norm_num

end

end BioProblems.HierarchicalGraphDrugSynergyAttention
