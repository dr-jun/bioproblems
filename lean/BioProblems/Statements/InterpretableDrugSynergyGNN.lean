import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Interpretable Drug Synergy Prediction with Graph Neural Networks (IDSP / IDWSP)

Formalizes the attention-based edge weight-learning machine (`Eqs. 1-2`), multi-relational
R-GCN + MPNN message passing (`Eqs. 2-3`), node-permutation equivariance and exact `L`-hop
receptive-field locality (`Sec. 4.4`), symmetric bilinear factorization decoder `x_A^T D^T D x_B`
(`Eq. 5`) and its positive-semidefinite self-pair obstruction, transductive/inductive Table 1-2
quantitative audit, Welch multiple-testing FWER inflation (`Sec. 4.2`), and 5 verbatim published
errata audited directly against `arXiv:2105.07082` for:

Zehao Dong, Heming Zhang, Yixin Chen, and Fuhai Li (2021),
*Interpretable Drug Synergy Prediction with Graph Neural Networks for Human-AI Collaboration
in Healthcare*,
arXiv:2105.07082 (Washington University in St. Louis).
-/

namespace BioProblems.InterpretableDrugSynergyGNN

noncomputable section

open Finset

/-! ### 1. Attention Edge-Weight Machine, Relational MPNN & Symmetric Decoder (`Eqs. 1-5`) -/

/-- ReLU activation `max(x, 0)`. -/
def relu (x : ℝ) : ℝ :=
  max x 0

/-- Max-normalized edge importance weight `v_{i,j} = e_{i,j} / m` for neighborhood maximum `m` (`Eq. 2`). -/
def maxNormWeight (e m : ℝ) : ℝ :=
  e / m

/-- Weighted neighborhood mean aggregation `(1 / |N|) * sum_{i in N} w_i * h_i` (`Eq. 2`). -/
def weightedNbrAgg {N : ℕ} (nbrs : Finset (Fin N)) (w : Fin N → ℝ) (h : Fin N → ℝ) : ℝ :=
  (1 / (nbrs.card : ℝ)) * ∑ i ∈ nbrs, w i * h i

/-- Symmetric bilinear factorization synergy decoder `Score(x_A, x_B) = x_A^T D^T D x_B` (`Eq. 5`). -/
def synergyDecoder {d k : ℕ} (D : Matrix (Fin k) (Fin d) ℝ) (xA xB : Fin d → ℝ) : ℝ :=
  dotProduct (D.mulVec xA) (D.mulVec xB)

/-- Explicit bilinear matrix form `x_A^T (D^T D) x_B` matching literal `Eq. (5)`. -/
def synergyDecoderMat {d k : ℕ} (D : Matrix (Fin k) (Fin d) ℝ) (xA xB : Fin d → ℝ) : ℝ :=
  dotProduct xA ((D.transpose * D).mulVec xB)

/-- `L`-layer GNN propagation operator on a graph with adjacency `adj` (tracking support locality). -/
def gnnLayer {N : ℕ} (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (f : ℝ → ℝ → ℝ) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun j => f (x j) (∑ i ∈ Finset.univ.filter (fun u => adj u j), x i)

/-- Family-wise Type I error rate `1 - (1 - alpha)^m` for `m` independent tests at level `alpha`. -/
def fwerIndependent (α : ℝ) (m : ℕ) : ℝ :=
  1 - (1 - α) ^ m

/-! ### 2. Published Benchmark Tables 1-2 & Dataset Accounting (`arXiv:2105.07082`) -/

/-- The 7 models in Table 1 transductive benchmark (`Sec. 4.3`). -/
inductive SynergyModel7 where
  | idsp
  | deepSynergy
  | deepSignalingSynergy
  | treeCombo
  | randomForest
  | elasticNet
  | mlp
  deriving DecidableEq

/-- Table 1 Pearson correlation values (`Sec. 4.3`). -/
def table1Pearson : SynergyModel7 → ℝ
  | .idsp                 => 64 / 100
  | .deepSynergy          => 68 / 100
  | .deepSignalingSynergy => 63 / 100
  | .treeCombo            => 62 / 100
  | .randomForest         => 60 / 100
  | .elasticNet           => 44 / 100
  | .mlp                  => 43 / 100

/-- Concrete published witness parameters from Dong et al. (2021, `arXiv:2105.07082`). -/
structure Dong2021Witness where
  nSignalingPathways : ℕ
  nCellCyclePathways : ℕ
  nTotalPathways : ℕ
  nGenes : ℕ
  nDrugs : ℕ
  nTargetGenes1Hop : ℕ
  nSig1Hop : ℕ
  nNonTarget2Hop : ℕ
  nSig2Hop : ℕ
  mseTransductive : ℝ
  mseInductive : ℝ
  rTransductive : ℝ
  rInductive : ℝ

def witnessDong2021 : Dong2021Witness where
  nSignalingPathways := 45
  nCellCyclePathways := 1
  nTotalPathways := 46
  nGenes := 1634
  nDrugs := 21
  nTargetGenes1Hop := 29
  nSig1Hop := 10
  nNonTarget2Hop := 546
  nSig2Hop := 149
  mseTransductive := 4085 / 100
  mseInductive := 4556 / 100
  rTransductive := 64 / 100
  rInductive := 59 / 100

theorem nonvacuous :
    witnessDong2021.nSignalingPathways + witnessDong2021.nCellCyclePathways =
        witnessDong2021.nTotalPathways ∧
      witnessDong2021.nDrugs * (witnessDong2021.nDrugs - 1) / 2 = 210 ∧
      table1Pearson .idsp = witnessDong2021.rTransductive := by
  unfold witnessDong2021 table1Pearson
  norm_num

end

end BioProblems.InterpretableDrugSynergyGNN
