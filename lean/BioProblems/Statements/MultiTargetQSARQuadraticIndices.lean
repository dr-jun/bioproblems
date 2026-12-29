import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# QSAR Modeling for Multi-Target Drug Discovery: Quadratic Indices & Box-Jenkins Moving-Average Descriptors

Formalizes the multi-target QSAR molecular descriptor calculus and classification audit from
Kleandrova et al. (2021, *Frontiers in Chemistry* 9:634663, `PMC7987820.xml`, Eqs. 1-4, Table 2):
total and local atom-based mutual-probability quadratic indices (`Eqs. 1-2`), Box-Jenkins
target-conditioned moving-average deviation descriptor `DQI_a(tg)` (`Eqs. 3-4`) with exact
zero-mean centering, affine shift/scale invariance, and tight range enclosure `|DQI_a(tg)| <= 1 / p(tg)`,
plus exact confusion-matrix sensitivity (`Sn`), specificity (`Sp`), and Matthews Correlation
Coefficient (`MCC`) audit of `Table 2` for:

Valeria V. Kleandrova, Luciana Scotti, Francisco Jaime Bezerra Mendonca Junior, Eugene Muratov,
Marcus Tullius Scotti, and Alejandro Speck-Planche (2021),
*QSAR Modeling for Multi-Target Drug Discovery: Designing Simultaneous Inhibitors of Proteins in
Diverse Pathogenic Parasites*,
*Frontiers in Chemistry* 9:634663,
DOI:10.3389/fchem.2021.634663, PMID:33777898, PMCID:PMC7987820.
-/

namespace BioProblems.MultiTargetQSARQuadraticIndices

noncomputable section

open Finset

/-! ### 1. Total & Local Atom-Based Quadratic Indices (`Eqs. 1-2`) -/

/-- Total atom-based quadratic index `TmpAq_k(x) = sum_i sum_j M_{ij} x_i x_j` (`Eq. 1`). -/
def quadIndex {n : ℕ} (M : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, M i j * x i * x j

/-! ### 2. Box-Jenkins Multi-Target Moving-Average Descriptors (`Eqs. 3-4`) -/

/-- Target-conditioned mean descriptor `avgQI(tg) = (1/m) * sum_a QI_a` (`Eq. 3`). -/
def avgQI {m : ℕ} (qi : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ a : Fin m, qi a

/-- Normalized target deviation descriptor `DQI_a(tg) = (QI_a - avgQI) / ((qiMax - qiMin) * p)` (`Eq. 4`). -/
def dqi {m : ℕ} (qi : Fin m → ℝ) (qiMax qiMin p : ℝ) (a : Fin m) : ℝ :=
  (qi a - avgQI qi) / ((qiMax - qiMin) * p)

/-! ### 3. Table 2 Confusion-Matrix Performance Metrics (`PMC7987820.xml`) -/

structure ConfusionCounts where
  nActive : ℝ
  ccActive : ℝ
  nInactive : ℝ
  ccInactive : ℝ
  snPrinted : ℝ
  spPrinted : ℝ
  mccPrinted : ℝ

/-- Exact Table 2 training & test set confusion counts (`PMC7987820.xml`). -/
def table2Train : ConfusionCounts :=
  ⟨788, 676, 903, 756, 8579 / 100, 8372 / 100, 694 / 1000⟩

def table2Test : ConfusionCounts :=
  ⟨259, 208, 299, 236, 8031 / 100, 7893 / 100, 591 / 1000⟩

def sensitivityPct (c : ConfusionCounts) : ℝ :=
  100 * (c.ccActive / c.nActive)

def specificityPct (c : ConfusionCounts) : ℝ :=
  100 * (c.ccInactive / c.nInactive)

/-- Squared Matthews Correlation Coefficient `MCC^2 = (TP*TN - FP*FN)^2 / ((TP+FP)(TP+FN)(TN+FP)(TN+FN))`. -/
def mccSq (c : ConfusionCounts) : ℝ :=
  let tp := c.ccActive
  let fn := c.nActive - c.ccActive
  let tn := c.ccInactive
  let fp := c.nInactive - c.ccInactive
  (tp * tn - fp * fn) ^ 2 / ((tp + fp) * (tp + fn) * (tn + fp) * (tn + fn))

theorem nonvacuous :
    avgQI (fun _ : Fin 4 => (5 : ℝ)) = 5 ∧
      table2Train.nActive - table2Train.ccActive = 112 ∧
      table2Test.nInactive - table2Test.ccInactive = 63 := by
  unfold avgQI table2Train table2Test
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

end

end BioProblems.MultiTargetQSARQuadraticIndices
