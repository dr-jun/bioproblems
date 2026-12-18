import Mathlib

namespace BioProblems.Statements.StemCellDiffusionBalance

noncomputable section

/-! Goto & Kaneko, arXiv:1303.7319. Compare the literal parenthesization
of (2) with α in the Differentiation subsection. Only the diffusive part
is considered. The cell count is fixed between successive divisions. -/
open Finset

def meanY {n : ℕ} (y : Fin n → ℝ) : ℝ := (∑ j, y j) / n
def literal {n : ℕ} (D : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  D / n * ((∑ j, y j) - y i)
def mixing {n : ℕ} (D : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  D * (meanY y - y i)
def spread {n : ℕ} (y : Fin n → ℝ) : ℝ := ∑ i, (y i - meanY y)^2

def TargetBalance : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (D : ℝ) (y : Fin n → ℝ), ∑ i, mixing D y i = 0

theorem nonvacuous :
    mixing 2 ![(1:ℝ)/4,3/4] 0 = 1/2 ∧ mixing 2 ![(1:ℝ)/4,3/4] 1 = -1/2 := by
  norm_num [mixing, meanY, Fin.sum_univ_two]

end

end BioProblems.Statements.StemCellDiffusionBalance
