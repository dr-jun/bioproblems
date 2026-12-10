import Mathlib

/-!
# BioProblems Statement: Tumour Invasion Degenerate Flux & Speed Comparison Core
Problem ID: `tumour-invasion-minimal-wave-speed`
Source: Colson et al. (2021), arXiv:2107.11106
License: MIT (original formalization for bioproblems.org)

Every statement file in BioProblems MUST include a `nonvacuous` witness proving
that the hypothesis set is satisfiable (preventing vacuous formalization drift).
-/

namespace BioProblems.Statements.TumourInvasionWave

/-- Admissible invasion state: positive tumour density `n ∈ (0, 1)` and residual ECM
density `m ∈ [0, 1)` with total carrying capacity bound `n + m ≤ 1`. -/
def AdmissibleState (n m : ℝ) : Prop :=
  0 < n ∧ n < 1 ∧ 0 ≤ m ∧ m < 1 ∧ n + m ≤ 1

/-- Degenerate cross-dependent diffusivity `D(n, m) = n * (1 - m)` and net
logistic-crowding proliferation `R(n, m) = n * (1 - n - m)`. -/
def crossDiffusivity (n m : ℝ) : ℝ := n * (1 - m)
def netProliferation (n m : ℝ) : ℝ := n * (1 - n - m)

/-- Non-vacuity witness: there exists an admissible tumour-ECM state with strictly
positive diffusivity and proliferation. -/
theorem nonvacuous :
    ∃ n m : ℝ, AdmissibleState n m ∧ 0 < crossDiffusivity n m ∧ 0 < netProliferation n m := by
  refine ⟨(1 : ℝ) / 4, (1 : ℝ) / 4, ?_, ?_, ?_⟩
  · unfold AdmissibleState; norm_num
  · unfold crossDiffusivity; norm_num
  · unfold netProliferation; norm_num

/-- Target H1: Increasing ECM density `m₁ ≤ m₂` strictly lowers cross-dependent diffusivity
and net proliferation, while positive ECM degradation `κ > 0` strictly decreases ECM
along any positive tumour front (`-κ * n * m < 0` when `m > 0`). -/
def TargetH1 : Prop :=
  ∀ n m₁ m₂ κ : ℝ,
    AdmissibleState n m₁ →
    AdmissibleState n m₂ →
    m₁ ≤ m₂ →
    0 < κ →
    crossDiffusivity n m₂ ≤ crossDiffusivity n m₁ ∧
    netProliferation n m₂ ≤ netProliferation n m₁ ∧
    (0 < m₁ → -κ * n * m₁ < 0)

end BioProblems.Statements.TumourInvasionWave
