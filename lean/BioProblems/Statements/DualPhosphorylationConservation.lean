import Mathlib

/-!
# BioProblems Statement: Dual Phosphorylation Stoichiometric Conservation & Enzyme Complexes
Problem ID: `dual-phosphorylation-monostationarity`
Source: arXiv:2409.16234 (2024)
License: MIT
-/

namespace BioProblems.Statements.DualPhosphorylationConservation

/-- 12 mass-action kinetic rate constants for distributive dual phosphorylation:
`S₀ + E ⇌ ES₀ → S₁ + E ⇌ ES₁ → S₂ + E` and `S₂ + F ⇌ FS₂ → S₁ + F ⇌ FS₁ → S₀ + F`. -/
structure Rates where
  k1 : ℝ
  k2 : ℝ
  k3 : ℝ
  k4 : ℝ
  k5 : ℝ
  k6 : ℝ
  k7 : ℝ
  k8 : ℝ
  k9 : ℝ
  k10 : ℝ
  k11 : ℝ
  k12 : ℝ

/-- 9 nonnegative species concentrations in the dual phosphorylation network. -/
structure State where
  S0 : ℝ
  S1 : ℝ
  S2 : ℝ
  E : ℝ
  F : ℝ
  ES0 : ℝ
  ES1 : ℝ
  FS2 : ℝ
  FS1 : ℝ

def dS0 (r : Rates) (x : State) : ℝ := -r.k1 * x.S0 * x.E + r.k2 * x.ES0 + r.k12 * x.FS1
def dS1 (r : Rates) (x : State) : ℝ :=
  r.k3 * x.ES0 - r.k4 * x.S1 * x.E + r.k5 * x.ES1 + r.k9 * x.FS2 - r.k10 * x.S1 * x.F + r.k11 * x.FS1
def dS2 (r : Rates) (x : State) : ℝ := r.k6 * x.ES1 - r.k7 * x.S2 * x.F + r.k8 * x.FS2
def dE (r : Rates) (x : State) : ℝ :=
  -r.k1 * x.S0 * x.E + (r.k2 + r.k3) * x.ES0 - r.k4 * x.S1 * x.E + (r.k5 + r.k6) * x.ES1
def dF (r : Rates) (x : State) : ℝ :=
  -r.k7 * x.S2 * x.F + (r.k8 + r.k9) * x.FS2 - r.k10 * x.S1 * x.F + (r.k11 + r.k12) * x.FS1
def dES0 (r : Rates) (x : State) : ℝ := r.k1 * x.S0 * x.E - (r.k2 + r.k3) * x.ES0
def dES1 (r : Rates) (x : State) : ℝ := r.k4 * x.S1 * x.E - (r.k5 + r.k6) * x.ES1
def dFS2 (r : Rates) (x : State) : ℝ := r.k7 * x.S2 * x.F - (r.k8 + r.k9) * x.FS2
def dFS1 (r : Rates) (x : State) : ℝ := r.k10 * x.S1 * x.F - (r.k11 + r.k12) * x.FS1

/-- Non-vacuity witness: explicit positive rate constants and positive steady-state
complex concentrations satisfying `dES0 = 0`, `dES1 = 0`, `dFS2 = 0`, `dFS1 = 0`. -/
theorem nonvacuous :
    ∃ (r : Rates) (x : State),
      0 < r.k1 ∧ 0 < r.k2 ∧ 0 < r.k3 ∧ 0 < x.S0 ∧ 0 < x.E ∧ 0 < x.ES0 ∧
      dES0 r x = 0 ∧ dES1 r x = 0 ∧ dFS2 r x = 0 ∧ dFS1 r x = 0 := by
  refine ⟨⟨2, 1, 1, 2, 1, 1, 2, 1, 1, 2, 1, 1⟩, ⟨1, 1, 1, 1, 1, 1, 1, 1, 1⟩, ?_⟩
  unfold dES0 dES1 dFS2 dFS1
  norm_num

/-- Target H1: Exact stoichiometric conservation of total substrate, total kinase, and
total phosphatase for arbitrary rate vectors, plus exact steady-state complex elimination. -/
def TargetH1 : Prop :=
  ∀ (r : Rates) (x : State),
    (dS0 r x + dS1 r x + dS2 r x + dES0 r x + dES1 r x + dFS2 r x + dFS1 r x = 0) ∧
    (dE r x + dES0 r x + dES1 r x = 0) ∧
    (dF r x + dFS2 r x + dFS1 r x = 0) ∧
    (0 < r.k2 + r.k3 → dES0 r x = 0 → x.ES0 = r.k1 * x.S0 * x.E / (r.k2 + r.k3))

end BioProblems.Statements.DualPhosphorylationConservation
