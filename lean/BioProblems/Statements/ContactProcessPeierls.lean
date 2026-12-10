import Mathlib

/-!
# Self-Avoiding Path Peierls Percolation-Extinction Criterion for the Lattice Contact Process

Source: https://arxiv.org/abs/2609.09972 (Fernley & Jacob, Percolation of the contact process)
Seed attribution: Base contact-process definitions adapted from Left-to-Solve (`arxiv-2609.09972`,
Apache-2.0); reduction R1 and Peierls step H1 authored by @dr-jun (`PR #234584`, `PR #238013`).
-/

namespace BioProblems.Statements.ContactProcessPeierls

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

abbrev Site (d : ℕ) := Fin d → ℤ

def Nearest {d : ℕ} (x y : Site d) : Prop :=
  (∑ i : Fin d, (x i - y i).natAbs) = 1

abbrev DirectedEdge (d : ℕ) := {e : Site d × Site d // Nearest e.1 e.2}

abbrev Mark (d : ℕ) := Site d ⊕ DirectedEdge d

/-- Independent unit-rate exponential interarrival times indexed by site/edge mark and event index. -/
abbrev Clocks (d : ℕ) := (Mark d × ℕ) → ℝ

noncomputable def clockLaw (d : ℕ) : Measure (Clocks d) :=
  Measure.infinitePi (fun _ : Mark d × ℕ => expMeasure 1)

noncomputable def arrival {d : ℕ} (w : Clocks d) (mark : Mark d) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), w (mark, j)

noncomputable def arrowTime {d : ℕ} (w : Clocks d) (r : ℝ≥0)
    (e : DirectedEdge d) (k : ℕ) : ℝ :=
  arrival w (Sum.inr e) k / (r : ℝ)

/-- Graphical Harris construction of infection paths in the spatial SIS contact process. -/
inductive Reaches {d : ℕ} (w : Clocks d) (r : ℝ≥0) (origin : Site d) : Site d → ℝ → Prop
  | start : Reaches w r origin origin 0
  | wait {v : Site d} {s t : ℝ} :
      Reaches w r origin v s → s ≤ t →
        (∀ k, arrival w (Sum.inl v) k ∉ Set.Ioc s t) →
        Reaches w r origin v t
  | jump (e : DirectedEdge d) (k : ℕ) :
      0 < r → Reaches w r origin e.val.1 (arrowTime w r e k) →
        Reaches w r origin e.val.2 (arrowTime w r e k)

def Survives {d : ℕ} (w : Clocks d) (r : ℝ≥0) (v : Site d) : Prop :=
  ∀ t : ℕ, ∃ x : Site d, Reaches w r v x (t : ℝ)

/-- An infinite surviving cluster containing the origin is witnessed by arbitrarily long
self-avoiding nearest-neighbor paths of surviving sites starting at `0`. -/
def OriginPercolates {d : ℕ} (w : Clocks d) (r : ℝ≥0) : Prop :=
  ∀ n : ℕ, ∃ path : Fin (n + 1) → Site d,
    path 0 = 0 ∧ Function.Injective path ∧ (∀ i, Survives w r (path i)) ∧
    ∀ i j, i.val + 1 = j.val → Nearest (path i) (path j)

/-- Reduction step H1 (Peierls percolation-extinction criterion): if joint survival probabilities
along `n`-step self-avoiding lattice walks decay as `C q^n` with `(2d - 1) q < 1`, then percolation
of the upper invariant surviving cluster at the origin has probability zero. -/
def Target : Prop :=
  ∀ (d : ℕ) (r : ℝ≥0) (C q : ℝ),
    2 ≤ d → 0 ≤ C → 0 ≤ q → ((2 * d - 1 : ℕ) : ℝ) * q < 1 →
    (∀ (n : ℕ) (p : Fin (n + 1) → Site d),
      p 0 = 0 → Function.Injective p →
      (∀ i j, i.val + 1 = j.val → Nearest (p i) (p j)) →
      clockLaw d {w | ∀ i, Survives w r (p i)} ≤ ENNReal.ofReal (C * q ^ n)) →
    clockLaw d {w | OriginPercolates w r} = 0

/-- Non-vacuity witness: dimension `d = 2`, Peierls parameters `C = 1`, `q = 1/4`, and a valid
1-step self-avoiding nearest-neighbor walk on `ℤ²`. -/
theorem nonvacuous :
    ∃ (d : ℕ) (C q : ℝ),
      2 ≤ d ∧ 0 ≤ C ∧ 0 ≤ q ∧ ((2 * d - 1 : ℕ) : ℝ) * q < 1 ∧
      ∃ p : Fin 2 → Site d,
        p 0 = 0 ∧ Function.Injective p ∧
        (∀ i j : Fin 2, i.val + 1 = j.val → Nearest (p i) (p j)) := by
  refine ⟨2, 1, (1 : ℝ) / 4, le_rfl, zero_le_one, by norm_num, by norm_num,
    ![(0 : Site 2), Function.update (0 : Site 2) 0 1], rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h0 := congrFun hij 0
      simp at h0
    · exfalso
      have h0 := congrFun hij 0
      simp at h0
    · rfl
  · intro i j hij
    fin_cases i <;> fin_cases j
    · simp at hij
    · simp [Nearest, Fin.sum_univ_two]
    · simp at hij
    · simp at hij

end BioProblems.Statements.ContactProcessPeierls
