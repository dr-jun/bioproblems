import Mathlib

/-!
# Coercivity, Collision-Barrier Confinement, and Smooth Descent Convergence for OPLS Protein Energy

Source: https://arxiv.org/abs/1810.03358 (Yakovlev, Anikin, Bolshakova, Gasnikov, Gornov & Ermak)
Seed attribution: Adapted from Left-to-Solve (`arxiv-1810.03358`, statement authored by @dr-jun,
Apache-2.0) with added non-vacuity witness.
-/

namespace BioProblems.Statements.OPLSProteinCoercivity

open scoped BigOperators

noncomputable section

/-- Three-dimensional atomic coordinate space `ℝ³`. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Conformation of an `N`-atom protein structure in `(ℝ³)^N`. -/
abbrev Conformation (N : ℕ) := Fin N → R3

/-- Pairwise nonbonded OPLS interaction energy (Lennard-Jones 12-6 plus Coulomb) at distance `r`. -/
def nonbondedPairEnergy (ε σ α r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6) + α / r

/-- A covalent bond term `K (r - r₀)²` between atoms `i` and `j`. -/
structure BondTerm (N : ℕ) where
  i : Fin N
  j : Fin N
  K : ℝ
  r₀ : ℝ

/-- Bond-stretching energy `E_stretch(x) = ∑_b K_b (‖x_{i_b} - x_{j_b}‖ - r_{0,b})²`. -/
def stretchEnergy {N : ℕ} (bonds : List (BondTerm N)) (x : Conformation N) : ℝ :=
  (bonds.map fun b => b.K * (‖x b.i - x b.j‖ - b.r₀) ^ 2).sum

/-- Total nonbonded OPLS energy `E_vdw(x) + E_cul(x)` summed over all unordered pairs `i < j`. -/
def nonbondedEnergy {N : ℕ} (ε σ q : Fin N → ℝ) (C_cul : ℝ) (x : Conformation N) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
    nonbondedPairEnergy
      (Real.sqrt (ε i * ε j))
      (Real.sqrt (σ i * σ j))
      (C_cul * q i * q j)
      ‖x i - x j‖

/-- Total OPLS macromolecular energy combining stretch, nonbonded (LJ + Coulomb), and auxiliary
angle-bending plus torsion terms. -/
def oplsEnergy {N : ℕ} (bonds : List (BondTerm N)) (ε σ q : Fin N → ℝ) (C_cul : ℝ)
    (auxEnergy : Conformation N → ℝ) (x : Conformation N) : ℝ :=
  stretchEnergy bonds x + nonbondedEnergy ε σ q C_cul x + auxEnergy x

/-- A protein conformation is collision-free if all distinct atoms have positive separation. -/
def IsCollisionFree {N : ℕ} (x : Conformation N) : Prop :=
  ∀ i j : Fin N, i ≠ j → 0 < ‖x i - x j‖

/-- Standard Euclidean gradient `∇E(x) ∈ ℝ^m` represented via the Riesz dual of `fderiv`. -/
def gradRn {m : ℕ} (E : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm (fderiv ℝ E x)

/-- Fixed-step gradient descent iteration `x_{t+1} = x_t - L⁻¹ • ∇E(x_t)`. -/
def gdStep {m : ℕ} (E : EuclideanSpace ℝ (Fin m) → ℝ) (L : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)
  | 0, x₀ => x₀
  | t + 1, x₀ =>
      let xt := gdStep E L t x₀
      xt - L⁻¹ • gradRn E xt

/-- Pairwise coercivity & collision barrier, arbitrary `N`-atom OPLS macromolecular sublevel
confinement, and `O(1/k)` stationary-point descent convergence on `L`-smooth energy landscapes. -/
def Target : Prop :=
  (∀ (ε σ α : ℝ), 0 < ε → 0 < σ →
    (∃ M : ℝ, ∀ r : ℝ, 0 < r → M ≤ nonbondedPairEnergy ε σ α r) ∧
    (∀ E_cap : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → nonbondedPairEnergy ε σ α r ≤ E_cap → δ ≤ r)) ∧
  (∀ (N : ℕ) (bonds : List (BondTerm N)) (ε σ q : Fin N → ℝ) (C_cul : ℝ)
    (auxEnergy : Conformation N → ℝ) (M_aux : ℝ),
    (∀ b ∈ bonds, 0 ≤ b.K) →
    (∀ i, 0 < ε i) →
    (∀ i, 0 < σ i) →
    (∀ x, M_aux ≤ auxEnergy x) →
    (∃ E_min : ℝ, ∀ x : Conformation N, IsCollisionFree x →
      E_min ≤ oplsEnergy bonds ε σ q C_cul auxEnergy x) ∧
    (∀ E_cap : ℝ, ∃ δ : ℝ, 0 < δ ∧
      ∀ x : Conformation N, IsCollisionFree x →
        oplsEnergy bonds ε σ q C_cul auxEnergy x ≤ E_cap →
        ∀ i j : Fin N, i ≠ j → δ ≤ ‖x i - x j‖)) ∧
  (∀ (m : ℕ) (E : EuclideanSpace ℝ (Fin m) → ℝ) (L E_inf : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin m)),
    0 < L →
    Differentiable ℝ E →
    (∀ x y, ‖gradRn E x - gradRn E y‖ ≤ L * ‖x - y‖) →
    (∀ x, E_inf ≤ E x) →
    (∀ t : ℕ,
      E (gdStep E L (t + 1) x₀) ≤ E (gdStep E L t x₀) - (1 / (2 * L)) * ‖gradRn E (gdStep E L t x₀)‖ ^ 2) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃ t < k, ‖gradRn E (gdStep E L t x₀)‖ ^ 2 ≤ 2 * L * (E x₀ - E_inf) / (k : ℝ)))

/-- Non-vacuity witness: zero-energy equilibrium distance `r = σ = 1` for uncharged Lennard-Jones pair
and collision-free 1-atom conformation. -/
theorem nonvacuous :
    (∃ ε σ α r : ℝ, 0 < ε ∧ 0 < σ ∧ 0 < r ∧ nonbondedPairEnergy ε σ α r = 0) ∧
    (∃ x : Conformation 1, IsCollisionFree x) :=
  ⟨⟨1, 1, 0, 1, zero_lt_one, zero_lt_one, zero_lt_one, by simp [nonbondedPairEnergy]⟩,
   ⟨fun _ => 0, fun i j hij => absurd (Subsingleton.elim i j) hij⟩⟩

end

end BioProblems.Statements.OPLSProteinCoercivity
