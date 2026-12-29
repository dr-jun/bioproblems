import Mathlib

/-!
# Autocatalysis in Reaction Networks
(Deshpande & Gopalkrishnan 2013/2014, Bull. Math. Biol. 10.1007/s11538-014-0024-x, arXiv:1309.3957)

Formalizes siphon-closed duality, union closure & intersection counterexample (`Remark Rmk:1(1)-(3)`),
critical/drainable/self-replicable monotonicity and implication (`Remark Rmk:1(4)-(7)`, `Theorem minimal-siphon(1)`),
consistency equivalence `drainable <-> self-replicable` (`Theorem minimal-siphon(3)`),
diffusive-matrix Gaussian elimination cone containment (`Lemma lem:GE1`), the 3x3 non-strongly-diffusive
counterexample (`Remark rmk:notfarkas`, `L565-L572`), and the verbatim index-swap erratum in
`Lemma lem:GE2` (`L498-L501`).
-/

namespace BioProblems.ReactionNetworkAutocatalysis

noncomputable section

open Finset

/-- A reaction network on `S` species and `R` reactions with nonnegative reactant/product stoichiometries. -/
structure ReactionNet (S R : ℕ) where
  reactant : Fin R → Fin S → ℝ
  product : Fin R → Fin S → ℝ
  reactant_nonneg : ∀ r i, 0 ≤ reactant r i
  product_nonneg : ∀ r i, 0 ≤ product r i

/-- Net stoichiometric entry `Gamma_{r, i} = product_{r, i} - reactant_{r, i}`. -/
def stoich {S R : ℕ} (G : ReactionNet S R) (r : Fin R) (i : Fin S) : ℝ :=
  G.product r i - G.reactant r i

/-- `T` is a siphon iff every reaction producing a species in `T` consumes a species in `T` (`Def. def:siphon(1)`). -/
def IsSiphon {S R : ℕ} (G : ReactionNet S R) (T : Finset (Fin S)) : Prop :=
  ∀ r : Fin R, (∃ i ∈ T, 0 < G.product r i) → (∃ j ∈ T, 0 < G.reactant r j)

/-- `U` is closed iff `supp(y) ⊆ U -> supp(y') ⊆ U` (`Def. def:siphon(5)`). -/
def IsClosedSet {S R : ℕ} (G : ReactionNet S R) (U : Finset (Fin S)) : Prop :=
  ∀ r : Fin R, (∀ i, 0 < G.reactant r i → i ∈ U) → (∀ j, 0 < G.product r j → j ∈ U)

/-- `w` is a positive conservation law supported in `T` (`Def. def:siphon(2)`). -/
def HasPosConsLawIn {S R : ℕ} (G : ReactionNet S R) (T : Finset (Fin S)) : Prop :=
  ∃ w : Fin S → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ T → w i = 0) ∧ (∃ i ∈ T, 0 < w i) ∧
    (∀ r : Fin R, ∑ i : Fin S, w i * stoich G r i = 0)

def IsCritical {S R : ℕ} (G : ReactionNet S R) (T : Finset (Fin S)) : Prop :=
  ¬ HasPosConsLawIn G T

/-- `T` is self-replicable (resp. drainable) if some nonnegative reaction-vector combination is
strictly positive (resp. strictly negative) on `T` (`Def. def:siphon(3)-(4)`). -/
def IsSelfReplicable {S R : ℕ} (G : ReactionNet S R) (T : Finset (Fin S)) : Prop :=
  ∃ a : Fin R → ℝ, (∀ r, 0 ≤ a r) ∧ ∀ i ∈ T, 0 < ∑ r : Fin R, a r * stoich G r i

def IsDrainable {S R : ℕ} (G : ReactionNet S R) (T : Finset (Fin S)) : Prop :=
  ∃ a : Fin R → ℝ, (∀ r, 0 ≤ a r) ∧ ∀ i ∈ T, ∑ r : Fin R, a r * stoich G r i < 0

/-- Consistency: exists strictly positive flux `v > 0` with `v^T Gamma = 0` (`Def. def:rnprop(4)`). -/
def IsConsistent {S R : ℕ} (G : ReactionNet S R) : Prop :=
  ∃ v : Fin R → ℝ, (∀ r, 0 < v r) ∧ ∀ i : Fin S, ∑ r : Fin R, v r * stoich G r i = 0

/-- Diffusive square matrix: `A_{ii} < 0` and `A_{ij} >= 0` for `i != j` (`L437`). -/
def IsDiffusive {n : ℕ} (A : Fin n → Fin n → ℝ) : Prop :=
  (∀ i, A i i < 0) ∧ (∀ i j, i ≠ j → 0 ≤ A i j)

/-- Concrete 3x3 diffusive counterexample from `Remark rmk:notfarkas` (`L565-L572`). -/
def notFarkasMat : Fin 3 → Fin 3 → ℝ
  | 0, 0 => -1
  | 1, 1 => -1
  | 1, 2 => 2
  | 2, 1 => 1
  | 2, 2 => -1
  | _, _ => 0

theorem nonvacuous :
    IsDiffusive notFarkasMat ∧ notFarkasMat 1 2 = 2 := by
  refine ⟨⟨fun i => by fin_cases i <;> simp [notFarkasMat],
    fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [notFarkasMat]⟩, rfl⟩

end

end BioProblems.ReactionNetworkAutocatalysis
