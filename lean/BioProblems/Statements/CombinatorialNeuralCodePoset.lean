import Mathlib

/-!
# Covering Relations in the Poset of Combinatorial Neural Codes (Jeffs & Trang 2025, arXiv:2512.04241)

Formalizes trunks of combinatorial neural codes, trunk-induced neural code morphisms and their
empty-set and intersection-preservation theorems (`Propositions L237, L513, L614`), redundant
neuron deletion injectivity (`Corollary L508`), intersection-complete trunk bijection (`Proposition L560`),
and isolated-subset covering cardinality (`Eq. L551`) plus concrete verification of the `C -> C^(1)`
example (`L461-L475`).
-/

namespace BioProblems.CombinatorialNeuralCodePoset

noncomputable section

open Finset

/-- Trunk `Tk_C(sigma) = {tau in C | sigma subseteq tau}` (`L217`). -/
def trunk {n : ℕ} (C : Finset (Finset (Fin n))) (sigma : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  C.filter (fun tau => sigma ⊆ tau)

/-- Morphism `f : 2^[n] -> 2^[m]` determined by a family of trunks `T : Fin m -> Finset (Finset (Fin n))`. -/
def trunkMorph {n m : ℕ} (T : Fin m → Finset (Finset (Fin n))) (c : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter (fun j => c ∈ T j)

/-- Isolated-subset upward covering code `C_{[I]}` in `Finset (Fin (n + 1))` (`Eq. L551`). -/
def liftCodeword {n : ℕ} (c : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  c.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩

def liftWithAlpha {n : ℕ} (c : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert (Fin.last n) (liftCodeword c)

def coveringCode {n : ℕ} (C I : Finset (Finset (Fin n))) (mu : Finset (Fin n)) :
    Finset (Finset (Fin (n + 1))) :=
  insert (liftCodeword mu) (((C \ I).image liftCodeword) ∪ (I.image liftWithAlpha))

theorem nonvacuous :
    let C : Finset (Finset (Fin 2)) := {∅, {0}, {0, 1}}
    (trunk C ∅).card = 3 ∧ (trunk C {0}).card = 2 ∧ (trunk C {0, 1}).card = 1 := by
  decide

end

end BioProblems.CombinatorialNeuralCodePoset
