import BioProblems.Statements.CombinatorialNeuralCodePoset

/-!
# Formal Proofs for Covering Relations in the Poset of Combinatorial Neural Codes

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 combinatorial neural-code theorem
suites (`L217, L237, L508, L513, L551, L560, L614, L461-L475`) for Jeffs and Trang (2025, `arXiv:2512.04241`).
-/

namespace BioProblems.CombinatorialNeuralCodePoset

noncomputable section

open Finset

/-! ### Suite 1: Trunk Antitonicity & Union-to-Intersection Law (`L217`) -/

theorem solution_trunk_antitonicity_and_intersection_law :
    (∀ {n : ℕ} (C : Finset (Finset (Fin n))) (s t : Finset (Fin n)),
      s ⊆ t → trunk C t ⊆ trunk C s) ∧
    (∀ {n : ℕ} (C : Finset (Finset (Fin n))), trunk C ∅ = C) ∧
    (∀ {n : ℕ} (C : Finset (Finset (Fin n))) (s t : Finset (Fin n)),
      trunk C (s ∪ t) = trunk C s ∩ trunk C t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n C s t hst tau htau
    simp only [trunk, Finset.mem_filter] at htau ⊢
    exact ⟨htau.1, Finset.Subset.trans hst htau.2⟩
  · intro n C
    ext tau; simp [trunk]
  · intro n C s t
    ext tau
    simp only [trunk, Finset.mem_filter, Finset.mem_inter, Finset.union_subset_iff]
    tauto

/-! ### Suite 2: Neural-Code Morphism Empty-Set & Intersection Preservation (`L237, L513, L614`) -/

theorem solution_morphism_empty_preservation_and_intersection_homomorphism :
    -- If every defining trunk is proper (`∅ ∉ T j`), then `trunkMorph T ∅ = ∅` (`L237`)
    (∀ {n m : ℕ} (T : Fin m → Finset (Finset (Fin n))), (∀ j, ∅ ∉ T j) →
      trunkMorph T ∅ = ∅) ∧
    -- If each `T j = trunk C (s j)`, then `trunkMorph T (c1 ∩ c2) = trunkMorph T c1 ∩ trunkMorph T c2`
    -- whenever `c1, c2, c1 ∩ c2 ∈ C` (`Proposition prop:image-of-intersection`, L614)
    (∀ {n m : ℕ} (C : Finset (Finset (Fin n))) (s : Fin m → Finset (Fin n))
      (c1 c2 : Finset (Fin n)), c1 ∈ C → c2 ∈ C → c1 ∩ c2 ∈ C →
      trunkMorph (fun j => trunk C (s j)) (c1 ∩ c2) =
        trunkMorph (fun j => trunk C (s j)) c1 ∩ trunkMorph (fun j => trunk C (s j)) c2) := by
  refine ⟨?_, ?_⟩
  · intro n m T hproper
    ext j; simp [trunkMorph, hproper j]
  · intro n m C s c1 c2 hc1 hc2 hc12
    ext j
    simp only [trunkMorph, trunk, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and,
      Finset.subset_inter_iff]
    tauto

/-! ### Suite 3: Redundant Neuron Deletion Injectivity (`Corollary cor:deleteredundant`, L508) -/

theorem solution_redundant_neuron_deletion_isomorphism :
    -- If neuron `i` is redundant (`i ∈ c ↔ J ⊆ c` for some `J` with `i ∉ J` on all `c ∈ C`),
    -- then deleting `i` (`c ↦ c.erase i`) is INJECTIVE on `C` (hence a bijection onto `C.image (erase i)`)!
    ∀ {n : ℕ} (C : Finset (Finset (Fin n))) (i : Fin n) (J : Finset (Fin n)),
      i ∉ J → (∀ c ∈ C, (i ∈ c ↔ J ⊆ c)) →
      ∀ c1 ∈ C, ∀ c2 ∈ C, c1.erase i = c2.erase i → c1 = c2 := by
  intro n C i J hiJ hred c1 hc1 c2 hc2 herase
  have hJsub : ∀ c : Finset (Fin n), J ⊆ c ↔ J ⊆ c.erase i := by
    intro c
    constructor
    · intro h x hx
      exact Finset.mem_erase.mpr ⟨fun hxi => hiJ (hxi ▸ hx), h hx⟩
    · intro h x hx
      exact Finset.mem_of_mem_erase (h hx)
  have hi_iff : i ∈ c1 ↔ i ∈ c2 := by
    rw [hred c1 hc1, hred c2 hc2, hJsub c1, hJsub c2, herase]
  ext x
  by_cases hxi : x = i
  · subst hxi; exact hi_iff
  · have h1 : x ∈ c1.erase i ↔ x ∈ c2.erase i := by rw [herase]
    simpa [Finset.mem_erase, hxi] using h1

/-! ### Suite 4: Intersection-Complete Trunk Bijection (`Proposition prop:trunks-elems-bijection`, L560) -/

theorem solution_intersection_complete_trunk_bijection :
    -- `sigma ↦ trunk C sigma` is ALWAYS injective on `C`
    (∀ {n : ℕ} (C : Finset (Finset (Fin n))) (s1 s2 : Finset (Fin n)),
      s1 ∈ C → s2 ∈ C → trunk C s1 = trunk C s2 → s1 = s2) ∧
    -- Every nonempty trunk `T = trunk C tau` whose intersection `mu = T.inf id` lies in `C` equals `trunk C mu`
    (∀ {n : ℕ} (C : Finset (Finset (Fin n))) (tau mu : Finset (Fin n)),
      mu ∈ C → (∀ c ∈ trunk C tau, mu ⊆ c) → tau ⊆ mu →
      trunk C mu = trunk C tau) := by
  refine ⟨?_, ?_⟩
  · intro n C s1 s2 hs1 hs2 heq
    have h1 : s1 ∈ trunk C s2 := by rw [← heq]; simp [trunk, hs1]
    have h2 : s2 ∈ trunk C s1 := by rw [heq]; simp [trunk, hs2]
    exact Finset.Subset.antisymm (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  · intro n C tau mu _ hmin htau
    ext c
    simp only [trunk, Finset.mem_filter]
    constructor
    · rintro ⟨hc, hmuc⟩; exact ⟨hc, Finset.Subset.trans htau hmuc⟩
    · rintro ⟨hc, htauc⟩; exact ⟨hc, hmin c (Finset.mem_filter.mpr ⟨hc, htauc⟩)⟩

/-! ### Suite 5: Isolated-Subset Covering Cardinality (`L551`) & `C -> C^(1)` Example Audit (`L461-L475`) -/

theorem solution_isolated_extension_cardinality_and_clean_audit :
    -- For any `I ⊆ C` with minimal codeword `mu ∈ I`, the lifted covering code `C_{[I]}` has exact size `C.card + 1`!
    (∀ {n : ℕ} (C I : Finset (Finset (Fin n))) (mu : Finset (Fin n)),
      I ⊆ C → mu ∈ I → (coveringCode C I mu).card = C.card + 1) ∧
    -- Concrete verification of the paper's example (`L461-L475`): `C` has 6 codewords (8 trunks) and `C^(1)` has 5 codewords (7 trunks)
    (let C : Finset (Finset (Fin 3)) := {∅, {0}, {0, 1}, {1, 2}, {0, 2}, {0, 1, 2}}
     let C1 : Finset (Finset (Fin 4)) := {∅, {0, 2}, {0, 1}, {1, 3}, {0, 1, 2, 3}}
     C.card = 6 ∧ C1.card = 5 ∧ (Finset.univ.image (trunk C)).card = 8 ∧
       (Finset.univ.image (trunk C1)).card = 7) := by
  refine ⟨?_, by decide⟩
  intro n C I mu hIC hmu
  unfold coveringCode
  have hinj1 : Function.Injective (@liftCodeword n) := by
    intro a b hab
    ext x
    have hmem : Fin.castSucc x ∈ liftCodeword a ↔ Fin.castSucc x ∈ liftCodeword b := by rw [hab]
    simpa [liftCodeword] using hmem
  have hinj2 : Function.Injective (@liftWithAlpha n) := by
    intro a b hab
    have hnot : ∀ c : Finset (Fin n), Fin.last n ∉ liftCodeword c := by
      intro c hc
      rcases Finset.mem_map.mp hc with ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx
    have hlift : liftCodeword a = liftCodeword b := by
      have h1 := congrArg (fun s => s.erase (Fin.last n)) hab
      simpa [liftWithAlpha, Finset.erase_insert (hnot a), Finset.erase_insert (hnot b)] using h1
    exact hinj1 hlift
  have hdisj : Disjoint ((C \ I).image liftCodeword) (I.image liftWithAlpha) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨b, _, hb⟩
    have hlast : Fin.last n ∈ liftCodeword a := by
      rw [← hb]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_map.mp hlast with ⟨x, _, hx⟩
    exact Fin.castSucc_ne_last x hx
  have hnotmem : liftCodeword mu ∉ ((C \ I).image liftCodeword) ∪ (I.image liftWithAlpha) := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨a, ha, heq⟩
      have hameq : a = mu := hinj1 heq
      exact (Finset.mem_sdiff.mp ha).2 (hameq ▸ hmu)
    · rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
      have hlast : Fin.last n ∈ liftCodeword mu := by
        rw [← hb]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_map.mp hlast with ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_sdiff_add_card_eq_card hIC]

end

end BioProblems.CombinatorialNeuralCodePoset
