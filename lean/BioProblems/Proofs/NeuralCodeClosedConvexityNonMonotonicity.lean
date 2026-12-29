import BioProblems.Statements.NeuralCodeClosedConvexityNonMonotonicity

/-!
# Proofs for Non-Monotonicity of Closed Convexity in Neural Codes

Complete machine-checked Lean 4 proofs for Gambacini, Jeffs, Macdonald, and Shiu (2019),
arXiv:1912.00963.
-/

namespace BioProblems.NeuralCodeClosedConvexityNonMonotonicity

theorem solution_simplicial_complex_monotone_and_link :
    StatementSimplicialComplex := by
  intro n C C1 C2 tau
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_powerset.mpr (Finset.Subset.refl c)⟩
  · intro h12 c hc
    rcases Finset.mem_biUnion.mp hc with ⟨d, hd, hcd⟩
    exact Finset.mem_biUnion.mpr ⟨d, h12 hd, hcd⟩
  · intro htau
    ext c
    simp only [simplicialComplex, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_powerset]
    constructor
    · rintro ⟨d, rfl | hd, hcd⟩
      · rcases Finset.mem_biUnion.mp htau with ⟨e, he, hte⟩
        exact ⟨e, he, Finset.Subset.trans hcd (Finset.mem_powerset.mp hte)⟩
      · exact ⟨d, hd, hcd⟩
    · rintro ⟨d, hd, hcd⟩
      exact ⟨d, Or.inr hd, hcd⟩

theorem solution_thm_notmonotone_eight_neuron_code :
    StatementNotMonotoneWitness := by
  have hmem : cw278 ∈ simplicialComplex codeNotMonotone := by
    refine Finset.mem_biUnion.mpr ⟨cw 8 [0, 1, 2, 6, 7], by decide, ?_⟩
    exact Finset.mem_powerset.mpr (by decide)
  refine ⟨by decide, by decide, hmem, ?_, by decide, by decide⟩
  exact (solution_simplicial_complex_monotone_and_link codeNotMonotone codeNotMonotone
    codeNotMonotone cw278).2.2 hmem

private lemma card_pairWord (n : ℕ) (i : Fin n) : (pairWord n i).card = 2 := by
  unfold pairWord
  have hne : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨n + i.val, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  exact Finset.card_pair hne

private lemma card_tripleWord (n : ℕ) (i : Fin n) : (tripleWord n i).card = 3 := by
  unfold tripleWord
  have h1 : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ∉
      ({⟨n + i.val, by omega⟩, ⟨2 * n, by omega⟩} : Codeword (2 * n + 1)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have h2 : (⟨n + i.val, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * n, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp only at hv
    omega
  rw [Finset.card_insert_of_notMem h1, Finset.card_pair h2]

private lemma card_fullPairsWord (n : ℕ) : (fullPairsWord n).card = 2 * n := by
  unfold fullPairsWord
  have hbij : (Finset.univ.filter (fun x : Fin (2 * n + 1) => x.val < 2 * n)).card =
      (Finset.univ : Finset (Fin (2 * n))).card := by
    refine Finset.card_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x1 _ x2 _ h
      have hv : x1.val = x2.val := congrArg (fun z : Fin (2 * n) => z.val) h
      exact Fin.ext hv
    · intro y _
      exact ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩, rfl⟩
  simpa using hbij

private lemma card_barWord (n : ℕ) : (barWord n).card = n := by
  unfold barWord
  have hbij : (Finset.univ.filter (fun x : Fin (2 * n + 1) => n ≤ x.val ∧ x.val < 2 * n)).card =
      (Finset.univ : Finset (Fin n)).card := by
    refine Finset.card_bij (fun x hx => ⟨x.val - n, by have := (Finset.mem_filter.mp hx).2; omega⟩)
      ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x1 hx1 x2 hx2 h
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      have hv := congrArg Fin.val h
      simp only at hv
      ext
      omega
    · intro y _
      refine ⟨⟨n + y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only; omega⟩, ?_⟩
      ext
      simp
  simpa using hbij

private lemma pairWord_injective (n : ℕ) : Function.Injective (pairWord n) := by
  intro i j hij
  have hmem : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ∈ pairWord n j := by
    rw [← hij]
    simp [pairWord]
  simp only [pairWord, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
  ext
  omega

private lemma tripleWord_injective (n : ℕ) : Function.Injective (tripleWord n) := by
  intro i j hij
  have hmem : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ∈ tripleWord n j := by
    rw [← hij]
    simp [tripleWord]
  simp only [tripleWord, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
  ext
  omega

theorem solution_infinite_family_An_cardinality_and_complex :
    StatementInfiniteFamilyAn := by
  intro n hn
  let S0 : NeuralCode (2 * n + 1) := {∅, topSingleton n, fullPairsWord n}
  let S1 : NeuralCode (2 * n + 1) := Finset.univ.image (pairWord n)
  let S2 : NeuralCode (2 * n + 1) := Finset.univ.image (tripleWord n)
  have hcard_full : (fullPairsWord n).card = 2 * n := card_fullPairsWord n
  have hcard_top : (topSingleton n).card = 1 := Finset.card_singleton _
  have hcard_S0 : S0.card = 3 := by
    have hne1 : (∅ : Codeword (2 * n + 1)) ∉ ({topSingleton n, fullPairsWord n} : NeuralCode (2 * n + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h)
      · have := congrArg Finset.card h; simp [hcard_top] at this
      · have := congrArg Finset.card h; simp [hcard_full] at this; omega
    have hne2 : topSingleton n ≠ fullPairsWord n := by
      intro h
      have := congrArg Finset.card h
      rw [hcard_top, hcard_full] at this
      omega
    exact (Finset.card_insert_of_notMem hne1).trans (by rw [Finset.card_pair hne2])
  have hcard_S1 : S1.card = n := by
    rw [Finset.card_image_of_injective _ (pairWord_injective n)]
    simp
  have hcard_S2 : S2.card = n := by
    rw [Finset.card_image_of_injective _ (tripleWord_injective n)]
    simp
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro c hc0 hc1
    rcases Finset.mem_image.mp hc1 with ⟨i, _, rfl⟩
    have hc2 := card_pairWord n i
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hc0
    rcases hc0 with h | h | h
    · rw [h] at hc2; simp at hc2
    · rw [h, hcard_top] at hc2; omega
    · rw [h, hcard_full] at hc2; omega
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro c hc01 hc2
    rcases Finset.mem_image.mp hc2 with ⟨i, _, rfl⟩
    have hc3 := card_tripleWord n i
    rcases Finset.mem_union.mp hc01 with hc0 | hc1
    · simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hc0
      rcases hc0 with h | h | h
      · rw [h] at hc3; simp at hc3
      · rw [h, hcard_top] at hc3; omega
      · rw [h, hcard_full] at hc3; omega
    · rcases Finset.mem_image.mp hc1 with ⟨j, _, hj⟩
      rw [← hj, card_pairWord] at hc3
      omega
  have hcard_An : (familyAn n).card = 2 * n + 3 := by
    change ((S0 ∪ S1) ∪ S2).card = 2 * n + 3
    rw [Finset.card_union_of_disjoint hdisj01_2, Finset.card_union_of_disjoint hdisj01,
      hcard_S0, hcard_S1, hcard_S2]
    omega
  have hbar_notMem : barWord n ∉ familyAn n := by
    intro hmem
    have hcb := card_barWord n
    change barWord n ∈ (S0 ∪ S1) ∪ S2 at hmem
    rcases Finset.mem_union.mp hmem with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · simp only [S0, Finset.mem_insert, Finset.mem_singleton] at h0
        rcases h0 with h | h | h
        · rw [h] at hcb; simp at hcb; omega
        · rw [h, hcard_top] at hcb; omega
        · rw [h, hcard_full] at hcb; omega
      · rcases Finset.mem_image.mp h1 with ⟨i, _, hi⟩
        have hmem_i : (⟨i.val, by omega⟩ : Fin (2 * n + 1)) ∈ barWord n := by
          rw [← hi]; simp [pairWord]
        have hcond := (Finset.mem_filter.mp hmem_i).2
        simp only at hcond
        omega
    · rcases Finset.mem_image.mp h2 with ⟨i, _, hi⟩
      have hmem_top : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) ∈ barWord n := by
        rw [← hi]; simp [tripleWord]
      have hcond := (Finset.mem_filter.mp hmem_top).2
      simp only at hcond
      omega
  have hbar_sub : barWord n ⊆ fullPairsWord n := by
    intro x hx
    have hcond := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond.2⟩
  have hbar_in_delta : barWord n ∈ simplicialComplex (familyAn n) := by
    refine Finset.mem_biUnion.mpr ⟨fullPairsWord n, ?_, Finset.mem_powerset.mpr hbar_sub⟩
    simp [familyAn]
  refine ⟨hcard_An, hbar_notMem, hbar_in_delta, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hbar_notMem, hcard_An]
  · exact (solution_simplicial_complex_monotone_and_link (familyAn n) (familyAn n) (familyAn n)
      (barWord n)).2.2 hbar_in_delta

theorem solution_goldrup_phillipson_not_max_intersection_complete :
    StatementGoldrupPhillipson := by
  unfold StatementGoldrupPhillipson
  decide

theorem solution_twentyone_codeword_neither_open_nor_closed_structure :
    StatementNeitherOpenNorClosed := by
  let max9 : NeuralCode 8 :=
    { cw 8 [0, 1, 2], cw 8 [0, 1, 3], cw 8 [0, 3, 4], cw 8 [1, 2, 3, 4],
      cw 8 [1, 5], cw 8 [1, 2, 6], cw 8 [1, 2, 7], cw 8 [2, 5, 6], cw 8 [5, 6, 7] }
  have hmax_eq : maximalCodewords codeNeitherOpenNorClosed = max9 := by
    ext c
    simp only [maximalCodewords, Finset.mem_filter]
    constructor
    · rintro ⟨hc, hmax⟩
      simp only [codeNeitherOpenNorClosed, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; exact absurd (hmax (cw 8 [0, 1, 2]) (by decide) (by decide)) (by decide)
      · exfalso; exact absurd (hmax (cw 8 [0, 1, 2]) (by decide) (by decide)) (by decide)
      · exfalso; exact absurd (hmax (cw 8 [0, 1, 3]) (by decide) (by decide)) (by decide)
      · exfalso; exact absurd (hmax (cw 8 [0, 1, 2]) (by decide) (by decide)) (by decide)
      · exfalso; exact absurd (hmax (cw 8 [0, 1, 3]) (by decide) (by decide)) (by decide)
      · exfalso; exact absurd (hmax (cw 8 [0, 1, 2]) (by decide) (by decide)) (by decide)
      · exfalso; exact absurd (hmax (cw 8 [0, 1, 3]) (by decide) (by decide)) (by decide)
      · exfalso; exact absurd (hmax (cw 8 [0, 3, 4]) (by decide) (by decide)) (by decide)
      · decide
      · decide
      · decide
      · decide
      · exfalso; exact absurd (hmax (cw 8 [1, 5]) (by decide) (by decide)) (by decide)
      · exfalso; exact absurd (hmax (cw 8 [1, 2, 7]) (by decide) (by decide)) (by decide)
      · decide
      · exfalso; exact absurd (hmax (cw 8 [2, 5, 6]) (by decide) (by decide)) (by decide)
      · exfalso; exact absurd (hmax (cw 8 [2, 5, 6]) (by decide) (by decide)) (by decide)
      · decide
      · decide
      · decide
      · decide
    · intro hc
      simp only [max9, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · refine ⟨by decide, ?_⟩
        intro d hd hsub
        simp only [codeNeitherOpenNorClosed, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | (exfalso; revert hsub; decide)
  refine ⟨by decide, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [hmax_eq]; decide
  · rw [hmax_eq]; decide

end BioProblems.NeuralCodeClosedConvexityNonMonotonicity
