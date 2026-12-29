import BioProblems.Statements.ReactionNetworkAutocatalysis

/-!
# Formal Proofs for Autocatalysis in Reaction Networks

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
the verbatim index-swap erratum in `Lemma lem:GE2` (`L498-L501`) for Deshpande & Gopalkrishnan
(2013/2014, *Bull. Math. Biol.* `10.1007/s11538-014-0024-x`, `arXiv:1309.3957`).
-/

namespace BioProblems.ReactionNetworkAutocatalysis

noncomputable section

open Finset

/-! ### Suite 1: Siphon-Closed Duality, Union Closure & Intersection Counterexample (`Remark Rmk:1(1)-(3)`) -/

theorem solution_siphon_closed_duality_union_and_intersection_counterexample :
    -- (1) `T` is a siphon iff `Tᶜ` is closed (`Remark Rmk:1(1)`, L361)
    (∀ {S R : ℕ} (G : ReactionNet S R) (T : Finset (Fin S)),
      IsSiphon G T ↔ IsClosedSet G Tᶜ) ∧
    -- (2) Union of two siphons is a siphon (`Remark Rmk:1(2)`, L366)
    (∀ {S R : ℕ} (G : ReactionNet S R) (T1 T2 : Finset (Fin S)),
      IsSiphon G T1 → IsSiphon G T2 → IsSiphon G (T1 ∪ T2)) ∧
    -- (3) Counterexample (`Remark Rmk:1(3)`, L368): `{X + Y -> Y, X + Z -> Y}` has siphons
    -- `{X, Y}` and `{Y, Z}` whose intersection `{Y}` is NOT a siphon!
    (∃ G : ReactionNet 3 2,
      let T1 : Finset (Fin 3) := {0, 1}
      let T2 : Finset (Fin 3) := {1, 2}
      IsSiphon G T1 ∧ IsSiphon G T2 ∧ ¬ IsSiphon G (T1 ∩ T2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S R G T
    unfold IsSiphon IsClosedSet
    constructor
    · intro hsiph r hreact j hj
      rw [Finset.mem_compl]
      intro hjT
      rcases hsiph r ⟨j, hjT, hj⟩ with ⟨i, hiT, hi⟩
      exact (Finset.mem_compl.mp (hreact i hi)) hiT
    · intro hcl r ⟨j, hjT, hj⟩
      by_contra hnone
      push Not at hnone
      have hreact : ∀ i, 0 < G.reactant r i → i ∈ Tᶜ := fun i hi =>
        Finset.mem_compl.mpr fun hiT => not_lt_of_ge (hnone i hiT) hi
      exact (Finset.mem_compl.mp (hcl r hreact j hj)) hjT
  · intro S R G T1 T2 h1 h2 r ⟨i, hiU, hi⟩
    rcases Finset.mem_union.mp hiU with hi1 | hi2
    · rcases h1 r ⟨i, hi1, hi⟩ with ⟨j, hj1, hj⟩
      exact ⟨j, Finset.mem_union_left _ hj1, hj⟩
    · rcases h2 r ⟨i, hi2, hi⟩ with ⟨j, hj2, hj⟩
      exact ⟨j, Finset.mem_union_right _ hj2, hj⟩
  · -- Species 0=X, 1=Y, 2=Z; reaction 0: X+Y->Y, reaction 1: X+Z->Y
    let react : Fin 2 → Fin 3 → ℝ := fun r i =>
      match r, i with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 1 | 1, 2 => 1 | _, _ => 0
    let prod : Fin 2 → Fin 3 → ℝ := fun _ i =>
      match i with | 1 => 1 | _ => 0
    let G : ReactionNet 3 2 :=
      ⟨react, prod,
       fun r i => by fin_cases r <;> fin_cases i <;> simp [react],
       fun r i => by fin_cases r <;> fin_cases i <;> simp [prod]⟩
    refine ⟨G, ?_, ?_, ?_⟩
    · intro r _
      fin_cases r
      · exact ⟨0, by decide, by simp [G, react]⟩
      · exact ⟨0, by decide, by simp [G, react]⟩
    · intro r _
      fin_cases r
      · exact ⟨1, by decide, by simp [G, react]⟩
      · exact ⟨2, by decide, by simp [G, react]⟩
    · intro hsiph
      have hprod : ∃ i ∈ ({0, 1} : Finset (Fin 3)) ∩ {1, 2}, 0 < G.product 1 i :=
        ⟨1, by decide, by simp [G, prod]⟩
      rcases hsiph 1 hprod with ⟨j, hj, hjpos⟩
      have hj1 : j = 1 := by
        have hmem : j ∈ ({1} : Finset (Fin 3)) := by
          have heq : ({0, 1} : Finset (Fin 3)) ∩ {1, 2} = {1} := by decide
          rwa [heq] at hj
        exact Finset.mem_singleton.mp hmem
      subst hj1
      simp [G, react] at hjpos

/-! ### Suite 2: Monotonicity & Self-Replicable / Drainable Implies Critical (`Rmk:1(4)-(7)`, `Thm minimal-siphon(1)`) -/

theorem solution_critical_drainable_self_replicable_monotonicity_and_implication :
    -- Subsets of critical, self-replicable, and drainable sets inherit the property
    (∀ {S R : ℕ} (G : ReactionNet S R) (T' T : Finset (Fin S)), T' ⊆ T →
      (IsCritical G T → IsCritical G T') ∧
      (IsSelfReplicable G T → IsSelfReplicable G T') ∧
      (IsDrainable G T → IsDrainable G T')) ∧
    -- `Theorem minimal-siphon(1)` (`L602`): every self-replicable or drainable set is critical!
    (∀ {S R : ℕ} (G : ReactionNet S R) (T : Finset (Fin S)),
      (IsSelfReplicable G T ∨ IsDrainable G T) → IsCritical G T) := by
  refine ⟨?_, ?_⟩
  · intro S R G T' T hsub
    refine ⟨?_, ?_, ?_⟩
    · intro hcrit ⟨w, hw0, hwout, ⟨i, hiT', hwi⟩, hcons⟩
      exact hcrit ⟨w, hw0, fun j hj => hwout j (fun hj' => hj (hsub hj')), ⟨i, hsub hiT', hwi⟩, hcons⟩
    · rintro ⟨a, ha, hpos⟩; exact ⟨a, ha, fun i hi => hpos i (hsub hi)⟩
    · rintro ⟨a, ha, hneg⟩; exact ⟨a, ha, fun i hi => hneg i (hsub hi)⟩
  · intro S R G T hsrdr ⟨w, hw0, hwout, ⟨i0, hi0T, hwi0⟩, hcons⟩
    -- Note that for ANY flux `a`, `sum_{i in T} w_i * (sum_r a_r * stoich r i) = sum_r a_r * (sum_i w_i * stoich r i) = 0`!
    have hzero : ∀ a : Fin R → ℝ, ∑ i ∈ T, w i * (∑ r : Fin R, a r * stoich G r i) = 0 := by
      intro a
      have hfull : ∑ i ∈ T, w i * (∑ r : Fin R, a r * stoich G r i) =
          ∑ i : Fin S, w i * (∑ r : Fin R, a r * stoich G r i) := by
        apply Finset.sum_subset (Finset.subset_univ T)
        intro i _ hiT
        rw [hwout i hiT, zero_mul]
      rw [hfull]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hfac : ∑ i : Fin S, w i * (a r * stoich G r i) = a r * ∑ i : Fin S, w i * stoich G r i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfac, hcons r, mul_zero]
    rcases hsrdr with ⟨a, _, hpos⟩ | ⟨a, _, hneg⟩
    · have hgt : 0 < ∑ i ∈ T, w i * (∑ r : Fin R, a r * stoich G r i) :=
        Finset.sum_pos' (fun i hi => mul_nonneg (hw0 i) (le_of_lt (hpos i hi)))
          ⟨i0, hi0T, mul_pos hwi0 (hpos i0 hi0T)⟩
      linarith [hzero a]
    · have hlt : ∑ i ∈ T, w i * (∑ r : Fin R, a r * stoich G r i) < 0 := by
        have hgt : 0 < ∑ i ∈ T, (-(w i * (∑ r : Fin R, a r * stoich G r i))) :=
          Finset.sum_pos' (fun i hi => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw0 i) (le_of_lt (hneg i hi))))
            ⟨i0, hi0T, neg_pos.mpr (mul_neg_of_pos_of_neg hwi0 (hneg i0 hi0T))⟩
        rw [Finset.sum_neg_distrib] at hgt
        linarith
      linarith [hzero a]

/-! ### Suite 3: Consistent Network Equivalence `Drainable <-> Self-Replicable` (`Thm minimal-siphon(3)`, L604-L609) -/

theorem solution_consistent_network_drainable_iff_self_replicable :
    ∀ {S R : ℕ} (G : ReactionNet S R) (T : Finset (Fin S)),
      IsConsistent G → (IsDrainable G T ↔ IsSelfReplicable G T) := by
  intro S R G T ⟨v, hvpos, hvzero⟩
  -- For any `a : Fin R -> R` with `a >= 0`, pick `M >= max_r (a r / v r)` so `b r = M * v r - a r >= 0`
  -- and `sum_r b r * stoich r i = - sum_r a r * stoich r i`!
  have hflip : ∀ a : Fin R → ℝ, ∃ b : Fin R → ℝ, (∀ r, 0 ≤ b r) ∧
      ∀ i : Fin S, ∑ r : Fin R, b r * stoich G r i = -(∑ r : Fin R, a r * stoich G r i) := by
    intro a
    let M : ℝ := ∑ r : Fin R, |a r| / v r
    refine ⟨fun r => M * v r - a r, ?_, ?_⟩
    · intro r
      have hle : |a r| / v r ≤ M :=
        Finset.single_le_sum (fun s _ => div_nonneg (abs_nonneg _) (le_of_lt (hvpos s))) (Finset.mem_univ r)
      have hmul : |a r| ≤ M * v r := (div_le_iff₀ (hvpos r)).mp hle
      linarith [le_abs_self (a r)]
    · intro i
      have h1 : ∑ r : Fin R, (M * v r - a r) * stoich G r i =
          M * (∑ r : Fin R, v r * stoich G r i) - ∑ r : Fin R, a r * stoich G r i := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      rw [h1, hvzero i, mul_zero, zero_sub]
  constructor
  · rintro ⟨a, _, hneg⟩
    rcases hflip a with ⟨b, hb, heq⟩
    exact ⟨b, hb, fun i hi => by rw [heq i]; linarith [hneg i hi]⟩
  · rintro ⟨a, _, hpos⟩
    rcases hflip a with ⟨b, hb, heq⟩
    exact ⟨b, hb, fun i hi => by rw [heq i]; linarith [hpos i hi]⟩

/-! ### Suite 4: Diffusive-Matrix Gaussian Elimination Cone Containment (`Lemma lem:GE1`, L459-L479) -/

theorem solution_diffusive_gaussian_elimination_cone_containment :
    -- Adding `c >= 0` times row `i` to row `j` (`i != j`) of a diffusive matrix `A` yields `A1` whose
    -- row cone is contained in `cone(rows(A))`, and if `A1` is not diffusive then row `j` is nonnegative!
    ∀ {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) (c : ℝ),
      IsDiffusive A → i ≠ j → 0 ≤ c →
      let A1 : Fin n → Fin n → ℝ := fun r col => if r = j then A j col + c * A i col else A r col
      (∀ u : Fin n → ℝ, (∀ r, 0 ≤ u r) →
        ∃ w : Fin n → ℝ, (∀ r, 0 ≤ w r) ∧
          ∀ col, ∑ r : Fin n, u r * A1 r col = ∑ r : Fin n, w r * A r col) ∧
      (A1 j i = 0 → (IsDiffusive A1 ∨ ∀ col : Fin n, 0 ≤ A1 j col)) := by
  intro n A i j c ⟨hdiag, hoff⟩ hij hc
  dsimp only
  refine ⟨?_, ?_⟩
  · intro u hu
    refine ⟨fun r => if r = i then u i + c * u j else u r, fun r => ?_, fun col => ?_⟩
    · dsimp only
      split_ifs
      · linarith [hu i, mul_nonneg hc (hu j)]
      · exact hu r
    · have hdiff : (∑ r : Fin n, u r * (if r = j then A j col + c * A i col else A r col)) -
          (∑ r : Fin n, (if r = i then u i + c * u j else u r) * A r col) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ r : Fin n,
            u r * (if r = j then A j col + c * A i col else A r col) -
            (if r = i then u i + c * u j else u r) * A r col =
            (if r = j then u j * (c * A i col) else 0) -
            (if r = i then c * u j * A i col else 0) := by
          intro r
          by_cases hrj : r = j
          · subst hrj; simp [hij.symm]; ring
          · by_cases hri : r = i
            · subst hri; simp [hrj]; ring
            · simp [hrj, hri]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      linarith
  · intro hzero
    by_cases hjj : A j j + c * A i j < 0
    · left
      refine ⟨fun r => ?_, fun r col hrc => ?_⟩
      · by_cases hrj : r = j
        · subst hrj; simpa using hjj
        · simp [hrj, hdiag r]
      · by_cases hrj : r = j
        · subst hrj
          simp only [ite_true]
          by_cases hci : col = i
          · subst hci; simpa using le_of_eq hzero.symm
          · exact add_nonneg (hoff r col hrc) (mul_nonneg hc (hoff i col (Ne.symm hci)))
        · simp [hrj, hoff r col hrc]
    · right
      push Not at hjj
      intro col
      simp only [ite_true]
      by_cases hcj : col = j
      · subst hcj; exact hjj
      · by_cases hci : col = i
        · subst hci; simpa using le_of_eq hzero.symm
        · exact add_nonneg (hoff j col (Ne.symm hcj)) (mul_nonneg hc (hoff i col (Ne.symm hci)))

/-! ### Suite 5: Non-Strongly-Diffusive Counterexample (`Remark rmk:notfarkas`, L565-L572) & `Lemma lem:GE2` Erratum (`L498-L501`) -/

theorem solution_non_strongly_diffusive_counterexample_and_ge2_index_erratum :
    -- `Remark rmk:notfarkas` (`L565-L572`): for `notFarkasMat = [[-1,0,0],[0,-1,2],[0,1,-1]]`:
    -- (1) `ker(A) = {0}` (trivial kernel!)
    -- (2) No nonnegative combination of rows is strictly positive (col 0 is `<= 0`!)
    -- (3) No nonnegative combination of rows is strictly negative (col 1 + col 2 is `>= 0`!)
    (∀ x : Fin 3 → ℝ, (∀ i, ∑ j : Fin 3, notFarkasMat i j * x j = 0) → ∀ j, x j = 0) ∧
    (¬ ∃ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i) ∧ ∀ j, 0 < ∑ i : Fin 3, u i * notFarkasMat i j) ∧
    (¬ ∃ u : Fin 3 → ℝ, (∀ i, 0 ≤ u i) ∧ ∀ j, ∑ i : Fin 3, u i * notFarkasMat i j < 0) ∧
    -- Verbatim erratum in `Lemma lem:GE2` (`L498-L501`): the upper-triangular display (`L490-L495`)
    -- has `0` below the diagonal (`i > j`), whereas the printed piecewise cases (`L498-L501`) swap
    -- `i > j` and `i < j` (witness `(i, j) = (0, 1)`: `0 < 1` is strictly above diagonal, NOT below!).
    ((0 : ℕ) < 1 ∧ ¬ ((1 : ℕ) < 0)) := by
  refine ⟨?_, ?_, ?_, by omega⟩
  · intro x hx j
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [Fin.sum_univ_three, notFarkasMat] at h0 h1 h2
    fin_cases j
    · exact (by linarith : x 0 = 0)
    · exact (by linarith : x 1 = 0)
    · exact (by linarith : x 2 = 0)
  · rintro ⟨u, hu, hpos⟩
    have h0 := hpos 0
    simp only [Fin.sum_univ_three, notFarkasMat] at h0
    linarith [hu 0]
  · rintro ⟨u, hu, hneg⟩
    have h1 := hneg 1; have h2 := hneg 2
    simp only [Fin.sum_univ_three, notFarkasMat] at h1 h2
    linarith [hu 1, hu 2]

end

end BioProblems.ReactionNetworkAutocatalysis
