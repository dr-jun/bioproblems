import BioProblems.Statements.MetabolicNetworkChildSelection
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Proofs for Good and Bad Children in Metabolic Networks

Complete machine-checked Lean 4 proofs for Nicola Vassena (2020),
*Good and bad children in metabolic networks*, Math. Biosci. Eng. 17(6):7621-7644,
arXiv:1905.12272 (`goodandbadv3.tex`).
-/

namespace BioProblems.MetabolicNetworkChildSelection

/-! ## Helper Lemmas: Cauchy-Binet Child Selection Expansion -/

private theorem cauchyBinet_childSelection {M N : ℕ}
    (S : Matrix (Fin M) (Fin N) ℝ) (R : Matrix (Fin N) (Fin M) ℝ)
    (hR : IsReactivityMatrix S R) :
    (S * R).det =
      ∑ J ∈ childSelectionSet S, (reshuffledMinor S J).det * ∏ m : Fin M, R (J m) m := by
  classical
  have h1 : (S * R).det =
      ∑ J : Fin M → Fin N, (reshuffledMinor S J).det * ∏ m : Fin M, R (J m) m := by
    calc (S * R).det
        = ∑ σ : Equiv.Perm (Fin M),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin M, ∑ j : Fin N, S (σ m) j * R j m := by
          simp only [Matrix.det_apply', Matrix.mul_apply]
      _ = ∑ σ : Equiv.Perm (Fin M), ∑ J : Fin M → Fin N,
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin M, (S (σ m) (J m) * R (J m) m) := by
          simp only [Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]
      _ = ∑ J : Fin M → Fin N, ∑ σ : Equiv.Perm (Fin M),
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ m : Fin M, S (σ m) (J m)) *
            ∏ m : Fin M, R (J m) m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.prod_mul_distrib, mul_assoc]
      _ = ∑ J : Fin M → Fin N, (reshuffledMinor S J).det * ∏ m : Fin M, R (J m) m := by
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [← Finset.sum_mul, Matrix.det_apply']
          rfl
  rw [h1]
  unfold childSelectionSet
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun J _ hJ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, IsChildSelection] at hJ
  by_cases hinj : Function.Injective J
  · have hnot : ¬ ∀ m, S m (J m) < 0 := fun h => hJ ⟨hinj, h⟩
    push Not at hnot
    obtain ⟨m, hm⟩ := hnot
    have hRm : R (J m) m = 0 := hR (J m) m (not_lt.mpr hm)
    have hprod0 : (∏ k : Fin M, R (J k) k) = 0 :=
      Finset.prod_eq_zero (f := fun k => R (J k) k) (Finset.mem_univ m) hRm
    rw [hprod0, mul_zero]
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    have hdet0 : (reshuffledMinor S J).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => by simp [reshuffledMinor, hij])
    rw [hdet0, zero_mul]

/-! ## Proof 1: Proposition 2.1 & Michaelis-Menten Decoupling -/

theorem solution_cauchy_binet_and_michaelis_menten :
    StatementCauchyBinetChildSelection := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M N S R hR
    exact cauchyBinet_childSelection S R hR
  · intro M N S R hNM hR
    classical
    rw [cauchyBinet_childSelection S R hR]
    have hempty : childSelectionSet S = ∅ := by
      unfold childSelectionSet
      rw [Finset.filter_eq_empty_iff]
      intro J _ hJ
      have hle : Fintype.card (Fin M) ≤ Fintype.card (Fin N) :=
        Fintype.card_le_of_injective J hJ.1
      simp only [Fintype.card_fin] at hle
      omega
    rw [hempty, Finset.sum_empty]
  · intro k x hx
    refine ⟨?_, ?_⟩
    · have h : HasDerivAt (fun y : ℝ => k * y) (k * 1) x := (hasDerivAt_id x).const_mul k
      rw [mul_one] at h
      exact h
    · unfold massActionRate
      field_simp [hx.ne']
  · intro k a x hk ha hx
    have hden : 0 < 1 + a * x := by positivity
    refine ⟨?_, ?_⟩
    · have hc : HasDerivAt (fun y : ℝ => k * y) (k * 1) x := (hasDerivAt_id x).const_mul k
      rw [mul_one] at hc
      have hda : HasDerivAt (fun y : ℝ => a * y) (a * 1) x := (hasDerivAt_id x).const_mul a
      rw [mul_one] at hda
      have hd : HasDerivAt (fun y : ℝ => 1 + a * y) (0 + a) x :=
        HasDerivAt.add (hasDerivAt_const x (1 : ℝ)) hda
      rw [zero_add] at hd
      have hdiv := hc.div hd hden.ne'
      have hsimp : (k * (1 + a * x) - k * x * a) / (1 + a * x) ^ 2 =
          michaelisMentenDeriv k a x := by
        unfold michaelisMentenDeriv
        field_simp [hden.ne']
        ring
      rw [hsimp] at hdiv
      exact hdiv
    · unfold michaelisMentenDeriv michaelisMentenRate
      field_simp [hk.ne', hx.ne', hden.ne']
  · intro xbar v d hxbar hv hd hdlt
    have hdx_lt : d * xbar < v := (lt_div_iff₀ hxbar).mp hdlt
    have h1_lt : 1 < v / (d * xbar) := (one_lt_div (mul_pos hd hxbar)).mpr hdx_lt
    let a : ℝ := (v / (d * xbar) - 1) / xbar
    let k : ℝ := v ^ 2 / (d * xbar ^ 2)
    have ha : 0 < a := div_pos (sub_pos.mpr h1_lt) hxbar
    have hk : 0 < k := by positivity
    have hden : 1 + a * xbar = v / (d * xbar) := by
      dsimp only [a]
      field_simp [hxbar.ne', hd.ne']
      ring
    refine ⟨k, a, hk, ha, ?_, ?_⟩
    · unfold michaelisMentenRate
      rw [hden]
      dsimp only [k]
      field_simp [hxbar.ne', hd.ne', hv.ne']
    · unfold michaelisMentenDeriv
      rw [hden]
      dsimp only [k]
      field_simp [hxbar.ne', hd.ne', hv.ne']

/-! ## Helper Lemmas: Theorem 3.1 Completion-Cycle Expansion -/

private lemma card_cycleType_eq_numCycles {M : ℕ} (π : Equiv.Perm (Fin M)) :
    Multiset.card π.cycleType = numCycles π := by
  rw [Equiv.Perm.cycleType_def, Multiset.card_map]
  rfl

private lemma sign_mul_neg_one_pow_support {M : ℕ} (π : Equiv.Perm (Fin M)) :
    ((Equiv.Perm.sign π : ℤˣ) : ℤ) * (-1 : ℤ) ^ π.support.card = (-1 : ℤ) ^ numCycles π := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, card_cycleType_eq_numCycles]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [← pow_add]
  have hexp : π.support.card + numCycles π + π.support.card = numCycles π + 2 * π.support.card := by
    omega
  rw [hexp, pow_add, pow_mul]
  norm_num

private lemma leibniz_term_signed {M : ℕ} {A : Matrix (Fin M) (Fin M) ℤ}
    (hA : IsUnitChildMatrix A) (π : Equiv.Perm (Fin M)) :
    (-1 : ℤ) ^ M * (((Equiv.Perm.sign π : ℤˣ) : ℤ) * ∏ m : Fin M, A (π m) m) =
      (-1 : ℤ) ^ numCycles π * offDiagProd A π := by
  have hprod : ∏ m : Fin M, A (π m) m = offDiagProd A π * (-1 : ℤ) ^ π.supportᶜ.card := by
    rw [← Finset.prod_mul_prod_compl π.support]
    congr 1
    calc ∏ m ∈ π.supportᶜ, A (π m) m
        = ∏ _m ∈ π.supportᶜ, (-1 : ℤ) := by
          refine Finset.prod_congr rfl fun m hm => ?_
          have hfix : π m = m := Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hm)
          rw [hfix, hA.2 m]
      _ = (-1 : ℤ) ^ π.supportᶜ.card := Finset.prod_const (-1 : ℤ)
  rw [hprod]
  have hcard : π.support.card + π.supportᶜ.card = M := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hpow : (-1 : ℤ) ^ M * (-1 : ℤ) ^ π.supportᶜ.card = (-1 : ℤ) ^ π.support.card := by
    rw [← pow_add]
    have hexp : M + π.supportᶜ.card = π.support.card + 2 * π.supportᶜ.card := by omega
    rw [hexp, pow_add, pow_mul]
    norm_num
  calc (-1 : ℤ) ^ M * (((Equiv.Perm.sign π : ℤˣ) : ℤ) * (offDiagProd A π * (-1 : ℤ) ^ π.supportᶜ.card))
      = (((Equiv.Perm.sign π : ℤˣ) : ℤ) * ((-1 : ℤ) ^ M * (-1 : ℤ) ^ π.supportᶜ.card)) *
          offDiagProd A π := by ring
    _ = (((Equiv.Perm.sign π : ℤˣ) : ℤ) * (-1 : ℤ) ^ π.support.card) * offDiagProd A π := by
          rw [hpow]
    _ = (-1 : ℤ) ^ numCycles π * offDiagProd A π := by
          rw [sign_mul_neg_one_pow_support]

private lemma offDiagProd_mem_unit {M : ℕ} {A : Matrix (Fin M) (Fin M) ℤ}
    (hA : IsUnitChildMatrix A) (π : Equiv.Perm (Fin M)) :
    offDiagProd A π = -1 ∨ offDiagProd A π = 0 ∨ offDiagProd A π = 1 := by
  unfold offDiagProd
  refine Finset.prod_induction (fun m => A (π m) m)
    (fun x : ℤ => x = -1 ∨ x = 0 ∨ x = 1) ?_ ?_ ?_
  · rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> decide
  · right; right; rfl
  · intro m _
    exact hA.1 (π m) m

private lemma offDiagProd_cases {M : ℕ} {A : Matrix (Fin M) (Fin M) ℤ}
    (hA : IsUnitChildMatrix A) {π : Equiv.Perm (Fin M)} (hπ : π ≠ 1) :
    isGoodCompletion A π ∨ isBadCompletion A π ∨ offDiagProd A π = 0 := by
  have hpow : (-1 : ℤ) ^ numCycles π = 1 ∨ (-1 : ℤ) ^ numCycles π = -1 := neg_one_pow_eq_or _ _
  rcases offDiagProd_mem_unit hA π with h | h | h
  · rcases hpow with hp | hp
    · right; left; exact ⟨hπ, by rw [h, hp]⟩
    · left; exact ⟨hπ, by rw [h, hp]⟩
  · right; right; exact h
  · rcases hpow with hp | hp
    · left; exact ⟨hπ, by rw [h, hp]⟩
    · right; left; exact ⟨hπ, by rw [h, hp]; norm_num⟩

private lemma not_good_and_bad {M : ℕ} {A : Matrix (Fin M) (Fin M) ℤ}
    {π : Equiv.Perm (Fin M)} : ¬ (isGoodCompletion A π ∧ isBadCompletion A π) := by
  rintro ⟨⟨_, hg⟩, ⟨_, hb⟩⟩
  rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with hp | hp <;> omega

private theorem main_theorem_signed_det {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ)
    (hA : IsUnitChildMatrix A) :
    (-1 : ℤ) ^ M * A.det = 1 + (goodCount A : ℤ) - (badCount A : ℤ) := by
  classical
  have hdet : (-1 : ℤ) ^ M * A.det =
      ∑ π : Equiv.Perm (Fin M), (-1 : ℤ) ^ numCycles π * offDiagProd A π := by
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    simpa [Int.cast_id] using leibniz_term_signed hA π
  rw [hdet]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin M)))]
  have hone : (-1 : ℤ) ^ numCycles (1 : Equiv.Perm (Fin M)) * offDiagProd A 1 = 1 := by
    simp [numCycles, offDiagProd, Equiv.Perm.cycleFactorsFinset_one]
  rw [hone]
  have hsum_eq :
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin M)),
        (-1 : ℤ) ^ numCycles π * offDiagProd A π =
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin M)),
        ((if isGoodCompletion A π then (1 : ℤ) else 0) -
          if isBadCompletion A π then (1 : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun π hπ => ?_
    have hπ1 : π ≠ 1 := (Finset.mem_erase.mp hπ).1
    rcases offDiagProd_cases hA hπ1 with hg | hb | h0
    · have hnb : ¬ isBadCompletion A π := fun h => not_good_and_bad ⟨hg, h⟩
      rw [if_pos hg, if_neg hnb, sub_zero, hg.2, ← pow_add]
      have hexp : numCycles π + numCycles π = 2 * numCycles π := by omega
      rw [hexp, pow_mul]; norm_num
    · have hng : ¬ isGoodCompletion A π := fun h => not_good_and_bad ⟨h, hb⟩
      rw [if_neg hng, if_pos hb, zero_sub, hb.2, mul_neg, ← pow_add]
      have hexp : numCycles π + numCycles π = 2 * numCycles π := by omega
      rw [hexp, pow_mul]; norm_num
    · have hng : ¬ isGoodCompletion A π := by
        intro hg
        have h1 : (-1 : ℤ) ^ numCycles π = 0 := hg.2.symm.trans h0
        rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with hp | hp <;> omega
      have hnb : ¬ isBadCompletion A π := by
        intro hb
        have h1 : -((-1 : ℤ) ^ numCycles π) = 0 := hb.2.symm.trans h0
        rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with hp | hp <;> omega
      rw [if_neg hng, if_neg hnb, h0, mul_zero, sub_self]
  rw [hsum_eq, Finset.sum_sub_distrib]
  have hg_sum :
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin M)),
        (if isGoodCompletion A π then (1 : ℤ) else 0) = (goodCount A : ℤ) := by
    rw [Finset.sum_boole]
    unfold goodCount
    congr 1
    congr 1
    ext π
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hb_sum :
      ∑ π ∈ Finset.univ.erase (1 : Equiv.Perm (Fin M)),
        (if isBadCompletion A π then (1 : ℤ) else 0) = (badCount A : ℤ) := by
    rw [Finset.sum_boole]
    unfold badCount
    congr 1
    congr 1
    ext π
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  rw [hg_sum, hb_sum]
  ring

private lemma offDiagProd_eq_neg_one_pow_negCount {M : ℕ} {A : Matrix (Fin M) (Fin M) ℤ}
    (hA : IsUnitChildMatrix A) {π : Equiv.Perm (Fin M)} (hne : offDiagProd A π ≠ 0) :
    offDiagProd A π = (-1 : ℤ) ^ (π.support.filter fun m => A (π m) m = -1).card := by
  have hmem : ∀ m ∈ π.support, A (π m) m ≠ 0 := by
    intro m hm h0
    exact hne (Finset.prod_eq_zero hm h0)
  unfold offDiagProd
  rw [← Finset.prod_filter_mul_prod_filter_not π.support (fun m => A (π m) m = -1)]
  have hneg : ∏ m ∈ π.support.filter (fun m => A (π m) m = -1), A (π m) m =
      (-1 : ℤ) ^ (π.support.filter fun m => A (π m) m = -1).card := by
    calc ∏ m ∈ π.support.filter (fun m => A (π m) m = -1), A (π m) m
        = ∏ _m ∈ π.support.filter (fun m => A (π m) m = -1), (-1 : ℤ) := by
          refine Finset.prod_congr rfl fun m hm => (Finset.mem_filter.mp hm).2
      _ = (-1 : ℤ) ^ (π.support.filter fun m => A (π m) m = -1).card := Finset.prod_const (-1 : ℤ)
  have hpos : ∏ m ∈ π.support.filter (fun m => ¬ A (π m) m = -1), A (π m) m = 1 := by
    refine Finset.prod_eq_one fun m hm => ?_
    obtain ⟨hms, hne1⟩ := Finset.mem_filter.mp hm
    have hnz := hmem m hms
    rcases hA.1 (π m) m with h | h | h
    · exact absurd h hne1
    · exact absurd h hnz
    · exact h
  rw [hneg, hpos, mul_one]

private lemma neg_one_pow_eq_neg_one_iff (k : ℕ) : (-1 : ℤ) ^ k = -1 ↔ Odd k := by
  constructor
  · intro h
    by_contra he
    rw [Nat.not_odd_iff_even] at he
    have h1 : (-1 : ℤ) ^ k = 1 := he.neg_one_pow
    omega
  · exact Odd.neg_one_pow

private lemma neg_one_pow_eq_one_iff (k : ℕ) : (-1 : ℤ) ^ k = 1 ↔ Even k := by
  constructor
  · intro h
    by_contra ho
    rw [Nat.not_even_iff_odd] at ho
    have h1 : (-1 : ℤ) ^ k = -1 := ho.neg_one_pow
    omega
  · exact Even.neg_one_pow

/-! ## Proof 2: Theorem 3.1, Parity Characterizations, and Labeling Invariance -/

theorem solution_main_theorem_completions :
    StatementMainTheoremCompletions := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M A hA
    have hid := main_theorem_signed_det A hA
    refine ⟨hid, ?_, ?_, ?_⟩
    · rw [hid]; omega
    · rw [hid]; omega
    · constructor
      · intro h0; rw [h0, mul_zero] at hid; omega
      · intro heq
        have hmul : (-1 : ℤ) ^ M * A.det = 0 := by omega
        rcases mul_eq_zero.mp hmul with hp | hd
        · rcases neg_one_pow_eq_or (R := ℤ) M with h | h <;> omega
        · exact hd
  · intro M A c hA hc hne
    have hnc : numCycles c = 1 := by
      simp [numCycles, hc.cycleFactorsFinset_eq_singleton]
    have hprod := offDiagProd_eq_neg_one_pow_negCount hA hne
    constructor
    · rw [isGoodCompletion, and_iff_right hc.ne_one, hnc, pow_one, hprod]
      exact neg_one_pow_eq_neg_one_iff _
    · rw [isBadCompletion, and_iff_right hc.ne_one, hnc, pow_one, neg_neg, hprod]
      exact neg_one_pow_eq_one_iff _
  · intro M A π hA hπ hne
    classical
    have hsup : π.support = π.cycleFactorsFinset.biUnion Equiv.Perm.support := by
      ext m
      simp only [Finset.mem_biUnion]
      exact Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset
    have hdisj : Set.PairwiseDisjoint (π.cycleFactorsFinset : Set (Equiv.Perm (Fin M)))
        Equiv.Perm.support := by
      intro c1 hc1 c2 hc2 h12
      have hd := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc1 hc2 h12
      exact Equiv.Perm.disjoint_iff_disjoint_support.mp hd
    have hfact : offDiagProd A π = ∏ c ∈ π.cycleFactorsFinset, offDiagProd A c := by
      unfold offDiagProd
      rw [hsup, Finset.prod_biUnion hdisj]
      refine Finset.prod_congr rfl fun c hc => Finset.prod_congr rfl fun m hm => ?_
      rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 m hm]
    have hcelem : ∀ c ∈ π.cycleFactorsFinset, offDiagProd A c = -1 ∨ offDiagProd A c = 1 := by
      intro c hc
      have hcnz : offDiagProd A c ≠ 0 := fun h0 => hne (by rw [hfact]; exact Finset.prod_eq_zero hc h0)
      rcases offDiagProd_mem_unit hA c with h | h | h
      · exact Or.inl h
      · exact absurd h hcnz
      · exact Or.inr h
    have hgood_iff : ∀ c ∈ π.cycleFactorsFinset, isGoodCompletion A c ↔ offDiagProd A c = -1 := by
      intro c hc
      have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      have hnc : numCycles c = 1 := by simp [numCycles, hcyc.cycleFactorsFinset_eq_singleton]
      rw [isGoodCompletion, and_iff_right hcyc.ne_one, hnc, pow_one]
    have hprod_g :
        offDiagProd A π =
          (-1 : ℤ) ^ (π.cycleFactorsFinset.filter (isGoodCompletion A)).card := by
      rw [hfact, ← Finset.prod_filter_mul_prod_filter_not π.cycleFactorsFinset (isGoodCompletion A)]
      have h1 : ∏ c ∈ π.cycleFactorsFinset.filter (isGoodCompletion A), offDiagProd A c =
          (-1 : ℤ) ^ (π.cycleFactorsFinset.filter (isGoodCompletion A)).card := by
        calc ∏ c ∈ π.cycleFactorsFinset.filter (isGoodCompletion A), offDiagProd A c
            = ∏ _c ∈ π.cycleFactorsFinset.filter (isGoodCompletion A), (-1 : ℤ) := by
              refine Finset.prod_congr rfl fun c hc => ?_
              obtain ⟨hcm, hcg⟩ := Finset.mem_filter.mp hc
              exact (hgood_iff c hcm).mp hcg
          _ = (-1 : ℤ) ^ (π.cycleFactorsFinset.filter (isGoodCompletion A)).card :=
              Finset.prod_const (-1 : ℤ)
      have h2 : ∏ c ∈ π.cycleFactorsFinset.filter (fun c => ¬ isGoodCompletion A c), offDiagProd A c = 1 := by
        refine Finset.prod_eq_one fun c hc => ?_
        obtain ⟨hcm, hcng⟩ := Finset.mem_filter.mp hc
        rcases hcelem c hcm with hneg | hpos
        · exact absurd ((hgood_iff c hcm).mpr hneg) hcng
        · exact hpos
      rw [h1, h2, mul_one]
    rw [isGoodCompletion, and_iff_right hπ, hprod_g]
    set g := (π.cycleFactorsFinset.filter (isGoodCompletion A)).card
    set θ := numCycles π
    constructor
    · intro heq
      have hmul : (-1 : ℤ) ^ (g + θ) = 1 := by
        rw [pow_add, heq, ← pow_add]
        have h2 : θ + θ = 2 * θ := by omega
        rw [h2, pow_mul]; norm_num
      exact (neg_one_pow_eq_one_iff (g + θ)).mp hmul
    · intro hev
      have hmul : (-1 : ℤ) ^ (g + θ) = 1 := hev.neg_one_pow
      rw [pow_add] at hmul
      rcases neg_one_pow_eq_or (R := ℤ) g with hg | hg <;>
        rcases neg_one_pow_eq_or (R := ℤ) θ with hθ | hθ <;>
        rw [hg, hθ] at hmul ⊢ <;> omega
  · intro M A σ
    exact Matrix.det_submatrix_equiv_self σ A

/-! ## Helper Lemmas: Examples 1, 2, Counterexample, and Corollary 4.2(5) -/

private lemma fin3_perm_support_entry {A : Matrix (Fin 3) (Fin 3) ℤ} {π : Equiv.Perm (Fin 3)}
    (hne : offDiagProd A π ≠ 0) (m : Fin 3) : π m = m ∨ A (π m) m ≠ 0 := by
  by_cases hm : π m = m
  · exact Or.inl hm
  · right
    intro h0
    exact hne (Finset.prod_eq_zero (Equiv.Perm.mem_support.mpr hm) h0)

private lemma isCycle_swap_fin3 {a b : Fin 3} (hab : a ≠ b) : (Equiv.swap a b).IsCycle :=
  Equiv.Perm.isCycle_swap hab

private lemma example1_counts : goodCount example1Matrix = 0 ∧ badCount example1Matrix = 2 := by
  classical
  let c1 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let c2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc1_cyc : c1.IsCycle := isCycle_swap_fin3 (by decide)
  have hc1_nc : numCycles c1 = 1 := by simp [numCycles, hc1_cyc.cycleFactorsFinset_eq_singleton]
  have hc1_bad : isBadCompletion example1Matrix c1 := by
    refine ⟨hc1_cyc.ne_one, ?_⟩
    rw [hc1_nc, offDiagProd]
    have hsup : c1.support = {0, 2} := by ext x; fin_cases x <;> decide
    rw [hsup]; decide
  have hc2_cyc : c2.IsCycle := by
    refine ⟨0, by decide, fun y _ => ?_⟩
    fin_cases y
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have hc2_nc : numCycles c2 = 1 := by simp [numCycles, hc2_cyc.cycleFactorsFinset_eq_singleton]
  have hc2_bad : isBadCompletion example1Matrix c2 := by
    refine ⟨hc2_cyc.ne_one, ?_⟩
    rw [hc2_nc, offDiagProd]
    have hsup : c2.support = {0, 1, 2} := by ext x; fin_cases x <;> decide
    rw [hsup]; decide
  have hc12 : c1 ≠ c2 := by
    intro h
    have := Equiv.congr_fun h 0
    revert this; decide
  have hall : ∀ π : Equiv.Perm (Fin 3), offDiagProd example1Matrix π ≠ 0 →
      π = 1 ∨ π = c1 ∨ π = c2 := by
    intro π hne
    have h1 := fin3_perm_support_entry hne 1
    have h2 := fin3_perm_support_entry hne 2
    have h1_opts : π 1 = 1 ∨ π 1 = 2 := by
      rcases h1 with h | h
      · exact Or.inl h
      · generalize hp : π 1 = v at h ⊢
        fin_cases v
        · exact absurd rfl h
        · exact Or.inl rfl
        · exact Or.inr rfl
    have h2_opts : π 2 = 2 ∨ π 2 = 0 := by
      rcases h2 with h | h
      · exact Or.inl h
      · generalize hp : π 2 = v at h ⊢
        fin_cases v
        · exact Or.inr rfl
        · exact absurd rfl h
        · exact Or.inl rfl
    rcases h1_opts with h11 | h12 <;> rcases h2_opts with h22 | h20
    · left
      refine Equiv.ext fun x => ?_
      fin_cases x
      · have hne1 : π 0 ≠ 1 := fun h => by have := π.injective (h.trans h11.symm); exact absurd this (by decide)
        have hne2 : π 0 ≠ 2 := fun h => by have := π.injective (h.trans h22.symm); exact absurd this (by decide)
        generalize hp : π 0 = v at hne1 hne2 ⊢
        fin_cases v <;> simp_all
      · exact h11
      · exact h22
    · right; left
      refine Equiv.ext fun x => ?_
      fin_cases x
      · have hne0 : π 0 ≠ 0 := fun h => by have := π.injective (h.trans h20.symm); exact absurd this (by decide)
        have hne1 : π 0 ≠ 1 := fun h => by have := π.injective (h.trans h11.symm); exact absurd this (by decide)
        generalize hp : π 0 = v at hne0 hne1 ⊢
        fin_cases v <;> simp_all [c1]
      · exact h11.trans (by decide : (1 : Fin 3) = c1 1)
      · exact h20.trans (by decide : (0 : Fin 3) = c1 2)
    · exfalso
      have := π.injective (h12.trans h22.symm)
      exact absurd this (by decide)
    · right; right
      refine Equiv.ext fun x => ?_
      fin_cases x
      · have hne0 : π 0 ≠ 0 := fun h => by have := π.injective (h.trans h20.symm); exact absurd this (by decide)
        have hne2 : π 0 ≠ 2 := fun h => by have := π.injective (h.trans h12.symm); exact absurd this (by decide)
        have h01 : π 0 = 1 := by
          generalize hp : π 0 = v at hne0 hne2 ⊢
          fin_cases v <;> simp_all
        exact h01.trans (by decide : (1 : Fin 3) = c2 0)
      · exact h12.trans (by decide : (2 : Fin 3) = c2 1)
      · exact h20.trans (by decide : (0 : Fin 3) = c2 2)
  have hg0 : goodCount example1Matrix = 0 := by
    unfold goodCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hg
    have hnz : offDiagProd example1Matrix π ≠ 0 := by
      rw [hg.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
    rcases hall π hnz with rfl | rfl | rfl
    · exact hg.1 rfl
    · exact not_good_and_bad ⟨hg, hc1_bad⟩
    · exact not_good_and_bad ⟨hg, hc2_bad⟩
  have hb2 : badCount example1Matrix = 2 := by
    unfold badCount
    have hset : (Finset.univ.filter (isBadCompletion example1Matrix)) = {c1, c2} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hb
        have hnz : offDiagProd example1Matrix π ≠ 0 := by
          rw [hb.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
        rcases hall π hnz with rfl | h | h
        · exact absurd rfl hb.1
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact hc1_bad
        · exact hc2_bad
    rw [hset, Finset.card_pair hc12]
  exact ⟨hg0, hb2⟩

private lemma example2_counts : goodCount example2Matrix = 1 ∧ badCount example2Matrix = 0 := by
  classical
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hc_cyc : c.IsCycle := isCycle_swap_fin3 (by decide)
  have hc_nc : numCycles c = 1 := by simp [numCycles, hc_cyc.cycleFactorsFinset_eq_singleton]
  have hc_good : isGoodCompletion example2Matrix c := by
    refine ⟨hc_cyc.ne_one, ?_⟩
    rw [hc_nc, offDiagProd]
    have hsup : c.support = {0, 1} := by ext x; fin_cases x <;> decide
    rw [hsup]; decide
  have hall : ∀ π : Equiv.Perm (Fin 3), offDiagProd example2Matrix π ≠ 0 →
      π = 1 ∨ π = c := by
    intro π hne
    have h2 : π 2 = 2 := by
      rcases fin3_perm_support_entry hne 2 with h | h
      · exact h
      · generalize hp : π 2 = v at h ⊢
        fin_cases v
        · exact absurd rfl h
        · exact absurd rfl h
        · rfl
    have h0ne2 : π 0 ≠ 2 := fun h => by
      have := π.injective (h.trans h2.symm); exact absurd this (by decide)
    have h1ne2 : π 1 ≠ 2 := fun h => by
      have := π.injective (h.trans h2.symm); exact absurd this (by decide)
    have h0_opts : π 0 = 0 ∨ π 0 = 1 := by
      generalize hp : π 0 = v at h0ne2 ⊢
      fin_cases v <;> simp_all
    rcases h0_opts with h00 | h01
    · left
      refine Equiv.ext fun x => ?_
      fin_cases x
      · exact h00
      · have h1ne0 : π 1 ≠ 0 := fun h => by
          have := π.injective (h.trans h00.symm); exact absurd this (by decide)
        generalize hp : π 1 = v at h1ne0 h1ne2 ⊢
        fin_cases v <;> simp_all
      · exact h2
    · right
      refine Equiv.ext fun x => ?_
      fin_cases x
      · exact h01.trans (by decide : (1 : Fin 3) = c 0)
      · have h1ne1 : π 1 ≠ 1 := fun h => by
          have := π.injective (h.trans h01.symm); exact absurd this (by decide)
        have h10 : π 1 = 0 := by
          generalize hp : π 1 = v at h1ne1 h1ne2 ⊢
          fin_cases v <;> simp_all
        exact h10.trans (by decide : (0 : Fin 3) = c 1)
      · exact h2.trans (by decide : (2 : Fin 3) = c 2)
  have hg1 : goodCount example2Matrix = 1 := by
    unfold goodCount
    have hset : (Finset.univ.filter (isGoodCompletion example2Matrix)) = {c} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hg
        have hnz : offDiagProd example2Matrix π ≠ 0 := by
          rw [hg.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
        rcases hall π hnz with rfl | h
        · exact absurd rfl hg.1
        · exact h
      · rintro rfl; exact hc_good
    rw [hset, Finset.card_singleton]
  have hb0 : badCount example2Matrix = 0 := by
    unfold badCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hb
    have hnz : offDiagProd example2Matrix π ≠ 0 := by
      rw [hb.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
    rcases hall π hnz with rfl | rfl
    · exact hb.1 rfl
    · exact not_good_and_bad ⟨hc_good, hb⟩
  exact ⟨hg1, hb0⟩

private lemma twoGood_counts :
    goodCount twoGoodCyclesMatrix = 2 ∧ badCount twoGoodCyclesMatrix = 0 := by
  classical
  let c1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let c2 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hc1_cyc : c1.IsCycle := isCycle_swap_fin3 (by decide)
  have hc2_cyc : c2.IsCycle := isCycle_swap_fin3 (by decide)
  have hc1_nc : numCycles c1 = 1 := by simp [numCycles, hc1_cyc.cycleFactorsFinset_eq_singleton]
  have hc2_nc : numCycles c2 = 1 := by simp [numCycles, hc2_cyc.cycleFactorsFinset_eq_singleton]
  have hc1_good : isGoodCompletion twoGoodCyclesMatrix c1 := by
    refine ⟨hc1_cyc.ne_one, ?_⟩
    rw [hc1_nc, offDiagProd]
    have hsup : c1.support = {0, 1} := by ext x; fin_cases x <;> decide
    rw [hsup]; decide
  have hc2_good : isGoodCompletion twoGoodCyclesMatrix c2 := by
    refine ⟨hc2_cyc.ne_one, ?_⟩
    rw [hc2_nc, offDiagProd]
    have hsup : c2.support = {0, 2} := by ext x; fin_cases x <;> decide
    rw [hsup]; decide
  have hc12 : c1 ≠ c2 := by
    intro h
    have := Equiv.congr_fun h 0
    revert this; decide
  have hall : ∀ π : Equiv.Perm (Fin 3), offDiagProd twoGoodCyclesMatrix π ≠ 0 →
      π = 1 ∨ π = c1 ∨ π = c2 := by
    intro π hne
    have h1_opts : π 1 = 1 ∨ π 1 = 0 := by
      rcases fin3_perm_support_entry hne 1 with h | h
      · exact Or.inl h
      · generalize hp : π 1 = v at h ⊢
        fin_cases v
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact absurd rfl h
    have h2_opts : π 2 = 2 ∨ π 2 = 0 := by
      rcases fin3_perm_support_entry hne 2 with h | h
      · exact Or.inl h
      · generalize hp : π 2 = v at h ⊢
        fin_cases v
        · exact Or.inr rfl
        · exact absurd rfl h
        · exact Or.inl rfl
    rcases h1_opts with h11 | h10 <;> rcases h2_opts with h22 | h20
    · left
      refine Equiv.ext fun x => ?_
      fin_cases x
      · have hne1 : π 0 ≠ 1 := fun h => by have := π.injective (h.trans h11.symm); exact absurd this (by decide)
        have hne2 : π 0 ≠ 2 := fun h => by have := π.injective (h.trans h22.symm); exact absurd this (by decide)
        generalize hp : π 0 = v at hne1 hne2 ⊢
        fin_cases v <;> simp_all
      · exact h11
      · exact h22
    · right; right
      refine Equiv.ext fun x => ?_
      fin_cases x
      · have hne0 : π 0 ≠ 0 := fun h => by have := π.injective (h.trans h20.symm); exact absurd this (by decide)
        have hne1 : π 0 ≠ 1 := fun h => by have := π.injective (h.trans h11.symm); exact absurd this (by decide)
        have h02 : π 0 = 2 := by
          generalize hp : π 0 = v at hne0 hne1 ⊢
          fin_cases v <;> simp_all
        exact h02.trans (by decide : (2 : Fin 3) = c2 0)
      · exact h11.trans (by decide : (1 : Fin 3) = c2 1)
      · exact h20.trans (by decide : (0 : Fin 3) = c2 2)
    · right; left
      refine Equiv.ext fun x => ?_
      fin_cases x
      · have hne0 : π 0 ≠ 0 := fun h => by have := π.injective (h.trans h10.symm); exact absurd this (by decide)
        have hne2 : π 0 ≠ 2 := fun h => by have := π.injective (h.trans h22.symm); exact absurd this (by decide)
        have h01 : π 0 = 1 := by
          generalize hp : π 0 = v at hne0 hne2 ⊢
          fin_cases v <;> simp_all
        exact h01.trans (by decide : (1 : Fin 3) = c1 0)
      · exact h10.trans (by decide : (0 : Fin 3) = c1 1)
      · exact h22.trans (by decide : (2 : Fin 3) = c1 2)
    · exfalso
      have := π.injective (h10.trans h20.symm)
      exact absurd this (by decide)
  have hg2 : goodCount twoGoodCyclesMatrix = 2 := by
    unfold goodCount
    have hset : (Finset.univ.filter (isGoodCompletion twoGoodCyclesMatrix)) = {c1, c2} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hg
        have hnz : offDiagProd twoGoodCyclesMatrix π ≠ 0 := by
          rw [hg.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
        rcases hall π hnz with rfl | h | h
        · exact absurd rfl hg.1
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact hc1_good
        · exact hc2_good
    rw [hset, Finset.card_pair hc12]
  have hb0 : badCount twoGoodCyclesMatrix = 0 := by
    unfold badCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hb
    have hnz : offDiagProd twoGoodCyclesMatrix π ≠ 0 := by
      rw [hb.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
    rcases hall π hnz with rfl | rfl | rfl
    · exact hb.1 rfl
    · exact not_good_and_bad ⟨hc1_good, hb⟩
    · exact not_good_and_bad ⟨hc2_good, hb⟩
  exact ⟨hg2, hb0⟩

private theorem det_zero_of_monomolecular_cycle {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ)
    (c : Equiv.Perm (Fin M)) (hc : c.IsCycle)
    (hmono : ∀ m ∈ c.support, IsMonoOrOutflowCol A m) (hne : offDiagProd A c ≠ 0) :
    A.det = 0 := by
  have hc_inv_r : ∀ x : Fin M, c (c⁻¹ x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hc_inv_l : ∀ x : Fin M, c⁻¹ (c x) = x := fun x => by
    rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  have hcol_desc : ∀ j ∈ c.support,
      A j j = -1 ∧ A (c j) j = 1 ∧ ∀ i, i ≠ j → i ≠ c j → A i j = 0 := by
    intro j hj
    have hm := hmono j hj
    have hcj_ne : c j ≠ j := Equiv.Perm.mem_support.mp hj
    have hnz : A (c j) j ≠ 0 := fun h0 => hne (Finset.prod_eq_zero hj h0)
    have hcj_one : A (c j) j = 1 := by
      rcases hm.2.1 (c j) hcj_ne with h0 | h1
      · exact absurd h0 hnz
      · exact h1
    refine ⟨hm.1, hcj_one, fun i hij hicj => ?_⟩
    rcases hm.2.1 i hij with h0 | h1
    · exact h0
    · exact absurd (hm.2.2 i (c j) hij hcj_ne h1 hcj_one) hicj
  have hsum_zero : ∀ i : Fin M, ∑ j ∈ c.support, A i j = 0 := by
    intro i
    by_cases hi : i ∈ c.support
    · have hci_mem : c⁻¹ i ∈ c.support := by
        rw [Equiv.Perm.mem_support]
        intro hfix
        rw [hc_inv_r i] at hfix
        have h1 : c i = c (c⁻¹ i) := congrArg c hfix
        rw [hc_inv_r i] at h1
        exact (Equiv.Perm.mem_support.mp hi) h1
      have hne_pair : c⁻¹ i ≠ i := by
        intro h
        have h1 : c (c⁻¹ i) = c i := congrArg c h
        rw [hc_inv_r i] at h1
        exact (Equiv.Perm.mem_support.mp hi) h1.symm
      rw [← Finset.add_sum_erase c.support _ hi]
      have hci_er : c⁻¹ i ∈ c.support.erase i := Finset.mem_erase.mpr ⟨hne_pair, hci_mem⟩
      rw [← Finset.add_sum_erase (c.support.erase i) _ hci_er]
      have hrest : ∑ j ∈ (c.support.erase i).erase (c⁻¹ i), A i j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_erase.mp hj
        obtain ⟨hj3, hjs⟩ := Finset.mem_erase.mp hj2
        have hcj_ne_i : c j ≠ i := fun h => hj1 (by rw [← h, hc_inv_l j])
        exact (hcol_desc j hjs).2.2 i hj3.symm hcj_ne_i.symm
      have ha1 : A i i = -1 := (hcol_desc i hi).1
      have ha2 : A i (c⁻¹ i) = 1 := by
        have h := (hcol_desc (c⁻¹ i) hci_mem).2.1
        rw [hc_inv_r i] at h
        exact h
      rw [ha1, ha2, hrest]
      ring
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      have hcj_mem : c j ∈ c.support := Equiv.Perm.apply_mem_support.mpr hj
      have hicj : i ≠ c j := fun h => hi (h ▸ hcj_mem)
      exact (hcol_desc j hj).2.2 i hij hicj
  have hnotli : ¬ LinearIndependent ℤ (fun j => A.transpose j) := by
    intro hli
    have hsum : ∑ j ∈ c.support, (1 : ℤ) • A.transpose j = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply,
        Matrix.transpose_apply]
      exact hsum_zero i
    obtain ⟨m0, hm0, _⟩ := hc
    have hm0s : m0 ∈ c.support := Equiv.Perm.mem_support.mpr hm0
    have h1 := linearIndependent_iff'.mp hli c.support (fun _ => 1) hsum m0 hm0s
    exact one_ne_zero h1
  exact Matrix.det_eq_zero_of_not_linearIndependent_cols hnotli

private lemma synthesis_isUnit {M : ℕ} {A : Matrix (Fin M) (Fin M) ℤ} {mA mB mC : Fin M}
    (hsyn : IsSynthesisCol A mA mB mC) (hmono : ∀ m, m ≠ mA → IsMonoOrOutflowCol A m) :
    IsUnitChildMatrix A := by
  refine ⟨fun i j => ?_, fun m => ?_⟩
  · by_cases hj : j = mA
    · rw [hj]
      by_cases h1 : i = mA
      · rw [h1]; exact Or.inl hsyn.2.2.2.1
      · by_cases h2 : i = mB
        · rw [h2]; exact Or.inl hsyn.2.2.2.2.1
        · by_cases h3 : i = mC
          · rw [h3]; exact Or.inr (Or.inr hsyn.2.2.2.2.2.1)
          · exact Or.inr (Or.inl (hsyn.2.2.2.2.2.2 i h1 h2 h3))
    · by_cases hij : i = j
      · subst hij; exact Or.inl (hmono i hj).1
      · rcases (hmono j hj).2.1 i hij with h0 | h1
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr h1)
  · by_cases hm : m = mA
    · subst hm; exact hsyn.2.2.2.1
    · exact (hmono m hm).1

private theorem corollary42_item5 {M : ℕ} (A : Matrix (Fin M) (Fin M) ℤ)
    (mA mB mC : Fin M) (hsyn : IsSynthesisCol A mA mB mC)
    (hmono : ∀ m, m ≠ mA → IsMonoOrOutflowCol A m) (hdet : A.det ≠ 0) :
    goodCount A ≤ 1 ∧ badCount A ≤ 1 ∧ 0 < (-1 : ℤ) ^ M * A.det := by
  classical
  have hunit : IsUnitChildMatrix A := synthesis_isUnit hsyn hmono
  -- Claim 1: Every cycle factor of a nonzero completion contains mA.
  have hmem_mA : ∀ (π : Equiv.Perm (Fin M)), offDiagProd A π ≠ 0 →
      ∀ c ∈ π.cycleFactorsFinset, mA ∈ c.support := by
    intro π hne c hc
    by_contra hmA_not
    have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hcsup : c.support ⊆ π.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc
    have hc_ne : offDiagProd A c ≠ 0 := by
      unfold offDiagProd
      rw [Finset.prod_ne_zero_iff]
      intro m hm
      rw [(Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 m hm]
      intro h0
      exact hne (Finset.prod_eq_zero (hcsup hm) h0)
    have hcm : ∀ m ∈ c.support, IsMonoOrOutflowCol A m := fun m hm =>
      hmono m (fun h => hmA_not (h ▸ hm))
    exact hdet (det_zero_of_monomolecular_cycle A c hcyc hcm hc_ne)
  -- Claim 2: Every nonzero completion π ≠ 1 is a single cycle containing mA.
  have hisCycle : ∀ (π : Equiv.Perm (Fin M)), π ≠ 1 → offDiagProd A π ≠ 0 →
      π.IsCycle ∧ mA ∈ π.support := by
    intro π hπ hne
    have hnonempty : π.cycleFactorsFinset.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hπ (Equiv.Perm.cycleFactorsFinset_eq_empty_iff.mp hemp)
    have hcard_le : π.cycleFactorsFinset.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro c1 hc1 c2 hc2
      by_contra h12
      have hd := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc1 hc2 h12
      have hds := Equiv.Perm.disjoint_iff_disjoint_support.mp hd
      exact Finset.disjoint_left.mp hds (hmem_mA π hne c1 hc1) (hmem_mA π hne c2 hc2)
    have hcard_eq : π.cycleFactorsFinset.card = 1 := le_antisymm hcard_le hnonempty.card_pos
    have hcyc : π.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, card_cycleType_eq_numCycles]
      exact hcard_eq
    obtain ⟨c, hc⟩ := hnonempty
    have hmA_in : mA ∈ π.support :=
      Equiv.Perm.mem_cycleFactorsFinset_support_le hc (hmem_mA π hne c hc)
    exact ⟨hcyc, hmA_in⟩
  -- Claim 3: Uniqueness of nonzero completion determined by π(mA).
  have huniq : ∀ (π1 π2 : Equiv.Perm (Fin M)),
      π1 ≠ 1 → offDiagProd A π1 ≠ 0 → π2 ≠ 1 → offDiagProd A π2 ≠ 0 →
      π1 mA = π2 mA → π1 = π2 := by
    intro π1 π2 h1 hne1 h2 hne2 heqA
    obtain ⟨hc1, hmA1⟩ := hisCycle π1 h1 hne1
    obtain ⟨hc2, hmA2⟩ := hisCycle π2 h2 hne2
    have hstep : ∀ x : Fin M, x ∈ π1.support → x ∈ π2.support → π1 x = π2 x := by
      intro x hx1 hx2
      by_cases hxA : x = mA
      · exact hxA ▸ heqA
      · have hm := hmono x hxA
        have h1ne : π1 x ≠ x := Equiv.Perm.mem_support.mp hx1
        have h2ne : π2 x ≠ x := Equiv.Perm.mem_support.mp hx2
        have h1nz : A (π1 x) x ≠ 0 := fun h0 => hne1 (Finset.prod_eq_zero hx1 h0)
        have h2nz : A (π2 x) x ≠ 0 := fun h0 => hne2 (Finset.prod_eq_zero hx2 h0)
        have h1one : A (π1 x) x = 1 := (hm.2.1 (π1 x) h1ne).resolve_left h1nz
        have h2one : A (π2 x) x = 1 := (hm.2.1 (π2 x) h2ne).resolve_left h2nz
        exact hm.2.2 (π1 x) (π2 x) h1ne h2ne h1one h2one
    have hpow : ∀ k : ℕ, (π1 ^ k) mA = (π2 ^ k) mA := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hx1 : (π1 ^ k) mA ∈ π1.support := by
          rw [Equiv.Perm.mem_support]
          intro hfix
          have h1' : (π1 ^ k) (π1 mA) = (π1 ^ k) mA := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hfix]
          exact (Equiv.Perm.mem_support.mp hmA1) ((π1 ^ k).injective h1')
        have hx2 : (π2 ^ k) mA ∈ π2.support := by
          rw [Equiv.Perm.mem_support]
          intro hfix
          have h2' : (π2 ^ k) (π2 mA) = (π2 ^ k) mA := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hfix]
          exact (Equiv.Perm.mem_support.mp hmA2) ((π2 ^ k).injective h2')
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← ih]
        exact hstep ((π1 ^ k) mA) hx1 (ih ▸ hx2)
    have hsup_eq : ∀ y : Fin M, y ∈ π1.support ↔ y ∈ π2.support := by
      intro y
      constructor
      · intro hy1
        obtain ⟨k, hk⟩ := hc1.exists_pow_eq (Equiv.Perm.mem_support.mp hmA1)
          (Equiv.Perm.mem_support.mp hy1)
        rw [← hk, hpow k, Equiv.Perm.mem_support]
        intro hfix
        have h2' : (π2 ^ k) (π2 mA) = (π2 ^ k) mA := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hfix]
        exact (Equiv.Perm.mem_support.mp hmA2) ((π2 ^ k).injective h2')
      · intro hy2
        obtain ⟨k, hk⟩ := hc2.exists_pow_eq (Equiv.Perm.mem_support.mp hmA2)
          (Equiv.Perm.mem_support.mp hy2)
        rw [← hk, ← hpow k, Equiv.Perm.mem_support]
        intro hfix
        have h1' : (π1 ^ k) (π1 mA) = (π1 ^ k) mA := by
          rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply, hfix]
        exact (Equiv.Perm.mem_support.mp hmA1) ((π1 ^ k).injective h1')
    refine Equiv.ext fun x => ?_
    by_cases hx : x ∈ π1.support
    · exact hstep x hx ((hsup_eq x).mp hx)
    · have hx2 : x ∉ π2.support := fun h => hx ((hsup_eq x).mpr h)
      rw [Equiv.Perm.notMem_support.mp hx, Equiv.Perm.notMem_support.mp hx2]
  -- Claim 4: Off-diagonal product equals A (π mA) mA, so good => π mA = mB and bad => π mA = mC.
  have hprod_eq : ∀ (π : Equiv.Perm (Fin M)), π ≠ 1 → offDiagProd A π ≠ 0 →
      offDiagProd A π = A (π mA) mA := by
    intro π hπ hne
    obtain ⟨_, hmA⟩ := hisCycle π hπ hne
    unfold offDiagProd
    rw [← Finset.mul_prod_erase π.support _ hmA]
    have hrest : ∏ m ∈ π.support.erase mA, A (π m) m = 1 := by
      refine Finset.prod_eq_one fun m hm => ?_
      obtain ⟨hm_ne, hms⟩ := Finset.mem_erase.mp hm
      have hnz : A (π m) m ≠ 0 := fun h0 => hne (Finset.prod_eq_zero hms h0)
      exact ((hmono m hm_ne).2.1 (π m) (Equiv.Perm.mem_support.mp hms)).resolve_left hnz
    rw [hrest, mul_one]
  have hgood_mB : ∀ π : Equiv.Perm (Fin M), isGoodCompletion A π → π mA = mB := by
    intro π hg
    have hne : offDiagProd A π ≠ 0 := by
      rw [hg.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
    obtain ⟨hcyc, hmA⟩ := hisCycle π hg.1 hne
    have hnc : numCycles π = 1 := by simp [numCycles, hcyc.cycleFactorsFinset_eq_singleton]
    have hval : A (π mA) mA = -1 := by
      rw [← hprod_eq π hg.1 hne, hg.2, hnc]; norm_num
    have hneA : π mA ≠ mA := Equiv.Perm.mem_support.mp hmA
    by_contra hneB
    by_cases hC : π mA = mC
    · rw [hC, hsyn.2.2.2.2.2.1] at hval; omega
    · rw [hsyn.2.2.2.2.2.2 (π mA) hneA hneB hC] at hval; omega
  have hbad_mC : ∀ π : Equiv.Perm (Fin M), isBadCompletion A π → π mA = mC := by
    intro π hb
    have hne : offDiagProd A π ≠ 0 := by
      rw [hb.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
    obtain ⟨hcyc, hmA⟩ := hisCycle π hb.1 hne
    have hnc : numCycles π = 1 := by simp [numCycles, hcyc.cycleFactorsFinset_eq_singleton]
    have hval : A (π mA) mA = 1 := by
      rw [← hprod_eq π hb.1 hne, hb.2, hnc]; norm_num
    have hneA : π mA ≠ mA := Equiv.Perm.mem_support.mp hmA
    by_contra hneC
    by_cases hB : π mA = mB
    · rw [hB, hsyn.2.2.2.2.1] at hval; omega
    · rw [hsyn.2.2.2.2.2.2 (π mA) hneA hB hneC] at hval; omega
  have hg_le : goodCount A ≤ 1 := by
    unfold goodCount
    rw [Finset.card_le_one]
    intro π1 h1 π2 h2
    have hg1 := (Finset.mem_filter.mp h1).2
    have hg2 := (Finset.mem_filter.mp h2).2
    have hne1 : offDiagProd A π1 ≠ 0 := by
      rw [hg1.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π1) with h | h <;> omega
    have hne2 : offDiagProd A π2 ≠ 0 := by
      rw [hg2.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π2) with h | h <;> omega
    exact huniq π1 π2 hg1.1 hne1 hg2.1 hne2 ((hgood_mB π1 hg1).trans (hgood_mB π2 hg2).symm)
  have hb_le : badCount A ≤ 1 := by
    unfold badCount
    rw [Finset.card_le_one]
    intro π1 h1 π2 h2
    have hb1 := (Finset.mem_filter.mp h1).2
    have hb2 := (Finset.mem_filter.mp h2).2
    have hne1 : offDiagProd A π1 ≠ 0 := by
      rw [hb1.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π1) with h | h <;> omega
    have hne2 : offDiagProd A π2 ≠ 0 := by
      rw [hb2.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π2) with h | h <;> omega
    exact huniq π1 π2 hb1.1 hne1 hb2.1 hne2 ((hbad_mC π1 hb1).trans (hbad_mC π2 hb2).symm)
  have hid := main_theorem_signed_det A hunit
  have hne_signed : (-1 : ℤ) ^ M * A.det ≠ 0 := by
    intro h0
    rcases mul_eq_zero.mp h0 with hp | hd
    · rcases neg_one_pow_eq_or (R := ℤ) M with h | h <;> omega
    · exact hdet hd
  exact ⟨hg_le, hb_le, by omega⟩

/-! ## Proof 3: Corollary 4.2(1)-(5) & Published Erratum Audit at L899 -/

theorem solution_corollary42_and_erratum_L899 :
    StatementCorollary42AndPublishedErratumL899 := by
  have hex1_det : example1Matrix.det = 1 := by simp [Matrix.det_fin_three, example1Matrix]
  have hex2_det : example2Matrix.det = -2 := by simp [Matrix.det_fin_three, example2Matrix]
  have h2g_det : twoGoodCyclesMatrix.det = -3 := by
    simp [Matrix.det_fin_three, twoGoodCyclesMatrix]
  obtain ⟨hex1_g, hex1_b⟩ := example1_counts
  obtain ⟨hex2_g, hex2_b⟩ := example2_counts
  obtain ⟨h2g_g, h2g_b⟩ := twoGood_counts
  refine ⟨⟨hex1_det, hex1_g, hex1_b, hex2_det, hex2_g, hex2_b⟩, ?_, ?_, ?_, ?_⟩
  · intro M A hA
    have hid := main_theorem_signed_det A hA
    refine ⟨fun h => by rw [hid, h.1, h.2]; norm_num,
      fun h => by rw [hid, h.1, h.2]; norm_num,
      fun h => ?_,
      fun h => by rw [hid, h.1, h.2]; norm_num⟩
    have hmul : (-1 : ℤ) ^ M * A.det = 0 := by rw [hid, h.1, h.2]; norm_num
    rcases mul_eq_zero.mp hmul with hp | hd
    · rcases neg_one_pow_eq_or (R := ℤ) M with h' | h' <;> omega
    · exact hd
  · intro M A c hc hmono hne
    exact det_zero_of_monomolecular_cycle A c hc hmono hne
  · intro M A mA mB mC hsyn hmono hdet
    exact corollary42_item5 A mA mB mC hsyn hmono hdet
  · refine ⟨fun G B => by ring, ?_, ?_, ?_⟩
    · rw [hex1_g, hex1_b, hex1_det]; norm_num
    · rw [hex2_g, hex2_b, hex2_det]; norm_num
    · rw [h2g_det, h2g_g, h2g_b]; norm_num

/-! ## Helper Lemmas: Lemma 8.1 (`propSNB`) & Theorem 5.1 -/

private lemma lemma_propSNB {M N : ℕ} {J1 J2 Jk : Fin M → Fin N} {mb : Fin M}
    (hdiff : J1 mb ≠ J2 mb) (hagree : ∀ m, m ≠ mb → J1 m = J2 m)
    (hne1 : Jk ≠ J1) (hne2 : Jk ≠ J2) :
    (∃ mk, Jk mk ≠ J1 mk ∧ Jk mk ≠ J2 mk) ∧
    (csDist Jk J1 = 1 → csDist Jk J2 = 1 →
      Jk mb ≠ J1 mb ∧ Jk mb ≠ J2 mb ∧ ∀ mk, Jk mk ≠ J1 mk → Jk mk ≠ J2 mk → mk = mb) := by
  have hex : ∃ mk, Jk mk ≠ J1 mk ∧ Jk mk ≠ J2 mk := by
    by_cases h1 : Jk mb = J1 mb
    · have hex1 : ∃ m, Jk m ≠ J1 m := by
        by_contra hall
        push Not at hall
        exact hne1 (funext hall)
      obtain ⟨m, hm⟩ := hex1
      have hmb : m ≠ mb := fun h => hm (h ▸ h1)
      exact ⟨m, hm, by rw [← hagree m hmb]; exact hm⟩
    · by_cases h2 : Jk mb = J2 mb
      · have hex2 : ∃ m, Jk m ≠ J2 m := by
          by_contra hall
          push Not at hall
          exact hne2 (funext hall)
        obtain ⟨m, hm⟩ := hex2
        have hmb : m ≠ mb := fun h => hm (h ▸ h2)
        exact ⟨m, by rw [hagree m hmb]; exact hm, hm⟩
      · exact ⟨mb, h1, h2⟩
  refine ⟨hex, fun hd1 hd2 => ?_⟩
  have hne_mb1 : Jk mb ≠ J1 mb := by
    intro h1
    have hex1 : ∃ m, Jk m ≠ J1 m := by
      by_contra hall; push Not at hall; exact hne1 (funext hall)
    obtain ⟨m, hm⟩ := hex1
    have hmb : m ≠ mb := fun h => hm (h ▸ h1)
    have hsub : ({m, mb} : Finset (Fin M)) ⊆ Finset.univ.filter (fun x => Jk x ≠ J2 x) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hx with hxm | hx2
      · rw [hxm, ← hagree m hmb]; exact hm
      · rw [Finset.mem_singleton.mp hx2, h1]; exact hdiff
    have hle : 2 ≤ csDist Jk J2 := by
      calc 2 = ({m, mb} : Finset (Fin M)).card := (Finset.card_pair hmb).symm
        _ ≤ csDist Jk J2 := Finset.card_le_card hsub
    omega
  have hne_mb2 : Jk mb ≠ J2 mb := by
    intro h2
    have hex2 : ∃ m, Jk m ≠ J2 m := by
      by_contra hall; push Not at hall; exact hne2 (funext hall)
    obtain ⟨m, hm⟩ := hex2
    have hmb : m ≠ mb := fun h => hm (h ▸ h2)
    have hsub : ({m, mb} : Finset (Fin M)) ⊆ Finset.univ.filter (fun x => Jk x ≠ J1 x) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.mp hx with hxm | hx2
      · rw [hxm, hagree m hmb]; exact hm
      · rw [Finset.mem_singleton.mp hx2, h2]; exact hdiff.symm
    have hle : 2 ≤ csDist Jk J1 := by
      calc 2 = ({m, mb} : Finset (Fin M)).card := (Finset.card_pair hmb).symm
        _ ≤ csDist Jk J1 := Finset.card_le_card hsub
    omega
  refine ⟨hne_mb1, hne_mb2, fun mk hmk1 _ => ?_⟩
  have h1 : mk ∈ Finset.univ.filter (fun x => Jk x ≠ J1 x) := by simp [hmk1]
  have h2 : mb ∈ Finset.univ.filter (fun x => Jk x ≠ J1 x) := by simp [hne_mb1]
  exact Finset.card_le_one.mp hd1.le mk h1 mb h2

private lemma canonicalReactivity_strict {M N : ℕ} (S : Matrix (Fin M) (Fin N) ℝ)
    (J1 J2 : Fin M → Fin N) (mb : Fin M) {u v eps : ℝ} (hu : 0 < u) (hv : 0 < v) (heps : 0 < eps) :
    IsStrictReactivityMatrix S (canonicalReactivity S J1 J2 mb u v eps) := by
  classical
  refine ⟨fun j m hnot => ?_, fun j m hlt => ?_⟩
  · unfold canonicalReactivity
    simp only [Matrix.of_apply, if_neg hnot]
  · unfold canonicalReactivity
    simp only [Matrix.of_apply, if_pos hlt]
    split_ifs <;> linarith

private lemma prod_canonical_J1 {M N : ℕ} {S : Matrix (Fin M) (Fin N) ℝ}
    {J1 J2 : Fin M → Fin N} {mb : Fin M} (hJ1 : IsChildSelection S J1) (u v eps : ℝ) :
    ∏ m : Fin M, canonicalReactivity S J1 J2 mb u v eps (J1 m) m = u := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mb)]
  have hmb : canonicalReactivity S J1 J2 mb u v eps (J1 mb) mb = u := by
    unfold canonicalReactivity
    simp [hJ1.2 mb]
  have hrest : ∏ m ∈ Finset.univ.erase mb, canonicalReactivity S J1 J2 mb u v eps (J1 m) m = 1 := by
    refine Finset.prod_eq_one fun m hm => ?_
    have hne : m ≠ mb := (Finset.mem_erase.mp hm).1
    unfold canonicalReactivity
    simp [hJ1.2 m, hne]
  rw [hmb, hrest, mul_one]

private lemma prod_canonical_J2 {M N : ℕ} {S : Matrix (Fin M) (Fin N) ℝ}
    {J1 J2 : Fin M → Fin N} {mb : Fin M} (hJ2 : IsChildSelection S J2)
    (hdiff : J1 mb ≠ J2 mb) (hagree : ∀ m, m ≠ mb → J1 m = J2 m) (u v eps : ℝ) :
    ∏ m : Fin M, canonicalReactivity S J1 J2 mb u v eps (J2 m) m = v := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mb)]
  have hmb : canonicalReactivity S J1 J2 mb u v eps (J2 mb) mb = v := by
    unfold canonicalReactivity
    simp [hJ2.2 mb, hdiff.symm]
  have hrest : ∏ m ∈ Finset.univ.erase mb, canonicalReactivity S J1 J2 mb u v eps (J2 m) m = 1 := by
    refine Finset.prod_eq_one fun m hm => ?_
    have hne : m ≠ mb := (Finset.mem_erase.mp hm).1
    unfold canonicalReactivity
    simp [hJ2.2 m, hne, hagree m hne]
  rw [hmb, hrest, mul_one]

private lemma canonical_entry_eq_eps {M N : ℕ} {S : Matrix (Fin M) (Fin N) ℝ}
    {J1 J2 : Fin M → Fin N} {mb mk : Fin M} {j : Fin N}
    (hlt : S mk j < 0) (hne1 : j ≠ J1 mk) (hne2 : j ≠ J2 mk) (u v eps : ℝ) :
    canonicalReactivity S J1 J2 mb u v eps j mk = eps := by
  classical
  unfold canonicalReactivity
  simp only [Matrix.of_apply, if_pos hlt]
  by_cases h : mk = mb
  · subst h
    simp [hne1, hne2]
  · simp [h, hne1]

private lemma prod_le_eps_mul_pow {M : ℕ} (f : Fin M → ℝ) (mk : Fin M) {eps B : ℝ}
    (hmk : f mk = eps) (hf : ∀ m, 0 ≤ f m ∧ f m ≤ B) :
    0 ≤ ∏ m : Fin M, f m ∧ ∏ m : Fin M, f m ≤ eps * B ^ (M - 1) := by
  have hnn : 0 ≤ ∏ m : Fin M, f m := Finset.prod_nonneg fun m _ => (hf m).1
  refine ⟨hnn, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mk), hmk]
  have heps_nn : 0 ≤ eps := hmk ▸ (hf mk).1
  have hprod_le : ∏ m ∈ Finset.univ.erase mk, f m ≤ B ^ (M - 1) := by
    calc ∏ m ∈ Finset.univ.erase mk, f m
        ≤ ∏ _m ∈ Finset.univ.erase mk, B :=
          Finset.prod_le_prod (fun m _ => (hf m).1) (fun m _ => (hf m).2)
      _ = B ^ (Finset.univ.erase mk).card := Finset.prod_const B
      _ = B ^ (M - 1) := by simp [Finset.card_erase_of_mem, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left hprod_le heps_nn

/-! ## Proof 4: Lemma 8.1 & Theorem 5.1 (Change of Stability & Zero Crossing) -/

theorem solution_change_of_stability_bifurcation :
    StatementChangeOfStabilityBifurcation := by
  refine ⟨?_, ?_, ?_⟩
  · intro M N J1 J2 J3
    refine ⟨?_, ?_, ?_⟩
    · unfold csDist
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro h; funext m; by_contra hne; exact h (Finset.mem_univ m) hne
      · intro h m _ hne; exact hne (congrFun h m)
    · unfold csDist
      congr 1
      refine Finset.filter_congr fun m _ => ne_comm
    · unfold csDist
      calc (Finset.univ.filter fun m => J1 m ≠ J3 m).card
          ≤ ((Finset.univ.filter fun m => J1 m ≠ J2 m) ∪
              (Finset.univ.filter fun m => J2 m ≠ J3 m)).card := by
            refine Finset.card_le_card fun m hm => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hm ⊢
            by_cases h12 : J1 m = J2 m
            · exact Or.inr (h12 ▸ hm)
            · exact Or.inl h12
        _ ≤ _ := Finset.card_union_le _ _
  · intro M N J1 J2 Jk mb hdiff hagree hne1 hne2
    exact lemma_propSNB hdiff hagree hne1 hne2
  · intro M N S J1 J2 mb hJ1 hJ2 hdiff hagree hgood hbad
    classical
    have hJ1_ne_J2 : J1 ≠ J2 := fun h => hdiff (congrFun h mb)
    have hJ1_mem : J1 ∈ childSelectionSet S := by
      unfold childSelectionSet; simp [hJ1]
    have hJ2_mem : J2 ∈ (childSelectionSet S).erase J1 := by
      rw [Finset.mem_erase]
      exact ⟨hJ1_ne_J2.symm, by unfold childSelectionSet; simp [hJ2]⟩
    let remSet := ((childSelectionSet S).erase J1).erase J2
    have hdet_split : ∀ u v eps : ℝ, 0 < u → 0 < v → 0 < eps →
        (S * canonicalReactivity S J1 J2 mb u v eps).det =
          ((reshuffledMinor S J1).det * u + (reshuffledMinor S J2).det * v) +
            ∑ Jk ∈ remSet, (reshuffledMinor S Jk).det *
              ∏ m : Fin M, canonicalReactivity S J1 J2 mb u v eps (Jk m) m := by
      intro u v eps hu hv heps
      rw [cauchyBinet_childSelection S _ (canonicalReactivity_strict S J1 J2 mb hu hv heps).1]
      rw [← Finset.add_sum_erase (childSelectionSet S) _ hJ1_mem]
      rw [← Finset.add_sum_erase ((childSelectionSet S).erase J1) _ hJ2_mem]
      rw [prod_canonical_J1 hJ1 u v eps, prod_canonical_J2 hJ2 hdiff hagree u v eps]
      ring
    refine ⟨?_, ?_⟩
    · -- Part (i): arbitrary-small quantitative remainder bound
      intro u v delta hu hv hdelta
      let B : ℝ := max 1 (max u v)
      have hB1 : 1 ≤ B := le_max_left _ _
      have hBu : u ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
      have hBv : v ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
      have hBnn : 0 ≤ B := le_trans zero_le_one hB1
      let C : ℝ := (∑ Jk ∈ remSet, |(reshuffledMinor S Jk).det|) * B ^ (M - 1)
      have hCnn : 0 ≤ C := mul_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) (pow_nonneg hBnn _)
      let eps : ℝ := min 1 (delta / (2 * (C + 1)))
      have heps_pos : 0 < eps := lt_min zero_lt_one (div_pos hdelta (by linarith))
      have heps_le1 : eps ≤ 1 := min_le_left _ _
      have heps_leB : eps ≤ B := le_trans heps_le1 hB1
      refine ⟨eps, heps_pos, ?_⟩
      rw [hdet_split u v eps hu hv heps_pos, add_sub_cancel_left]
      have hbound :
          |∑ Jk ∈ remSet, (reshuffledMinor S Jk).det *
            ∏ m : Fin M, canonicalReactivity S J1 J2 mb u v eps (Jk m) m| ≤ eps * C := by
        calc |∑ Jk ∈ remSet, (reshuffledMinor S Jk).det *
                ∏ m : Fin M, canonicalReactivity S J1 J2 mb u v eps (Jk m) m|
            ≤ ∑ Jk ∈ remSet, |(reshuffledMinor S Jk).det *
                ∏ m : Fin M, canonicalReactivity S J1 J2 mb u v eps (Jk m) m| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ Jk ∈ remSet, |(reshuffledMinor S Jk).det| * (eps * B ^ (M - 1)) := by
              refine Finset.sum_le_sum fun Jk hJk => ?_
              have hJk_ne2 : Jk ≠ J2 := (Finset.mem_erase.mp hJk).1
              have hJk_er1 := (Finset.mem_erase.mp hJk).2
              have hJk_ne1 : Jk ≠ J1 := (Finset.mem_erase.mp hJk_er1).1
              have hJk_cs : IsChildSelection S Jk := by
                have hm := (Finset.mem_erase.mp hJk_er1).2
                unfold childSelectionSet at hm
                exact (Finset.mem_filter.mp hm).2
              obtain ⟨mk, hmk1, hmk2⟩ := (lemma_propSNB hdiff hagree hJk_ne1 hJk_ne2).1
              have hmk_eq : canonicalReactivity S J1 J2 mb u v eps (Jk mk) mk = eps :=
                canonical_entry_eq_eps (hJk_cs.2 mk) hmk1 hmk2 u v eps
              have hfac : ∀ m, 0 ≤ canonicalReactivity S J1 J2 mb u v eps (Jk m) m ∧
                  canonicalReactivity S J1 J2 mb u v eps (Jk m) m ≤ B := by
                intro m
                unfold canonicalReactivity
                simp only [Matrix.of_apply, if_pos (hJk_cs.2 m)]
                split_ifs <;> constructor <;> linarith
              obtain ⟨hpn, hple⟩ := prod_le_eps_mul_pow
                (fun m => canonicalReactivity S J1 J2 mb u v eps (Jk m) m) mk hmk_eq hfac
              rw [abs_mul, abs_of_nonneg hpn]
              exact mul_le_mul_of_nonneg_left hple (abs_nonneg _)
          _ = eps * C := by
              rw [← Finset.sum_mul]
              dsimp only [C]
              ring
      have heps_small : eps ≤ delta / (2 * (C + 1)) := min_le_right _ _
      have hlt : eps * C < delta := by
        calc eps * C ≤ (delta / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right heps_small hCnn
          _ < delta := by
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
              nlinarith
      exact lt_of_le_of_lt hbound hlt
    · -- Part (ii): constructive sign reversal and exact zero crossing via affine linearity in u
      let S1 := (childSelectionSet S).filter fun J => J mb = J1 mb
      let S2 := (childSelectionSet S).filter fun J => J mb ≠ J1 mb
      have hJ1_S1 : J1 ∈ S1 := Finset.mem_filter.mpr ⟨hJ1_mem, rfl⟩
      have hJ2_S2 : J2 ∈ S2 := Finset.mem_filter.mpr ⟨by unfold childSelectionSet; simp [hJ2], hdiff.symm⟩
      let α : ℝ → ℝ := fun eps =>
        ∑ J ∈ S1, (reshuffledMinor S J).det *
          ∏ m ∈ Finset.univ.erase mb, canonicalReactivity S J1 J2 mb 1 1 eps (J m) m
      let β : ℝ → ℝ := fun eps =>
        ∑ J ∈ S2, (reshuffledMinor S J).det *
          ∏ m : Fin M, canonicalReactivity S J1 J2 mb 1 1 eps (J m) m
      have haff : ∀ u eps : ℝ, 0 < u → 0 < eps →
          (S * canonicalReactivity S J1 J2 mb u 1 eps).det = α eps * u + β eps := by
        intro u eps hu heps
        rw [cauchyBinet_childSelection S _ (canonicalReactivity_strict S J1 J2 mb hu zero_lt_one heps).1]
        rw [← Finset.sum_filter_add_sum_filter_not (childSelectionSet S) (fun J => J mb = J1 mb)]
        congr 1
        · dsimp only [α, S1]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun J hJ => ?_
          obtain ⟨_, hJmb⟩ := Finset.mem_filter.mp hJ
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mb)]
          have hmb_u : canonicalReactivity S J1 J2 mb u 1 eps (J mb) mb = u := by
            unfold canonicalReactivity; simp [hJmb, hJ1.2 mb]
          have hrest :
              ∏ m ∈ Finset.univ.erase mb, canonicalReactivity S J1 J2 mb u 1 eps (J m) m =
              ∏ m ∈ Finset.univ.erase mb, canonicalReactivity S J1 J2 mb 1 1 eps (J m) m := by
            refine Finset.prod_congr rfl fun m hm => ?_
            have hne : m ≠ mb := (Finset.mem_erase.mp hm).1
            unfold canonicalReactivity; simp [hne]
          rw [hmb_u, hrest]; ring
        · dsimp only [β, S2]
          refine Finset.sum_congr rfl fun J hJ => ?_
          obtain ⟨_, hJmb⟩ := Finset.mem_filter.mp hJ
          congr 1
          refine Finset.prod_congr rfl fun m _ => ?_
          unfold canonicalReactivity
          by_cases hm : m = mb
          · subst hm; simp [hJmb]
          · simp [hm]
      let C1 : ℝ := ∑ J ∈ S1.erase J1, |(reshuffledMinor S J).det|
      let C2 : ℝ := ∑ J ∈ S2.erase J2, |(reshuffledMinor S J).det|
      have hC1nn : 0 ≤ C1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hC2nn : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hα_bd : ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
          |α eps - (reshuffledMinor S J1).det| ≤ eps * C1 := by
        intro eps heps heps1
        dsimp only [α]
        rw [← Finset.add_sum_erase S1 _ hJ1_S1]
        have hJ1_prod :
            ∏ m ∈ Finset.univ.erase mb, canonicalReactivity S J1 J2 mb 1 1 eps (J1 m) m = 1 := by
          refine Finset.prod_eq_one fun m hm => ?_
          have hne : m ≠ mb := (Finset.mem_erase.mp hm).1
          unfold canonicalReactivity; simp [hJ1.2 m, hne]
        rw [hJ1_prod, mul_one, add_sub_cancel_left]
        calc |∑ J ∈ S1.erase J1, (reshuffledMinor S J).det *
                ∏ m ∈ Finset.univ.erase mb, canonicalReactivity S J1 J2 mb 1 1 eps (J m) m|
            ≤ ∑ J ∈ S1.erase J1, |(reshuffledMinor S J).det *
                ∏ m ∈ Finset.univ.erase mb, canonicalReactivity S J1 J2 mb 1 1 eps (J m) m| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ J ∈ S1.erase J1, |(reshuffledMinor S J).det| * eps := by
              refine Finset.sum_le_sum fun J hJ => ?_
              have hJne1 : J ≠ J1 := (Finset.mem_erase.mp hJ).1
              have hJS1 := (Finset.mem_erase.mp hJ).2
              obtain ⟨hJm, hJmb⟩ := Finset.mem_filter.mp hJS1
              have hJcs : IsChildSelection S J := by
                unfold childSelectionSet at hJm; exact (Finset.mem_filter.mp hJm).2
              have hexm : ∃ mk ∈ Finset.univ.erase mb, J mk ≠ J1 mk := by
                have hex : ∃ m, J m ≠ J1 m := by
                  by_contra hall; push Not at hall; exact hJne1 (funext hall)
                obtain ⟨mk, hmk⟩ := hex
                exact ⟨mk, Finset.mem_erase.mpr ⟨fun h => hmk (h ▸ hJmb), Finset.mem_univ mk⟩, hmk⟩
              obtain ⟨mk, hmk_er, hmk_ne⟩ := hexm
              have hmk_mb : mk ≠ mb := (Finset.mem_erase.mp hmk_er).1
              have hfac : ∀ m ∈ Finset.univ.erase mb,
                  0 ≤ canonicalReactivity S J1 J2 mb 1 1 eps (J m) m ∧
                  canonicalReactivity S J1 J2 mb 1 1 eps (J m) m ≤ 1 := by
                intro m _
                unfold canonicalReactivity
                simp only [Matrix.of_apply, if_pos (hJcs.2 m)]
                split_ifs <;> constructor <;> linarith
              have hpn : 0 ≤ ∏ m ∈ Finset.univ.erase mb,
                  canonicalReactivity S J1 J2 mb 1 1 eps (J m) m :=
                Finset.prod_nonneg fun m hm => (hfac m hm).1
              have hple : ∏ m ∈ Finset.univ.erase mb,
                  canonicalReactivity S J1 J2 mb 1 1 eps (J m) m ≤ eps := by
                rw [← Finset.mul_prod_erase (Finset.univ.erase mb) _ hmk_er]
                have hmk_eq : canonicalReactivity S J1 J2 mb 1 1 eps (J mk) mk = eps := by
                  unfold canonicalReactivity
                  simp [hJcs.2 mk, hmk_mb, hmk_ne]
                rw [hmk_eq]
                have hrest1 : ∏ m ∈ (Finset.univ.erase mb).erase mk,
                    canonicalReactivity S J1 J2 mb 1 1 eps (J m) m ≤ 1 := by
                  calc ∏ m ∈ (Finset.univ.erase mb).erase mk,
                          canonicalReactivity S J1 J2 mb 1 1 eps (J m) m
                      ≤ ∏ _m ∈ (Finset.univ.erase mb).erase mk, (1 : ℝ) :=
                        Finset.prod_le_prod (fun m hm => (hfac m (Finset.mem_of_mem_erase hm)).1)
                          (fun m hm => (hfac m (Finset.mem_of_mem_erase hm)).2)
                    _ = 1 := Finset.prod_const_one
                nlinarith
              rw [abs_mul, abs_of_nonneg hpn]
              exact mul_le_mul_of_nonneg_left hple (abs_nonneg _)
          _ = eps * C1 := by rw [← Finset.sum_mul, mul_comm]
      have hβ_bd : ∀ eps : ℝ, 0 < eps → eps ≤ 1 →
          |β eps - (reshuffledMinor S J2).det| ≤ eps * C2 := by
        intro eps heps heps1
        dsimp only [β]
        rw [← Finset.add_sum_erase S2 _ hJ2_S2]
        rw [prod_canonical_J2 hJ2 hdiff hagree 1 1 eps, mul_one, add_sub_cancel_left]
        calc |∑ J ∈ S2.erase J2, (reshuffledMinor S J).det *
                ∏ m : Fin M, canonicalReactivity S J1 J2 mb 1 1 eps (J m) m|
            ≤ ∑ J ∈ S2.erase J2, |(reshuffledMinor S J).det *
                ∏ m : Fin M, canonicalReactivity S J1 J2 mb 1 1 eps (J m) m| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ J ∈ S2.erase J2, |(reshuffledMinor S J).det| * eps := by
              refine Finset.sum_le_sum fun J hJ => ?_
              have hJne2 : J ≠ J2 := (Finset.mem_erase.mp hJ).1
              have hJS2 := (Finset.mem_erase.mp hJ).2
              obtain ⟨hJm, hJmb⟩ := Finset.mem_filter.mp hJS2
              have hJne1 : J ≠ J1 := fun h => hJmb (congrFun h mb)
              have hJcs : IsChildSelection S J := by
                unfold childSelectionSet at hJm; exact (Finset.mem_filter.mp hJm).2
              obtain ⟨mk, hmk1, hmk2⟩ := (lemma_propSNB hdiff hagree hJne1 hJne2).1
              have hmk_eq : canonicalReactivity S J1 J2 mb 1 1 eps (J mk) mk = eps :=
                canonical_entry_eq_eps (hJcs.2 mk) hmk1 hmk2 1 1 eps
              have hfac : ∀ m, 0 ≤ canonicalReactivity S J1 J2 mb 1 1 eps (J m) m ∧
                  canonicalReactivity S J1 J2 mb 1 1 eps (J m) m ≤ 1 := by
                intro m
                unfold canonicalReactivity
                simp only [Matrix.of_apply, if_pos (hJcs.2 m)]
                split_ifs <;> constructor <;> linarith
              obtain ⟨hpn, hple⟩ := prod_le_eps_mul_pow
                (fun m => canonicalReactivity S J1 J2 mb 1 1 eps (J m) m) mk hmk_eq hfac
              rw [one_pow, mul_one] at hple
              rw [abs_mul, abs_of_nonneg hpn]
              exact mul_le_mul_of_nonneg_left hple (abs_nonneg _)
          _ = eps * C2 := by rw [← Finset.sum_mul, mul_comm]
      set d1 := (reshuffledMinor S J1).det
      set d2 := (reshuffledMinor S J2).det
      have hd1_ne : d1 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hgood; exact lt_irrefl 0 hgood
      have hd2_ne : d2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hbad; exact lt_irrefl 0 hbad
      have hd_opp : d1 * d2 < 0 := by
        have hmul : ((-1 : ℝ) ^ M * d1) * ((-1 : ℝ) ^ M * d2) < 0 :=
          mul_neg_of_pos_of_neg hgood hbad
        have hsq : ((-1 : ℝ) ^ M) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have heq : ((-1 : ℝ) ^ M * d1) * ((-1 : ℝ) ^ M * d2) = d1 * d2 := by
          calc ((-1 : ℝ) ^ M * d1) * ((-1 : ℝ) ^ M * d2)
              = ((-1 : ℝ) ^ M) ^ 2 * (d1 * d2) := by ring
            _ = d1 * d2 := by rw [hsq, one_mul]
        linarith
      let eps : ℝ := min 1 (min (|d1| / (2 * (C1 + 1))) (|d2| / (2 * (C2 + 1))))
      have heps_pos : 0 < eps :=
        lt_min zero_lt_one (lt_min (div_pos (abs_pos.mpr hd1_ne) (by linarith))
          (div_pos (abs_pos.mpr hd2_ne) (by linarith)))
      have heps1 : eps ≤ 1 := min_le_left _ _
      have hα_close : |α eps - d1| < |d1| := by
        have h1 := hα_bd eps heps_pos heps1
        have h2 : eps ≤ |d1| / (2 * (C1 + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
        have h3 : eps * C1 < |d1| := by
          calc eps * C1 ≤ (|d1| / (2 * (C1 + 1))) * C1 := mul_le_mul_of_nonneg_right h2 hC1nn
            _ < |d1| := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
                have := abs_pos.mpr hd1_ne
                nlinarith
        exact lt_of_le_of_lt h1 h3
      have hβ_close : |β eps - d2| < |d2| := by
        have h1 := hβ_bd eps heps_pos heps1
        have h2 : eps ≤ |d2| / (2 * (C2 + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
        have h3 : eps * C2 < |d2| := by
          calc eps * C2 ≤ (|d2| / (2 * (C2 + 1))) * C2 := mul_le_mul_of_nonneg_right h2 hC2nn
            _ < |d2| := by
                rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
                have := abs_pos.mpr hd2_ne
                nlinarith
        exact lt_of_le_of_lt h1 h3
      have hα_sign : 0 < α eps * d1 := by
        rw [abs_lt] at hα_close
        rcases lt_or_gt_of_ne hd1_ne with hneg | hpos
        · rw [abs_of_neg hneg] at hα_close
          have hαn : α eps < 0 := by linarith
          exact mul_pos_of_neg_of_neg hαn hneg
        · rw [abs_of_pos hpos] at hα_close
          have hαp : 0 < α eps := by linarith
          exact mul_pos hαp hpos
      have hβ_sign : 0 < β eps * d2 := by
        rw [abs_lt] at hβ_close
        rcases lt_or_gt_of_ne hd2_ne with hneg | hpos
        · rw [abs_of_neg hneg] at hβ_close
          have hβn : β eps < 0 := by linarith
          exact mul_pos_of_neg_of_neg hβn hneg
        · rw [abs_of_pos hpos] at hβ_close
          have hβp : 0 < β eps := by linarith
          exact mul_pos hβp hpos
      have hαβ_neg : α eps * β eps < 0 := by
        have hprod : (α eps * d1) * (β eps * d2) = (α eps * β eps) * (d1 * d2) := by ring
        have hpos : 0 < (α eps * β eps) * (d1 * d2) := hprod ▸ mul_pos hα_sign hβ_sign
        by_contra hge
        push Not at hge
        have : (α eps * β eps) * (d1 * d2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hge hd_opp.le
        linarith
      have hα_ne : α eps ≠ 0 := fun h0 => by rw [h0, zero_mul] at hαβ_neg; exact lt_irrefl 0 hαβ_neg
      have hβ_ne : β eps ≠ 0 := fun h0 => by rw [h0, mul_zero] at hαβ_neg; exact lt_irrefl 0 hαβ_neg
      let u0 : ℝ := -(β eps) / α eps
      have hu0_pos : 0 < u0 := by
        dsimp only [u0]
        rcases lt_or_gt_of_ne hα_ne with hαn | hαp
        · have hβp : 0 < β eps := by nlinarith
          exact div_pos_of_neg_of_neg (by linarith) hαn
        · have hβn : β eps < 0 := by nlinarith
          exact div_pos (by linarith) hαp
      have hf0 : (S * canonicalReactivity S J1 J2 mb u0 1 eps).det = 0 := by
        rw [haff u0 eps hu0_pos heps_pos]
        dsimp only [u0]
        field_simp [hα_ne]
        ring
      have hf2 : (S * canonicalReactivity S J1 J2 mb (2 * u0) 1 eps).det = -(β eps) := by
        rw [haff (2 * u0) eps (by linarith) heps_pos]
        dsimp only [u0]
        field_simp [hα_ne]
        ring
      have hfh : (S * canonicalReactivity S J1 J2 mb (u0 / 2) 1 eps).det = β eps / 2 := by
        rw [haff (u0 / 2) eps (by linarith) heps_pos]
        dsimp only [u0]
        field_simp [hα_ne]
        ring
      rcases lt_or_gt_of_ne hβ_ne with hβn | hβp
      · refine ⟨canonicalReactivity S J1 J2 mb (2 * u0) 1 eps,
          canonicalReactivity S J1 J2 mb (u0 / 2) 1 eps,
          canonicalReactivity S J1 J2 mb u0 1 eps,
          canonicalReactivity_strict S J1 J2 mb (by linarith) zero_lt_one heps_pos,
          by rw [hf2]; linarith,
          canonicalReactivity_strict S J1 J2 mb (by linarith) zero_lt_one heps_pos,
          by rw [hfh]; linarith,
          canonicalReactivity_strict S J1 J2 mb hu0_pos zero_lt_one heps_pos,
          hf0⟩
      · refine ⟨canonicalReactivity S J1 J2 mb (u0 / 2) 1 eps,
          canonicalReactivity S J1 J2 mb (2 * u0) 1 eps,
          canonicalReactivity S J1 J2 mb u0 1 eps,
          canonicalReactivity_strict S J1 J2 mb (by linarith) zero_lt_one heps_pos,
          by rw [hfh]; linarith,
          canonicalReactivity_strict S J1 J2 mb (by linarith) zero_lt_one heps_pos,
          by rw [hf2]; linarith,
          canonicalReactivity_strict S J1 J2 mb hu0_pos zero_lt_one heps_pos,
          hf0⟩

/-! ## Helper Lemmas: E. coli TCA-Glyoxylate Subnetwork (Section 6, Figure 3) -/

private lemma ecoliStoich_neg_iff (i : Fin 8) (j : Fin 9) :
    ecoliStoich i j < 0 ↔ ecoliStoichInt i j < 0 := by
  unfold ecoliStoich
  simp only [Matrix.map_apply, Int.cast_lt_zero]

private lemma ecoli_neg_cases : ∀ (m : Fin 8) (j : Fin 9), ecoliStoichInt m j < 0 →
    (m = 0 ∧ j = 0) ∨ (m = 1 ∧ j = 1) ∨ (m = 2 ∧ (j = 2 ∨ j = 3)) ∨
    (m = 3 ∧ j = 4) ∨ (m = 4 ∧ j = 5) ∨ (m = 5 ∧ j = 6) ∨
    (m = 6 ∧ j = 7) ∨ (m = 7 ∧ (j = 0 ∨ j = 4 ∨ j = 8)) := by
  intro m j; fin_cases m <;> fin_cases j <;> decide

private lemma ecoli_childSelection_iff (J : Fin 8 → Fin 9) :
    IsChildSelection ecoliStoich J ↔ J = ecoliJ1 ∨ J = ecoliJ2 := by
  constructor
  · rintro ⟨hinj, hneg⟩
    have hnegI : ∀ m, ecoliStoichInt m (J m) < 0 := fun m => (ecoliStoich_neg_iff m (J m)).mp (hneg m)
    have h0 : J 0 = 0 := by
      rcases ecoli_neg_cases 0 (J 0) (hnegI 0) with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      all_goals exact absurd h (by decide)
    have h1 : J 1 = 1 := by
      rcases ecoli_neg_cases 1 (J 1) (hnegI 1) with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact h
      all_goals exact absurd h (by decide)
    have h2_opts : J 2 = 2 ∨ J 2 = 3 := by
      rcases ecoli_neg_cases 2 (J 2) (hnegI 2) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
      all_goals exact absurd h (by decide)
    have h3 : J 3 = 4 := by
      rcases ecoli_neg_cases 3 (J 3) (hnegI 3) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
      all_goals exact absurd h (by decide)
    have h4 : J 4 = 5 := by
      rcases ecoli_neg_cases 4 (J 4) (hnegI 4) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
      all_goals exact absurd h (by decide)
    have h5 : J 5 = 6 := by
      rcases ecoli_neg_cases 5 (J 5) (hnegI 5) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
      all_goals exact absurd h (by decide)
    have h6 : J 6 = 7 := by
      rcases ecoli_neg_cases 6 (J 6) (hnegI 6) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
      · exact absurd h (by decide)
    have h7_opts : J 7 = 0 ∨ J 7 = 4 ∨ J 7 = 8 := by
      rcases ecoli_neg_cases 7 (J 7) (hnegI 7) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h
    have h7 : J 7 = 8 := by
      rcases h7_opts with h70 | h74 | h78
      · exact absurd (hinj (h70.trans h0.symm)) (by decide)
      · exact absurd (hinj (h74.trans h3.symm)) (by decide)
      · exact h78
    rcases h2_opts with h22 | h23
    · left
      funext m
      fin_cases m <;> first | exact h0 | exact h1 | exact h22 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
    · right
      funext m
      fin_cases m <;> first | exact h0 | exact h1 | exact h23 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
  · rintro (rfl | rfl)
    · refine ⟨by decide, fun m => ?_⟩
      rw [ecoliStoich_neg_iff]
      revert m; decide
    · refine ⟨by decide, fun m => ?_⟩
      rw [ecoliStoich_neg_iff]
      revert m; decide

private lemma fin8_perm_support_entry {A : Matrix (Fin 8) (Fin 8) ℤ} {π : Equiv.Perm (Fin 8)}
    (hne : offDiagProd A π ≠ 0) (m : Fin 8) : π m = m ∨ A (π m) m ≠ 0 := by
  by_cases hm : π m = m
  · exact Or.inl hm
  · right; intro h0; exact hne (Finset.prod_eq_zero (Equiv.Perm.mem_support.mpr hm) h0)

/-- Bad 5-cycle `c1 = (2 3 6 0 1)` (`ICT→Glyox→MAL→OAA→CIT→ICT`, L772) in `ecoliJ2`. -/
private def ecoliC1Fun : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨6, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩

private def ecoliC1Inv : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨6, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨3, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩

private def ecoliC1 : Equiv.Perm (Fin 8) where
  toFun := ecoliC1Fun
  invFun := ecoliC1Inv
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Bad 6-cycle `c2 = (2 4 5 6 0 1)` (`ICT→SUC→FUM→MAL→OAA→CIT→ICT`, L773) in `ecoliJ2`. -/
private def ecoliC2Fun : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨5, by decide⟩
  | ⟨5, _⟩ => ⟨6, by decide⟩
  | ⟨6, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩

private def ecoliC2Inv : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨6, by decide⟩
  | ⟨1, _⟩ => ⟨0, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨2, by decide⟩
  | ⟨5, _⟩ => ⟨4, by decide⟩
  | ⟨6, _⟩ => ⟨5, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩

private def ecoliC2 : Equiv.Perm (Fin 8) where
  toFun := ecoliC2Fun
  invFun := ecoliC2Inv
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private lemma ecoliJ1_unit : IsUnitChildMatrix (reshuffledMinor ecoliStoichInt ecoliJ1) :=
  ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide, fun m => by fin_cases m <;> decide⟩

private lemma ecoliJ2_unit : IsUnitChildMatrix (reshuffledMinor ecoliStoichInt ecoliJ2) :=
  ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide, fun m => by fin_cases m <;> decide⟩

private lemma ecoliJ1_nz_cases : ∀ (i j : Fin 8),
    reshuffledMinor ecoliStoichInt ecoliJ1 i j ≠ 0 →
    (j = 0 ∧ (i = 0 ∨ i = 1 ∨ i = 7)) ∨
    (j = 1 ∧ (i = 1 ∨ i = 2)) ∨
    (j = 2 ∧ i = 2) ∨
    (j = 3 ∧ (i = 3 ∨ i = 6 ∨ i = 7)) ∨
    (j = 4 ∧ (i = 4 ∨ i = 5)) ∨
    (j = 5 ∧ (i = 5 ∨ i = 6)) ∨
    (j = 6 ∧ (i = 6 ∨ i = 0)) ∨
    (j = 7 ∧ i = 7) := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma ecoliJ2_nz_cases : ∀ (i j : Fin 8),
    reshuffledMinor ecoliStoichInt ecoliJ2 i j ≠ 0 →
    (j = 0 ∧ (i = 0 ∨ i = 1 ∨ i = 7)) ∨
    (j = 1 ∧ (i = 1 ∨ i = 2)) ∨
    (j = 2 ∧ (i = 2 ∨ i = 3 ∨ i = 4)) ∨
    (j = 3 ∧ (i = 3 ∨ i = 6 ∨ i = 7)) ∨
    (j = 4 ∧ (i = 4 ∨ i = 5)) ∨
    (j = 5 ∧ (i = 5 ∨ i = 6)) ∨
    (j = 6 ∧ (i = 6 ∨ i = 0)) ∨
    (j = 7 ∧ i = 7) := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma ecoliJ1_analysis :
    goodCount (reshuffledMinor ecoliStoichInt ecoliJ1) = 0 ∧
    badCount (reshuffledMinor ecoliStoichInt ecoliJ1) = 0 ∧
    (reshuffledMinor ecoliStoichInt ecoliJ1).det = 1 := by
  classical
  set A1 := reshuffledMinor ecoliStoichInt ecoliJ1
  have hall : ∀ π : Equiv.Perm (Fin 8), offDiagProd A1 π ≠ 0 → π = 1 := by
    intro π hne
    have h7 : π 7 = 7 := by
      rcases fin8_perm_support_entry hne 7 with h | h
      · exact h
      · rcases ecoliJ1_nz_cases (π 7) 7 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩
        all_goals first | exact hi | exact absurd h' (by decide)
    have h2 : π 2 = 2 := by
      rcases fin8_perm_support_entry hne 2 with h | h
      · exact h
      · rcases ecoliJ1_nz_cases (π 2) 2 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
        all_goals first | exact hi | exact absurd h' (by decide)
    have h1 : π 1 = 1 := by
      rcases fin8_perm_support_entry hne 1 with h | h
      · exact h
      · have h1o : π 1 = 1 ∨ π 1 = 2 := by
          rcases ecoliJ1_nz_cases (π 1) 1 h with ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
          all_goals first | exact hi | exact absurd h' (by decide)
        exact h1o.resolve_right fun h12 => absurd (π.injective (h12.trans h2.symm)) (by decide)
    have h0 : π 0 = 0 := by
      rcases fin8_perm_support_entry hne 0 with h | h
      · exact h
      · have h0o : π 0 = 0 ∨ π 0 = 1 ∨ π 0 = 7 := by
          rcases ecoliJ1_nz_cases (π 0) 0 h with ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
          all_goals first | exact hi | exact absurd h' (by decide)
        rcases h0o with h00 | h01 | h07
        · exact h00
        · exact absurd (π.injective (h01.trans h1.symm)) (by decide)
        · exact absurd (π.injective (h07.trans h7.symm)) (by decide)
    have h6 : π 6 = 6 := by
      rcases fin8_perm_support_entry hne 6 with h | h
      · exact h
      · have h6o : π 6 = 6 ∨ π 6 = 0 := by
          rcases ecoliJ1_nz_cases (π 6) 6 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩
          all_goals first | exact hi | exact absurd h' (by decide)
        exact h6o.resolve_right fun h60 => absurd (π.injective (h60.trans h0.symm)) (by decide)
    have h3 : π 3 = 3 := by
      rcases fin8_perm_support_entry hne 3 with h | h
      · exact h
      · have h3o : π 3 = 3 ∨ π 3 = 6 ∨ π 3 = 7 := by
          rcases ecoliJ1_nz_cases (π 3) 3 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
          all_goals first | exact hi | exact absurd h' (by decide)
        rcases h3o with h33 | h36 | h37
        · exact h33
        · exact absurd (π.injective (h36.trans h6.symm)) (by decide)
        · exact absurd (π.injective (h37.trans h7.symm)) (by decide)
    have h5 : π 5 = 5 := by
      rcases fin8_perm_support_entry hne 5 with h | h
      · exact h
      · have h5o : π 5 = 5 ∨ π 5 = 6 := by
          rcases ecoliJ1_nz_cases (π 5) 5 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩
          all_goals first | exact hi | exact absurd h' (by decide)
        exact h5o.resolve_right fun h56 => absurd (π.injective (h56.trans h6.symm)) (by decide)
    have h4 : π 4 = 4 := by
      rcases fin8_perm_support_entry hne 4 with h | h
      · exact h
      · have h4o : π 4 = 4 ∨ π 4 = 5 := by
          rcases ecoliJ1_nz_cases (π 4) 4 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
          all_goals first | exact hi | exact absurd h' (by decide)
        exact h4o.resolve_right fun h45 => absurd (π.injective (h45.trans h5.symm)) (by decide)
    refine Equiv.ext fun m => ?_
    fin_cases m <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
  have hg0 : goodCount A1 = 0 := by
    unfold goodCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hg
    have hnz : offDiagProd A1 π ≠ 0 := by
      rw [hg.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
    exact hg.1 (hall π hnz)
  have hb0 : badCount A1 = 0 := by
    unfold badCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hb
    have hnz : offDiagProd A1 π ≠ 0 := by
      rw [hb.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
    exact hb.1 (hall π hnz)
  have hdet := main_theorem_signed_det A1 ecoliJ1_unit
  rw [hg0, hb0] at hdet
  norm_num at hdet
  exact ⟨hg0, hb0, hdet⟩

private lemma ecoliJ2_analysis :
    goodCount (reshuffledMinor ecoliStoichInt ecoliJ2) = 0 ∧
    badCount (reshuffledMinor ecoliStoichInt ecoliJ2) = 2 ∧
    (reshuffledMinor ecoliStoichInt ecoliJ2).det = -1 := by
  classical
  set A2 := reshuffledMinor ecoliStoichInt ecoliJ2
  have hc1_cyc : ecoliC1.IsCycle := by
    refine ⟨2, by decide, fun y hy => ?_⟩
    fin_cases y
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact absurd rfl hy
    · exact absurd rfl hy
    · exact ⟨2, by decide⟩
    · exact absurd rfl hy
  have hc2_cyc : ecoliC2.IsCycle := by
    refine ⟨2, by decide, fun y hy => ?_⟩
    fin_cases y
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨0, by decide⟩
    · exact absurd rfl hy
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact absurd rfl hy
  have hc1_nc : numCycles ecoliC1 = 1 := by
    simp [numCycles, hc1_cyc.cycleFactorsFinset_eq_singleton]
  have hc2_nc : numCycles ecoliC2 = 1 := by
    simp [numCycles, hc2_cyc.cycleFactorsFinset_eq_singleton]
  have hc1_bad : isBadCompletion A2 ecoliC1 := by
    refine ⟨hc1_cyc.ne_one, ?_⟩
    rw [hc1_nc, offDiagProd]
    have hsup : ecoliC1.support = {0, 1, 2, 3, 6} := by ext x; fin_cases x <;> decide
    rw [hsup]; decide
  have hc2_bad : isBadCompletion A2 ecoliC2 := by
    refine ⟨hc2_cyc.ne_one, ?_⟩
    rw [hc2_nc, offDiagProd]
    have hsup : ecoliC2.support = {0, 1, 2, 4, 5, 6} := by ext x; fin_cases x <;> decide
    rw [hsup]; decide
  have hc12 : ecoliC1 ≠ ecoliC2 := by
    intro h; have := Equiv.congr_fun h 2; revert this; decide
  have hall : ∀ π : Equiv.Perm (Fin 8), offDiagProd A2 π ≠ 0 →
      π = 1 ∨ π = ecoliC1 ∨ π = ecoliC2 := by
    intro π hne
    have h7 : π 7 = 7 := by
      rcases fin8_perm_support_entry hne 7 with h | h
      · exact h
      · rcases ecoliJ2_nz_cases (π 7) 7 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩
        all_goals first | exact hi | exact absurd h' (by decide)
    have h2_opts : π 2 = 2 ∨ π 2 = 3 ∨ π 2 = 4 := by
      rcases fin8_perm_support_entry hne 2 with h | h
      · exact Or.inl h
      · rcases ecoliJ2_nz_cases (π 2) 2 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
        all_goals first | exact hi | exact absurd h' (by decide)
    have h0_opts : π 0 = 0 ∨ π 0 = 1 := by
      rcases fin8_perm_support_entry hne 0 with h | h
      · exact Or.inl h
      · have h0o : π 0 = 0 ∨ π 0 = 1 ∨ π 0 = 7 := by
          rcases ecoliJ2_nz_cases (π 0) 0 h with ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
          all_goals first | exact hi | exact absurd h' (by decide)
        rcases h0o with h00 | h01 | h07
        · exact Or.inl h00
        · exact Or.inr h01
        · exact absurd (π.injective (h07.trans h7.symm)) (by decide)
    have h1_opts : π 1 = 1 ∨ π 1 = 2 := by
      rcases fin8_perm_support_entry hne 1 with h | h
      · exact Or.inl h
      · rcases ecoliJ2_nz_cases (π 1) 1 h with ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
        all_goals first | exact hi | exact absurd h' (by decide)
    have h3_opts : π 3 = 3 ∨ π 3 = 6 := by
      rcases fin8_perm_support_entry hne 3 with h | h
      · exact Or.inl h
      · have h3o : π 3 = 3 ∨ π 3 = 6 ∨ π 3 = 7 := by
          rcases ecoliJ2_nz_cases (π 3) 3 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
          all_goals first | exact hi | exact absurd h' (by decide)
        rcases h3o with h33 | h36 | h37
        · exact Or.inl h33
        · exact Or.inr h36
        · exact absurd (π.injective (h37.trans h7.symm)) (by decide)
    have h4_opts : π 4 = 4 ∨ π 4 = 5 := by
      rcases fin8_perm_support_entry hne 4 with h | h
      · exact Or.inl h
      · rcases ecoliJ2_nz_cases (π 4) 4 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
        all_goals first | exact hi | exact absurd h' (by decide)
    have h5_opts : π 5 = 5 ∨ π 5 = 6 := by
      rcases fin8_perm_support_entry hne 5 with h | h
      · exact Or.inl h
      · rcases ecoliJ2_nz_cases (π 5) 5 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩ | ⟨h', _⟩
        all_goals first | exact hi | exact absurd h' (by decide)
    have h6_opts : π 6 = 6 ∨ π 6 = 0 := by
      rcases fin8_perm_support_entry hne 6 with h | h
      · exact Or.inl h
      · rcases ecoliJ2_nz_cases (π 6) 6 h with ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨_, hi⟩ | ⟨h', _⟩
        all_goals first | exact hi | exact absurd h' (by decide)
    rcases h2_opts with h22 | h23 | h24
    · have h1 : π 1 = 1 := h1_opts.resolve_right fun h => absurd (π.injective (h.trans h22.symm)) (by decide)
      have h0 : π 0 = 0 := h0_opts.resolve_right fun h => absurd (π.injective (h.trans h1.symm)) (by decide)
      have h6 : π 6 = 6 := h6_opts.resolve_right fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
      have h3 : π 3 = 3 := h3_opts.resolve_right fun h => absurd (π.injective (h.trans h6.symm)) (by decide)
      have h5 : π 5 = 5 := h5_opts.resolve_right fun h => absurd (π.injective (h.trans h6.symm)) (by decide)
      have h4 : π 4 = 4 := h4_opts.resolve_right fun h => absurd (π.injective (h.trans h5.symm)) (by decide)
      left; refine Equiv.ext fun m => ?_
      fin_cases m <;> first | exact h0 | exact h1 | exact h22 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
    · have h3 : π 3 = 6 := h3_opts.resolve_left fun h => absurd (π.injective (h.trans h23.symm)) (by decide)
      have h6 : π 6 = 0 := h6_opts.resolve_left fun h => absurd (π.injective (h.trans h3.symm)) (by decide)
      have h0 : π 0 = 1 := h0_opts.resolve_left fun h => absurd (π.injective (h.trans h6.symm)) (by decide)
      have h1 : π 1 = 2 := h1_opts.resolve_left fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
      have h5 : π 5 = 5 := h5_opts.resolve_right fun h => absurd (π.injective (h.trans h3.symm)) (by decide)
      have h4 : π 4 = 4 := h4_opts.resolve_right fun h => absurd (π.injective (h.trans h5.symm)) (by decide)
      right; left; refine Equiv.ext fun m => ?_
      fin_cases m <;> first | exact h0 | exact h1 | exact h23 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
    · have h4 : π 4 = 5 := h4_opts.resolve_left fun h => absurd (π.injective (h.trans h24.symm)) (by decide)
      have h5 : π 5 = 6 := h5_opts.resolve_left fun h => absurd (π.injective (h.trans h4.symm)) (by decide)
      have h6 : π 6 = 0 := h6_opts.resolve_left fun h => absurd (π.injective (h.trans h5.symm)) (by decide)
      have h0 : π 0 = 1 := h0_opts.resolve_left fun h => absurd (π.injective (h.trans h6.symm)) (by decide)
      have h1 : π 1 = 2 := h1_opts.resolve_left fun h => absurd (π.injective (h.trans h0.symm)) (by decide)
      have h3 : π 3 = 3 := h3_opts.resolve_right fun h => absurd (π.injective (h.trans h5.symm)) (by decide)
      right; right; refine Equiv.ext fun m => ?_
      fin_cases m <;> first | exact h0 | exact h1 | exact h24 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
  have hg0 : goodCount A2 = 0 := by
    unfold goodCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro π _ hg
    have hnz : offDiagProd A2 π ≠ 0 := by
      rw [hg.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
    rcases hall π hnz with rfl | rfl | rfl
    · exact hg.1 rfl
    · exact not_good_and_bad ⟨hg, hc1_bad⟩
    · exact not_good_and_bad ⟨hg, hc2_bad⟩
  have hb2 : badCount A2 = 2 := by
    unfold badCount
    have hset : (Finset.univ.filter (isBadCompletion A2)) = {ecoliC1, ecoliC2} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hb
        have hnz : offDiagProd A2 π ≠ 0 := by
          rw [hb.2]; rcases neg_one_pow_eq_or (R := ℤ) (numCycles π) with h | h <;> omega
        rcases hall π hnz with rfl | h | h
        · exact absurd rfl hb.1
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact hc1_bad
        · exact hc2_bad
    rw [hset, Finset.card_pair hc12]
  have hdet := main_theorem_signed_det A2 ecoliJ2_unit
  rw [hg0, hb2] at hdet
  norm_num at hdet
  exact ⟨hg0, hb2, hdet⟩

/-! ## Proof 5: E. coli TCA-Glyoxylate Switch & Block-Diagonal Decoupling -/

theorem solution_ecoli_tca_glyoxylate_switch :
    StatementEColiTCAGlyoxylateSwitch := by
  have hJ1 := ecoliJ1_analysis
  have hJ2 := ecoliJ2_analysis
  refine ⟨ecoli_childSelection_iff, by decide, hJ1, hJ2, ?_, ?_⟩
  · intro R hR
    rw [cauchyBinet_childSelection ecoliStoich R hR]
    have hne12 : ecoliJ1 ≠ ecoliJ2 := by
      intro h; have := congrFun h 2; revert this; decide
    have hset : childSelectionSet ecoliStoich = {ecoliJ1, ecoliJ2} := by
      classical
      unfold childSelectionSet
      ext J
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ecoli_childSelection_iff J
    rw [hset, Finset.sum_pair hne12]
    have hdet1_real : (reshuffledMinor ecoliStoich ecoliJ1).det = 1 := by
      have hmap : reshuffledMinor ecoliStoich ecoliJ1 =
          (Int.castRingHom ℝ).mapMatrix (reshuffledMinor ecoliStoichInt ecoliJ1) := by
        ext i j; rfl
      rw [hmap, ← RingHom.map_det, hJ1.2.2]
      norm_num
    have hdet2_real : (reshuffledMinor ecoliStoich ecoliJ2).det = -1 := by
      have hmap : reshuffledMinor ecoliStoich ecoliJ2 =
          (Int.castRingHom ℝ).mapMatrix (reshuffledMinor ecoliStoichInt ecoliJ2) := by
        ext i j; rfl
      rw [hmap, ← RingHom.map_det, hJ2.2.2]
      norm_num
    rw [hdet1_real, hdet2_real]
    simp only [Fin.prod_univ_eight, ecoliJ1, ecoliJ2]
    change (1 : ℝ) * (R ⟨0, by decide⟩ ⟨0, by decide⟩ * R ⟨1, by decide⟩ ⟨1, by decide⟩ *
        R ⟨2, by decide⟩ ⟨2, by decide⟩ * R ⟨4, by decide⟩ ⟨3, by decide⟩ *
        R ⟨5, by decide⟩ ⟨4, by decide⟩ * R ⟨6, by decide⟩ ⟨5, by decide⟩ *
        R ⟨7, by decide⟩ ⟨6, by decide⟩ * R ⟨8, by decide⟩ ⟨7, by decide⟩) +
      (-1 : ℝ) * (R ⟨0, by decide⟩ ⟨0, by decide⟩ * R ⟨1, by decide⟩ ⟨1, by decide⟩ *
        R ⟨3, by decide⟩ ⟨2, by decide⟩ * R ⟨4, by decide⟩ ⟨3, by decide⟩ *
        R ⟨5, by decide⟩ ⟨4, by decide⟩ * R ⟨6, by decide⟩ ⟨5, by decide⟩ *
        R ⟨7, by decide⟩ ⟨6, by decide⟩ * R ⟨8, by decide⟩ ⟨7, by decide⟩) = _
    ring
  · intro M1 M2 A B
    rw [Matrix.det_fromBlocks_zero₁₂, pow_add]
    ring

end BioProblems.MetabolicNetworkChildSelection
