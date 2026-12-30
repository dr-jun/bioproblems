import BioProblems.Statements.StochasticCRNIdentifiability

/-!
# Proofs for Identifiability of Stochastically Modelled Reaction Networks

Complete machine-checked Lean 4 proofs for German Enciso, Radek Erban, and Jinsu Kim
(2021), *European Journal of Applied Mathematics* 32(5):865-887, arXiv:2006.02272.
-/

namespace BioProblems.StochasticCRNIdentifiability

/-! ### Helper lemmas for falling factorials, simplex membership, and `finsetMax0` -/

private lemma mem_simplexFinset_iff {d N : ℕ} {x : Fin d → ℕ} :
    x ∈ simplexFinset d N ↔ l1Norm x ≤ N := by
  unfold simplexFinset
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun i => Finset.mem_range.mpr ?_, h⟩
    have hi : x i ≤ l1Norm x := by
      unfold l1Norm
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

private lemma multiFallingFact_nonneg {d : ℕ} (x y : Fin d → ℕ) :
    0 ≤ multiFallingFact x y := by
  unfold multiFallingFact
  exact Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)

private lemma multiFallingFact_self_pos {d : ℕ} (y : Fin d → ℕ) :
    0 < multiFallingFact y y := by
  unfold multiFallingFact
  apply Finset.prod_pos
  intro i _
  rw [Nat.descFactorial_self]
  exact Nat.cast_pos.mpr (Nat.factorial_pos (y i))

private lemma multiFallingFact_eq_zero_of_lt {d : ℕ} {x y : Fin d → ℕ}
    {i : Fin d} (h : x i < y i) :
    multiFallingFact x y = 0 := by
  unfold multiFallingFact
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  simp

private lemma multiFallingFact_pos_iff {d : ℕ} (x y : Fin d → ℕ) :
    0 < multiFallingFact x y ↔ ∀ i : Fin d, y i ≤ x i := by
  constructor
  · intro hpos i
    by_contra hlt
    push Not at hlt
    have hz := multiFallingFact_eq_zero_of_lt hlt
    linarith
  · intro hle
    unfold multiFallingFact
    apply Finset.prod_pos
    intro i _
    have hne : Nat.descFactorial (x i) (y i) ≠ 0 := by
      intro hz
      have hlt := Nat.descFactorial_eq_zero_iff_lt.mp hz
      exact Nat.not_lt.mpr (hle i) hlt
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)

private lemma l1Norm_lt_of_le_ne {d : ℕ} {w y : Fin d → ℕ}
    (hle : ∀ i : Fin d, w i ≤ y i) (hne : w ≠ y) :
    l1Norm w < l1Norm y := by
  have hex : ∃ i : Fin d, w i < y i := by
    by_contra h
    push Not at h
    apply hne
    ext i
    exact le_antisymm (hle i) (h i)
  obtain ⟨i, hi⟩ := hex
  unfold l1Norm
  exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩

private lemma lexLt_of_le_ne {d : ℕ} {w y : Fin d → ℕ}
    (hle : ∀ i : Fin d, w i ≤ y i) (hne : w ≠ y) :
    lexLt w y := by
  let S : Finset (Fin d) := Finset.univ.filter (fun i => w i ≠ y i)
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext i
    by_contra hi
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h] at hmem
    exact Finset.notMem_empty i hmem
  let k := S.min' hS
  have hk_mem : k ∈ S := Finset.min'_mem S hS
  have hk_ne : w k ≠ y k := (Finset.mem_filter.mp hk_mem).2
  refine ⟨k, Nat.lt_of_le_of_ne (hle k) hk_ne, ?_⟩
  intro i hik
  by_contra hi_ne
  have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ne⟩
  have hk_le : k ≤ i := Finset.min'_le S i hi_mem
  exact not_lt.mpr hk_le hik

private lemma massActionRate_restrict {d N₁ N₂ : ℕ} (hN : N₂ ≤ N₁)
    (c : (Fin d → ℕ) → ℝ) {x : Fin d → ℕ} (hx : l1Norm x ≤ N₂) :
    massActionRate N₁ c x = massActionRate N₂ c x := by
  unfold massActionRate
  symm
  apply Finset.sum_subset
  · intro y hy
    exact mem_simplexFinset_iff.mpr (le_trans (mem_simplexFinset_iff.mp hy) hN)
  · intro y hy hy2
    have hgt : N₂ < l1Norm y := by
      have hnot := mt mem_simplexFinset_iff.mpr hy2
      omega
    have hex : ∃ i : Fin d, x i < y i := by
      by_contra h
      push Not at h
      have hsum : l1Norm y ≤ l1Norm x := Finset.sum_le_sum (fun i _ => h i)
      omega
    obtain ⟨i, hi⟩ := hex
    rw [multiFallingFact_eq_zero_of_lt hi, mul_zero]

private lemma simplex_uniqueness_aux {d N : ℕ} {c₁ c₂ : (Fin d → ℕ) → ℝ}
    (heq : ∀ x ∈ simplexFinset d N, massActionRate N c₁ x = massActionRate N c₂ x) :
    ∀ m : ℕ, ∀ y ∈ simplexFinset d N, l1Norm y = m → c₁ y = c₂ y := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro y hy hm
    have hrate := heq y hy
    unfold massActionRate at hrate
    have hsplit : ∀ c : (Fin d → ℕ) → ℝ,
        ∑ w ∈ simplexFinset d N, c w * multiFallingFact y w =
          c y * multiFallingFact y y +
          ∑ w ∈ (simplexFinset d N).erase y, c w * multiFallingFact y w := by
      intro c
      rw [← Finset.add_sum_erase _ _ hy]
    rw [hsplit c₁, hsplit c₂] at hrate
    have hsum_eq :
        ∑ w ∈ (simplexFinset d N).erase y, c₁ w * multiFallingFact y w =
        ∑ w ∈ (simplexFinset d N).erase y, c₂ w * multiFallingFact y w := by
      apply Finset.sum_congr rfl
      intro w hw
      have hw_ne : w ≠ y := (Finset.mem_erase.mp hw).1
      have hw_mem : w ∈ simplexFinset d N := (Finset.mem_erase.mp hw).2
      by_cases hle : ∀ i : Fin d, w i ≤ y i
      · have hlt : l1Norm w < m := by
          rw [← hm]
          exact l1Norm_lt_of_le_ne hle hw_ne
        rw [ih (l1Norm w) hlt w hw_mem rfl]
      · push Not at hle
        obtain ⟨i, hi⟩ := hle
        rw [multiFallingFact_eq_zero_of_lt hi, mul_zero, mul_zero]
    have hterm : c₁ y * multiFallingFact y y = c₂ y * multiFallingFact y y := by
      linarith
    exact mul_right_cancel₀ (ne_of_gt (multiFallingFact_self_pos y)) hterm

private lemma inferCoeff_unfold {d : ℕ} (lamStar : (Fin d → ℕ) → ℝ) (y : Fin d → ℕ) :
    inferCoeff lamStar y =
      (lamStar y - ∑ w ∈ lowerSimplex y, inferCoeff lamStar w * multiFallingFact y w) /
        multiFallingFact y y := by
  rw [inferCoeff]
  congr 2
  exact Finset.sum_attach (lowerSimplex y) (fun w => inferCoeff lamStar w * multiFallingFact y w)

private lemma sum_lowerSimplex_eq_lex {d N : ℕ} (f : (Fin d → ℕ) → ℝ)
    {y : Fin d → ℕ} (hy : y ∈ simplexFinset d N) :
    ∑ w ∈ lowerSimplex y, f w * multiFallingFact y w =
      ∑ w ∈ (simplexFinset d N).filter (fun w => lexLt w y), f w * multiFallingFact y w := by
  have hsubA : lowerSimplex y ⊆ simplexFinset d N := by
    intro w hw
    have hw_lt : l1Norm w < l1Norm y := (Finset.mem_filter.mp hw).2
    have hyN : l1Norm y ≤ N := mem_simplexFinset_iff.mp hy
    exact mem_simplexFinset_iff.mpr (by omega)
  have hsubB : (simplexFinset d N).filter (fun w => lexLt w y) ⊆ simplexFinset d N :=
    Finset.filter_subset _ _
  have hA : ∑ w ∈ lowerSimplex y, f w * multiFallingFact y w =
      ∑ w ∈ simplexFinset d N, if w ∈ lowerSimplex y then f w * multiFallingFact y w else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsubA]
  have hB : ∑ w ∈ (simplexFinset d N).filter (fun w => lexLt w y), f w * multiFallingFact y w =
      ∑ w ∈ simplexFinset d N,
        if w ∈ (simplexFinset d N).filter (fun w => lexLt w y)
        then f w * multiFallingFact y w else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsubB]
  rw [hA, hB]
  apply Finset.sum_congr rfl
  intro w hw
  by_cases hle : ∀ i : Fin d, w i ≤ y i
  · by_cases hwy : w = y
    · subst hwy
      have h1 : w ∉ lowerSimplex w := by
        intro h; exact Nat.lt_irrefl _ (Finset.mem_filter.mp h).2
      have h2 : w ∉ (simplexFinset d N).filter (fun u => lexLt u w) := by
        intro h
        obtain ⟨k, hk, _⟩ := (Finset.mem_filter.mp h).2
        exact Nat.lt_irrefl _ hk
      rw [if_neg h1, if_neg h2]
    · have hlt : l1Norm w < l1Norm y := l1Norm_lt_of_le_ne hle hwy
      have h1 : w ∈ lowerSimplex y :=
        Finset.mem_filter.mpr ⟨mem_simplexFinset_iff.mpr (le_of_lt hlt), hlt⟩
      have h2 : w ∈ (simplexFinset d N).filter (fun u => lexLt u y) :=
        Finset.mem_filter.mpr ⟨hw, lexLt_of_le_ne hle hwy⟩
      rw [if_pos h1, if_pos h2]
  · push Not at hle
    obtain ⟨i, hi⟩ := hle
    rw [multiFallingFact_eq_zero_of_lt hi, mul_zero]
    split_ifs <;> rfl

private lemma inferCoeff_reproduces {d N : ℕ} (lamStar : (Fin d → ℕ) → ℝ)
    {x : Fin d → ℕ} (hx : x ∈ simplexFinset d N) :
    massActionRate N (inferCoeff lamStar) x = lamStar x := by
  unfold massActionRate
  rw [← Finset.add_sum_erase _ _ hx]
  have herase :
      ∑ w ∈ (simplexFinset d N).erase x, inferCoeff lamStar w * multiFallingFact x w =
      ∑ w ∈ lowerSimplex x, inferCoeff lamStar w * multiFallingFact x w := by
    symm
    apply Finset.sum_subset
    · intro w hw
      have hlt : l1Norm w < l1Norm x := (Finset.mem_filter.mp hw).2
      have hxN : l1Norm x ≤ N := mem_simplexFinset_iff.mp hx
      refine Finset.mem_erase.mpr ⟨?_, mem_simplexFinset_iff.mpr (by omega)⟩
      intro heq; subst heq; exact Nat.lt_irrefl _ hlt
    · intro w hw hw_not
      have hw_ne : w ≠ x := (Finset.mem_erase.mp hw).1
      by_cases hle : ∀ i : Fin d, w i ≤ x i
      · exfalso
        have hlt : l1Norm w < l1Norm x := l1Norm_lt_of_le_ne hle hw_ne
        exact hw_not (Finset.mem_filter.mpr ⟨mem_simplexFinset_iff.mpr (le_of_lt hlt), hlt⟩)
      · push Not at hle
        obtain ⟨i, hi⟩ := hle
        rw [multiFallingFact_eq_zero_of_lt hi, mul_zero]
  rw [herase, inferCoeff_unfold]
  have hpos : multiFallingFact x x ≠ 0 := ne_of_gt (multiFallingFact_self_pos x)
  field_simp [hpos]
  ring

private lemma l1Norm_le_vOrder {d : ℕ} {v : Fin d → ℕ} (hv : ∀ i : Fin d, 0 < v i)
    (x : Fin d → ℕ) : l1Norm x ≤ vOrder v x := by
  unfold l1Norm vOrder
  apply Finset.sum_le_sum
  intro i _
  have h1 : 1 ≤ v i := hv i
  calc x i = 1 * x i := (one_mul _).symm
    _ ≤ v i * x i := Nat.mul_le_mul_right (x i) h1

private lemma finsetMax0_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ finsetMax0 s f := by
  unfold finsetMax0
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

private lemma le_finsetMax0 {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ s) :
    f a ≤ finsetMax0 s f := by
  unfold finsetMax0
  have hne : s.Nonempty := ⟨a, ha⟩
  rw [dif_pos hne]
  exact le_trans (Finset.le_sup' f ha) (le_max_right _ _)

private lemma finsetMax0_le_iff {α : Type*} {s : Finset α} {f : α → ℝ} {B : ℝ} :
    finsetMax0 s f ≤ B ↔ 0 ≤ B ∧ ∀ a ∈ s, f a ≤ B := by
  unfold finsetMax0
  split_ifs with hne
  · rw [max_le_iff, Finset.sup'_le_iff]
  · constructor
    · intro hB
      refine ⟨hB, fun a ha => False.elim (hne ⟨a, ha⟩)⟩
    · exact fun h => h.1

private lemma finsetMax0_lt_iff {α : Type*} {s : Finset α} {f : α → ℝ} {B : ℝ} (hB : 0 < B) :
    finsetMax0 s f < B ↔ ∀ a ∈ s, f a < B := by
  unfold finsetMax0
  split_ifs with hne
  · rw [max_lt_iff, Finset.sup'_lt_iff]
    exact ⟨fun h => h.2, fun h => ⟨hB, h⟩⟩
  · constructor
    · intro _ a ha; exact False.elim (hne ⟨a, ha⟩)
    · intro _; exact hB

private lemma correctedIntensityDist_eq_union {d : ℕ} (U : Finset (Fin d → ℕ))
    (Z₁ Z₂ : Finset (Fin d → ℤ))
    (lam₁ lam₂ : (Fin d → ℤ) → (Fin d → ℕ) → ℝ) :
    correctedIntensityDist U Z₁ Z₂ lam₁ lam₂ =
      finsetMax0 U (fun x => finsetMax0 (Z₁ ∪ Z₂) fun z =>
        |(if z ∈ Z₁ then lam₁ z x else 0) - (if z ∈ Z₂ then lam₂ z x else 0)|) := by
  unfold correctedIntensityDist
  apply le_antisymm
  · rw [finsetMax0_le_iff]
    refine ⟨finsetMax0_nonneg _ _, fun x hx => ?_⟩
    refine le_trans ?_ (le_finsetMax0 (f := fun x => finsetMax0 (Z₁ ∪ Z₂) fun z =>
        |(if z ∈ Z₁ then lam₁ z x else 0) - (if z ∈ Z₂ then lam₂ z x else 0)|) hx)
    rw [max_le_iff, max_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [finsetMax0_le_iff]
      refine ⟨finsetMax0_nonneg _ _, fun z hz => ?_⟩
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      have hmem : z ∈ Z₁ ∪ Z₂ := Finset.mem_union_left Z₂ hz1
      have hle := le_finsetMax0 (s := Z₁ ∪ Z₂)
        (f := fun z => |(if z ∈ Z₁ then lam₁ z x else 0) - (if z ∈ Z₂ then lam₂ z x else 0)|)
        hmem
      simpa [hz1, hz2] using hle
    · rw [finsetMax0_le_iff]
      refine ⟨finsetMax0_nonneg _ _, fun z hz => ?_⟩
      obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
      have hmem : z ∈ Z₁ ∪ Z₂ := Finset.mem_union_left Z₂ hz1
      have hle := le_finsetMax0 (s := Z₁ ∪ Z₂)
        (f := fun z => |(if z ∈ Z₁ then lam₁ z x else 0) - (if z ∈ Z₂ then lam₂ z x else 0)|)
        hmem
      simpa [hz1, hz2] using hle
    · rw [finsetMax0_le_iff]
      refine ⟨finsetMax0_nonneg _ _, fun z hz => ?_⟩
      obtain ⟨hz2, hz1⟩ := Finset.mem_sdiff.mp hz
      have hmem : z ∈ Z₁ ∪ Z₂ := Finset.mem_union_right Z₁ hz2
      have hle := le_finsetMax0 (s := Z₁ ∪ Z₂)
        (f := fun z => |(if z ∈ Z₁ then lam₁ z x else 0) - (if z ∈ Z₂ then lam₂ z x else 0)|)
        hmem
      simpa [hz1, hz2] using hle
  · rw [finsetMax0_le_iff]
    refine ⟨finsetMax0_nonneg _ _, fun x hx => ?_⟩
    refine le_trans ?_ (le_finsetMax0 (f := fun x =>
      max (finsetMax0 (Z₁ ∩ Z₂) fun z => |lam₁ z x - lam₂ z x|)
        (max (finsetMax0 (Z₁ \ Z₂) fun z => |lam₁ z x|)
             (finsetMax0 (Z₂ \ Z₁) fun z => |lam₂ z x|))) hx)
    rw [finsetMax0_le_iff]
    refine ⟨le_trans (finsetMax0_nonneg _ _) (le_max_left _ _), fun z hz => ?_⟩
    by_cases hz1 : z ∈ Z₁
    · by_cases hz2 : z ∈ Z₂
      · simp only [hz1, hz2, ↓reduceIte]
        exact le_trans (le_finsetMax0 (f := fun z => |lam₁ z x - lam₂ z x|)
            (Finset.mem_inter.mpr ⟨hz1, hz2⟩)) (le_max_left _ _)
      · simp only [hz1, hz2, ↓reduceIte, sub_zero]
        exact le_trans (le_finsetMax0 (f := fun z => |lam₁ z x|)
            (Finset.mem_sdiff.mpr ⟨hz1, hz2⟩))
          (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hz2 : z ∈ Z₂ := (Finset.mem_union.mp hz).resolve_left hz1
      simp only [hz1, hz2, ↓reduceIte, zero_sub, abs_neg]
      exact le_trans (le_finsetMax0 (f := fun z => |lam₂ z x|)
          (Finset.mem_sdiff.mpr ⟨hz2, hz1⟩))
        (le_trans (le_max_right _ _) (le_max_right _ _))

/-! ### Main Solution Theorems -/

theorem solution_stochastic_vs_deterministic_burst_identifiability :
    StatementStochasticVsDeterministicBurstIdentifiability := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · unfold burstMean; norm_num
    · intro t
      change HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (1 - (1 - Real.exp (-t))) t
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id t).neg.exp
      have h2 : HasDerivAt (fun s : ℝ => 1 - Real.exp (-s)) (0 - Real.exp (-t) * (-1)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub h1
      rw [show 1 - (1 - Real.exp (-t)) = 0 - Real.exp (-t) * (-1) by ring]
      exact h2
  · intro m _
    refine ⟨?_, ?_⟩
    · unfold burstVariance; norm_num; ring
    · intro t
      change HasDerivAt
        (fun s : ℝ => ((m : ℝ) + 1) / 2 - Real.exp (-s) - ((m : ℝ) - 1) / 2 * Real.exp (-2 * s))
        (-2 * (((m : ℝ) + 1) / 2 - Real.exp (-t) - ((m : ℝ) - 1) / 2 * Real.exp (-2 * t)) +
          (1 - Real.exp (-t)) + (m : ℝ)) t
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (hasDerivAt_id t).neg.exp
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2 * 1)) t :=
        ((hasDerivAt_id t).const_mul (-2)).exp
      have h3 : HasDerivAt
          (fun s : ℝ => ((m : ℝ) + 1) / 2 - Real.exp (-s) - ((m : ℝ) - 1) / 2 * Real.exp (-2 * s))
          (0 - Real.exp (-t) * (-1) - ((m : ℝ) - 1) / 2 * (Real.exp (-2 * t) * (-2 * 1))) t :=
        ((hasDerivAt_const t (((m : ℝ) + 1) / 2)).sub h1).sub
          (h2.const_mul (((m : ℝ) - 1) / 2))
      rw [show -2 * (((m : ℝ) + 1) / 2 - Real.exp (-t) - ((m : ℝ) - 1) / 2 * Real.exp (-2 * t)) +
            (1 - Real.exp (-t)) + (m : ℝ) =
            0 - Real.exp (-t) * (-1) - ((m : ℝ) - 1) / 2 * (Real.exp (-2 * t) * (-2 * 1)) by ring]
      exact h3
  · intro t
    unfold burstVariance burstMean
    refine ⟨by norm_num, by norm_num; ring⟩
  · intro m₁ m₂ t ht
    constructor
    · intro heq
      unfold burstVariance at heq
      have hexp : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hpos : 0 < 1 - Real.exp (-2 * t) := by linarith
      have hdiff : ((m₁ : ℝ) - (m₂ : ℝ)) * (1 - Real.exp (-2 * t)) = 0 := by linarith
      have hcast : (m₁ : ℝ) = (m₂ : ℝ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hpos))
      exact Nat.cast_injective hcast
    · intro h; rw [h]
  · intro x1 x2 N hN
    unfold isomBimolRateFwd isomBimolRateRev
    constructor <;> (rw [← hN]; ring)
  · intro N
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold isomMean; norm_num
    · unfold isomVariance; norm_num
    · intro t
      change HasDerivAt (fun s : ℝ => N / 2 * (1 + Real.exp (-2 * s)))
        (N - 2 * (N / 2 * (1 + Real.exp (-2 * t)))) t
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2 * 1)) t :=
        ((hasDerivAt_id t).const_mul (-2)).exp
      have h2 : HasDerivAt (fun s : ℝ => N / 2 * (1 + Real.exp (-2 * s)))
          (N / 2 * (0 + Real.exp (-2 * t) * (-2 * 1))) t :=
        ((hasDerivAt_const t (1 : ℝ)).add h1).const_mul (N / 2)
      rw [show N - 2 * (N / 2 * (1 + Real.exp (-2 * t))) =
            N / 2 * (0 + Real.exp (-2 * t) * (-2 * 1)) by ring]
      exact h2
    · intro t
      change HasDerivAt (fun s : ℝ => N / 4 * (1 - Real.exp (-4 * s)))
        (-4 * (N / 4 * (1 - Real.exp (-4 * t))) + N) t
      have h1 : HasDerivAt (fun s : ℝ => Real.exp (-4 * s)) (Real.exp (-4 * t) * (-4 * 1)) t :=
        ((hasDerivAt_id t).const_mul (-4)).exp
      have h2 : HasDerivAt (fun s : ℝ => N / 4 * (1 - Real.exp (-4 * s)))
          (N / 4 * (0 - Real.exp (-4 * t) * (-4 * 1))) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub h1).const_mul (N / 4)
      rw [show -4 * (N / 4 * (1 - Real.exp (-4 * t))) + N =
            N / 4 * (0 - Real.exp (-4 * t) * (-4 * 1)) by ring]
      exact h2

theorem solution_simplex_inference_and_identifiability :
    StatementSimplexInferenceAndIdentifiability := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d x y
    refine ⟨multiFallingFact_pos_iff x y, multiFallingFact_self_pos y, ?_⟩
    intro hlex
    obtain ⟨k, hk, _⟩ := hlex
    exact ⟨⟨k, hk⟩, multiFallingFact_eq_zero_of_lt hk⟩
  · intro d N c₁ c₂ heq y hy
    exact simplex_uniqueness_aux heq (l1Norm y) y hy rfl
  · intro d N lamStar
    refine ⟨fun x hx => inferCoeff_reproduces lamStar hx, fun y hy => ?_⟩
    rw [inferCoeff_unfold, sum_lowerSimplex_eq_lex _ hy]
  · intro d N₁ N₂ c₁ c₂ hlt heq y hy
    apply simplex_uniqueness_aux (N := N₂) (c₁ := c₂) (c₂ := c₁) _ (l1Norm y) y hy rfl
    intro x hx
    rw [← heq x hx]
    exact massActionRate_restrict (le_of_lt hlt) c₁ (mem_simplexFinset_iff.mp hx)
  · intro d N N' S c c' hS hc hc' hcharged hrate y
    by_cases hle : N' ≤ N
    · have hEqAllN' : ∀ u ∈ simplexFinset d N', c' u = c u := fun u hu =>
        simplex_uniqueness_aux (N := N') (c₁ := c') (c₂ := c)
          (fun x hx => by
            have hxN : x ∈ simplexFinset d N :=
              mem_simplexFinset_iff.mpr (le_trans (mem_simplexFinset_iff.mp hx) hle)
            rw [hrate x (hS (mem_simplexFinset_iff.mp hxN)),
              massActionRate_restrict hle c (mem_simplexFinset_iff.mp hx)])
          (l1Norm u) u hu rfl
      have hZeroHigh : ∀ u ∈ simplexFinset d N, N' < l1Norm u → c u = 0 := by
        intro u hu hgt
        by_contra hne
        have hpos : 0 < c u := lt_of_le_of_ne (hc u hu) (Ne.symm hne)
        have huS : u ∈ S := hS (mem_simplexFinset_iff.mp hu)
        have hEqU := hrate u huS
        have hsub : simplexFinset d N' ⊆ simplexFinset d N := fun w hw =>
          mem_simplexFinset_iff.mpr (le_trans (mem_simplexFinset_iff.mp hw) hle)
        have hdiff : massActionRate N c u - massActionRate N' c' u =
            ∑ w ∈ simplexFinset d N \ simplexFinset d N', c w * multiFallingFact u w := by
          unfold massActionRate
          rw [← Finset.sum_sdiff hsub]
          have hsumN' : ∑ w ∈ simplexFinset d N', c w * multiFallingFact u w =
              ∑ w ∈ simplexFinset d N', c' w * multiFallingFact u w :=
            Finset.sum_congr rfl (fun w hw => by rw [hEqAllN' w hw])
          linarith
        have hu_sdiff : u ∈ simplexFinset d N \ simplexFinset d N' := by
          refine Finset.mem_sdiff.mpr ⟨hu, ?_⟩
          intro hu'
          have := mem_simplexFinset_iff.mp hu'
          omega
        have hpos_sum : 0 < ∑ w ∈ simplexFinset d N \ simplexFinset d N',
            c w * multiFallingFact u w := by
          have hterm_pos : 0 < c u * multiFallingFact u u :=
            mul_pos hpos (multiFallingFact_self_pos u)
          have hnonneg : ∀ w ∈ simplexFinset d N \ simplexFinset d N',
              0 ≤ c w * multiFallingFact u w := fun w hw =>
            mul_nonneg (hc w (Finset.mem_sdiff.mp hw).1) (multiFallingFact_nonneg u w)
          exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hu_sdiff)
        linarith
      by_cases hyN' : l1Norm y ≤ N'
      · have hyN : l1Norm y ≤ N := le_trans hyN' hle
        rw [if_pos hyN', if_pos hyN]
        exact hEqAllN' y (mem_simplexFinset_iff.mpr hyN')
      · by_cases hyN : l1Norm y ≤ N
        · rw [if_neg hyN', if_pos hyN]
          exact (hZeroHigh y (mem_simplexFinset_iff.mpr hyN) (by omega)).symm
        · rw [if_neg hyN', if_neg hyN]
    · have hlt : N < N' := by omega
      have hEqAllN : ∀ u ∈ simplexFinset d N, c' u = c u := fun u hu =>
        simplex_uniqueness_aux (N := N) (c₁ := c') (c₂ := c)
          (fun x hx => by
            rw [← massActionRate_restrict (le_of_lt hlt) c' (mem_simplexFinset_iff.mp hx),
              hrate x (hS (mem_simplexFinset_iff.mp hx))])
          (l1Norm u) u hu rfl
      have hZeroHigh : ∀ u ∈ simplexFinset d N', N < l1Norm u → c' u = 0 := by
        intro u hu hgt
        by_contra hne
        have hpos : 0 < c' u := lt_of_le_of_ne (hc' u hu) (Ne.symm hne)
        obtain ⟨w, hwS, hmf_pos⟩ := hcharged u hu hpos
        have hEqW := hrate w hwS
        have hsub : simplexFinset d N ⊆ simplexFinset d N' := fun v hv =>
          mem_simplexFinset_iff.mpr (le_trans (mem_simplexFinset_iff.mp hv) (le_of_lt hlt))
        have hdiff : massActionRate N' c' w - massActionRate N c w =
            ∑ v ∈ simplexFinset d N' \ simplexFinset d N, c' v * multiFallingFact w v := by
          unfold massActionRate
          rw [← Finset.sum_sdiff hsub]
          have hsumN : ∑ v ∈ simplexFinset d N, c' v * multiFallingFact w v =
              ∑ v ∈ simplexFinset d N, c v * multiFallingFact w v :=
            Finset.sum_congr rfl (fun v hv => by rw [hEqAllN v hv])
          linarith
        have hu_sdiff : u ∈ simplexFinset d N' \ simplexFinset d N := by
          refine Finset.mem_sdiff.mpr ⟨hu, ?_⟩
          intro huN
          have := mem_simplexFinset_iff.mp huN
          omega
        have hpos_sum : 0 < ∑ v ∈ simplexFinset d N' \ simplexFinset d N,
            c' v * multiFallingFact w v := by
          have hterm_pos : 0 < c' u * multiFallingFact w u := mul_pos hpos hmf_pos
          have hnonneg : ∀ v ∈ simplexFinset d N' \ simplexFinset d N,
              0 ≤ c' v * multiFallingFact w v := fun v hv =>
            mul_nonneg (hc' v (Finset.mem_sdiff.mp hv).1) (multiFallingFact_nonneg w v)
          exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum hnonneg hu_sdiff)
        linarith
      by_cases hyN : l1Norm y ≤ N
      · have hyN' : l1Norm y ≤ N' := le_trans hyN (le_of_lt hlt)
        rw [if_pos hyN', if_pos hyN]
        exact hEqAllN y (mem_simplexFinset_iff.mpr hyN)
      · by_cases hyN' : l1Norm y ≤ N'
        · rw [if_pos hyN', if_neg hyN]
          exact hZeroHigh y (mem_simplexFinset_iff.mpr hyN') (by omega)
        · rw [if_neg hyN', if_neg hyN]
  · intro y hy
    apply simplex_uniqueness_aux (N := 2) (c₁ := inferCoeff ex31Target) (c₂ := ex31Expected) _
      (l1Norm y) y hy rfl
    intro x hx
    rw [inferCoeff_reproduces ex31Target hx]
    have hS2 : simplexFinset 2 2 =
        {![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![2, 0]} := by
      ext u
      rw [mem_simplexFinset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton, l1Norm, Fin.sum_univ_two]
      constructor
      · intro h
        have hu0 : u 0 = 0 ∨ u 0 = 1 ∨ u 0 = 2 := by omega
        rcases hu0 with h0 | h0 | h0
        · have hu1 : u 1 = 0 ∨ u 1 = 1 ∨ u 1 = 2 := by omega
          rcases hu1 with h1 | h1 | h1
          · left; ext i; fin_cases i <;> simp [h0, h1]
          · right; left; ext i; fin_cases i <;> simp [h0, h1]
          · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
        · have hu1 : u 1 = 0 ∨ u 1 = 1 := by omega
          rcases hu1 with h1 | h1
          · right; right; right; left; ext i; fin_cases i <;> simp [h0, h1]
          · right; right; right; right; left; ext i; fin_cases i <;> simp [h0, h1]
        · have h1 : u 1 = 0 := by omega
          right; right; right; right; right; ext i; fin_cases i <;> simp [h0, h1]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
    unfold massActionRate
    rw [hS2] at hx ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ex31Target, ex31Expected, multiFallingFact, Fin.prod_univ_two,
        Nat.descFactorial, Finset.sum_insert, Finset.sum_singleton]

theorem solution_conservation_hyperplane_and_thm34_erratum :
    StatementConservationHyperplaneAndThm34Erratum := by
  refine ⟨?_, ?_, ?_⟩
  · intro d N v lam hv
    have hdisj : ∀ x x' : Fin d → ℕ,
        x ∈ hyperplaneSet v N → x' ∈ hyperplaneSet v N → x ≠ x' →
        multiFallingFact x' x = 0 := by
      intro x x' hx hx' hne
      have hex : ∃ k : Fin d, x' k < x k := by
        by_contra h
        push Not at h
        apply hne
        ext i
        by_contra hi
        have hlt : x i < x' i := Nat.lt_of_le_of_ne (h i) hi
        have hsum_lt : vOrder v x < vOrder v x' := by
          unfold vOrder
          apply Finset.sum_lt_sum
          · intro j _; exact Nat.mul_le_mul_left (v j) (h j)
          · exact ⟨i, Finset.mem_univ i, Nat.mul_lt_mul_of_pos_left hlt (hv i)⟩
        have hxN : vOrder v x = N := hx
        have hx'N : vOrder v x' = N := hx'
        omega
      obtain ⟨k, hk⟩ := hex
      exact multiFallingFact_eq_zero_of_lt hk
    refine ⟨hdisj, ?_⟩
    intro x hx
    unfold massActionRate
    have hx_mem : x ∈ simplexFinset d N := by
      rw [mem_simplexFinset_iff]
      have hxN : vOrder v x = N := hx
      rw [← hxN]
      exact l1Norm_le_vOrder hv x
    rw [Finset.sum_eq_single x]
    · unfold hyperplaneCoeff
      have hxN : vOrder v x = N := hx
      rw [if_pos hxN]
      have hpos : multiFallingFact x x ≠ 0 := ne_of_gt (multiFallingFact_self_pos x)
      field_simp [hpos]
    · intro y _ hyx
      unfold hyperplaneCoeff
      by_cases hyN : vOrder v y = N
      · rw [if_pos hyN, hdisj y x hyN hx hyx, mul_zero]
      · rw [if_neg hyN, zero_mul]
    · intro hnot; exact False.elim (hnot hx_mem)
  · refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold vOrder v23; simp [Fin.sum_univ_two]
    · unfold vOrder v23; simp [Fin.sum_univ_two]
    · intro x
      unfold hyperplaneSet vOrder v23
      simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      constructor
      · intro h
        have hx1 : x 1 = 1 := by omega
        have hx0 : x 0 = 2 := by omega
        ext i; fin_cases i <;> simp [hx0, hx1]
      · rintro rfl; norm_num
    · unfold multiFallingFact; simp [Fin.prod_univ_two, Nat.descFactorial]
    · unfold multiFallingFact; simp [Fin.prod_univ_two, Nat.descFactorial]
    · intro M c' hc' hch hzero y hy
      by_contra hne
      have hpos : 0 < c' y := lt_of_le_of_ne (hc' y hy) (Ne.symm hne)
      obtain ⟨x, hx, hmf⟩ := hch y hy hpos
      have hsum0 := hzero x hx
      unfold massActionRate at hsum0
      have hnonneg : ∀ w ∈ simplexFinset 2 M, 0 ≤ c' w * multiFallingFact x w := fun w hw =>
        mul_nonneg (hc' w hw) (multiFallingFact_nonneg x w)
      have hpos_sum : 0 < ∑ w ∈ simplexFinset 2 M, c' w * multiFallingFact x w :=
        lt_of_lt_of_le (mul_pos hpos hmf) (Finset.single_le_sum hnonneg hy)
      linarith
    · rintro ⟨u, hu⟩
      unfold vOrder v23 at hu
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hu
      omega
    · omega
  · intro d N N' v S c hv hNN' hS hc hc_ord ⟨x₀, hx₀S, y₀, hy₀, hcy₀, hmf₀⟩
    classical
    let c₁ : (Fin d → ℕ) → ℝ := fun y => if ∃ x ∈ S, 0 < multiFallingFact x y then c y else 0
    let c₂ : (Fin d → ℕ) → ℝ := fun y =>
      if y ∈ S then massActionRate N c y / multiFallingFact y y else 0
    have hdisj : ∀ x x' : Fin d → ℕ,
        x ∈ hyperplaneSet v N' → x' ∈ hyperplaneSet v N' → x ≠ x' →
        multiFallingFact x' x = 0 := by
      intro x x' hx hx' hne
      have hex : ∃ k : Fin d, x' k < x k := by
        by_contra h
        push Not at h
        apply hne
        ext i
        by_contra hi
        have hlt : x i < x' i := Nat.lt_of_le_of_ne (h i) hi
        have hsum_lt : vOrder v x < vOrder v x' := by
          unfold vOrder
          apply Finset.sum_lt_sum
          · intro j _; exact Nat.mul_le_mul_left (v j) (h j)
          · exact ⟨i, Finset.mem_univ i, Nat.mul_lt_mul_of_pos_left hlt (hv i)⟩
        have hxN : vOrder v x = N' := hx
        have hx'N : vOrder v x' = N' := hx'
        omega
      obtain ⟨k, hk⟩ := hex
      exact multiFallingFact_eq_zero_of_lt hk
    have hrate_pos_x0 : 0 < massActionRate N c x₀ := by
      unfold massActionRate
      have hnonneg : ∀ w ∈ simplexFinset d N, 0 ≤ c w * multiFallingFact x₀ w := fun w _ =>
        mul_nonneg (hc w) (multiFallingFact_nonneg x₀ w)
      exact lt_of_lt_of_le (mul_pos hcy₀ hmf₀) (Finset.single_le_sum hnonneg hy₀)
    have hrate_nonneg : ∀ x : Fin d → ℕ, 0 ≤ massActionRate N c x := fun x =>
      Finset.sum_nonneg (fun w _ => mul_nonneg (hc w) (multiFallingFact_nonneg x w))
    refine ⟨c₁, c₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro heq
      have hx0_eq := congrFun heq x₀
      have hx0_ord : vOrder v x₀ = N' := hS hx₀S
      have hc1_x0 : c₁ x₀ = 0 := by
        dsimp only [c₁]
        split_ifs
        · exact hc_ord x₀ (by omega)
        · rfl
      have hc2_x0 : 0 < c₂ x₀ := by
        dsimp only [c₂]
        rw [if_pos hx₀S]
        exact div_pos hrate_pos_x0 (multiFallingFact_self_pos x₀)
      linarith
    · intro y; dsimp only [c₁]; split_ifs <;> [exact hc y; exact le_rfl]
    · intro y; dsimp only [c₂]; split_ifs
      · exact div_nonneg (hrate_nonneg y) (le_of_lt (multiFallingFact_self_pos y))
      · exact le_rfl
    · intro y hy; dsimp only [c₁]; split_ifs <;> [exact hc_ord y hy; rfl]
    · intro y hy; dsimp only [c₂]
      rw [if_neg]
      intro hyS
      exact hy (hS hyS)
    · intro y _ hy
      dsimp only [c₁] at hy
      split_ifs at hy with hch
      · exact hch
      · linarith
    · intro y _ hy
      dsimp only [c₂] at hy
      split_ifs at hy with hyS
      · exact ⟨y, hyS, multiFallingFact_self_pos y⟩
      · linarith
    · intro x hxS
      unfold massActionRate
      have hsub : simplexFinset d N ⊆ simplexFinset d N' := fun y hy =>
        mem_simplexFinset_iff.mpr (le_trans (mem_simplexFinset_iff.mp hy) (le_of_lt hNN'))
      rw [← Finset.sum_sdiff hsub]
      have hsdiff_zero :
          ∑ y ∈ simplexFinset d N' \ simplexFinset d N, c₁ y * multiFallingFact x y = 0 := by
        apply Finset.sum_eq_zero
        intro y hy
        have hgt : N < l1Norm y := by
          have hnot := mt mem_simplexFinset_iff.mpr (Finset.mem_sdiff.mp hy).2
          omega
        have hvgt : N < vOrder v y := lt_of_lt_of_le hgt (l1Norm_le_vOrder hv y)
        have hc1z : c₁ y = 0 := by dsimp only [c₁]; split_ifs <;> [exact hc_ord y hvgt; rfl]
        rw [hc1z, zero_mul]
      rw [hsdiff_zero, zero_add]
      apply Finset.sum_congr rfl
      intro y _
      dsimp only [c₁]
      by_cases hch : ∃ w ∈ S, 0 < multiFallingFact w y
      · rw [if_pos hch]
      · rw [if_neg hch, zero_mul]
        have hmf0 : multiFallingFact x y = 0 := by
          have hle0 : ¬ 0 < multiFallingFact x y := fun h => hch ⟨x, hxS, h⟩
          exact le_antisymm (not_lt.mp hle0) (multiFallingFact_nonneg x y)
        rw [hmf0, mul_zero]
    · intro x hxS
      unfold massActionRate
      have hxN' : x ∈ simplexFinset d N' := by
        rw [mem_simplexFinset_iff]
        have hxord : vOrder v x = N' := hS hxS
        rw [← hxord]
        exact l1Norm_le_vOrder hv x
      rw [Finset.sum_eq_single x]
      · dsimp only [c₂]
        rw [if_pos hxS]
        have hpos : multiFallingFact x x ≠ 0 := ne_of_gt (multiFallingFact_self_pos x)
        rw [div_mul_cancel₀ _ hpos]
        rfl
      · intro y _ hyx
        dsimp only [c₂]
        by_cases hyS : y ∈ S
        · rw [if_pos hyS, hdisj y x (hS hyS) (hS hxS) hyx, mul_zero]
        · rw [if_neg hyS, zero_mul]
      · intro hnot; exact False.elim (hnot hxN')

theorem solution_polynomial_interpolation_and_thm41_erratum :
    StatementPolynomialInterpolationAndThm41Erratum := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ex41MatZ2; simp [Matrix.det_fin_three]; norm_num
    · ext i; fin_cases i <;>
        simp [ex41MatZ2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · unfold ex41MatZ3; simp [Matrix.det_fin_three]; norm_num
    · ext i; fin_cases i <;>
        simp [ex41MatZ3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
    · unfold ex42MatSing; simp [Matrix.det_fin_three]; norm_num
    · intro n M b hdet
      have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
      refine ⟨M⁻¹.mulVec b, ?_, ?_⟩
      · dsimp only
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec]
      · intro c hc
        calc c = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec c := (Matrix.one_mulVec c).symm
          _ = (M⁻¹ * M).mulVec c := by rw [Matrix.nonsing_inv_mul M hunit]
          _ = M⁻¹.mulVec (M.mulVec c) := (Matrix.mulVec_mulVec c M⁻¹ M).symm
          _ = M⁻¹.mulVec b := by rw [hc]
  · have hc0 : ex41ErrPoly.coeff 0 = 1 := by
      unfold ex41ErrPoly
      simp [Polynomial.coeff_X_pow]
    have htd : ex41ErrPoly.natTrailingDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Polynomial.natTrailingDegree_le_of_ne_zero (by rw [hc0]; norm_num)
    exact ⟨hc0, htd, by omega⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y; unfold err41CounterCoeff; split_ifs <;> norm_num
    · intro x
      have hS2 : simplexFinset 1 2 = {![0], ![1], ![2]} := by
        ext u
        rw [mem_simplexFinset_iff]
        simp only [Finset.mem_insert, Finset.mem_singleton, l1Norm, Fin.sum_univ_one]
        constructor
        · intro h
          have hu : u 0 = 0 ∨ u 0 = 1 ∨ u 0 = 2 := by omega
          rcases hu with h0 | h0 | h0
          · left; ext i; fin_cases i; exact h0
          · right; left; ext i; fin_cases i; exact h0
          · right; right; ext i; fin_cases i; exact h0
        · rintro (rfl | rfl | rfl) <;> norm_num
      unfold massActionRate err41CounterPoly
      rw [hS2]
      have hne01 : (![0] : Fin 1 → ℕ) ≠ ![1] := by
        intro h; have := congrFun h 0; simp at this
      have hne02 : (![0] : Fin 1 → ℕ) ≠ ![2] := by
        intro h; have := congrFun h 0; simp at this
      have hne12 : (![1] : Fin 1 → ℕ) ≠ ![2] := by
        intro h; have := congrFun h 0; simp at this
      rw [Finset.sum_insert (by simp [hne01, hne02]),
        Finset.sum_insert (by simp [hne12]), Finset.sum_singleton]
      simp only [err41CounterCoeff, multiFallingFact, Fin.prod_univ_one,
        Matrix.cons_val_zero, Polynomial.eval_pow, Polynomial.eval_X,
        Nat.descFactorial_succ, Nat.descFactorial_zero]
      cases h : x 0 with
      | zero => norm_num
      | succ k =>
        norm_num
        ring
    · unfold err41CounterPoly
      rw [Polynomial.natTrailingDegree_X_pow]
      norm_num
    · unfold err41CounterCoeff
      norm_num
    · intro M c hnonneg hvalid
      have hzero : massActionRate M c ![1] = 0 := by
        unfold massActionRate
        apply Finset.sum_eq_zero
        intro y hy
        by_cases hcy : 0 < c y
        · have hy2 : (0 : ℤ) ≤ (y 0 : ℤ) + (-2) := hvalid y hy hcy
          have hlt : (![1] : Fin 1 → ℕ) 0 < y 0 := by simp; omega
          rw [multiFallingFact_eq_zero_of_lt hlt, mul_zero]
        · have hcz : c y = 0 := le_antisymm (not_lt.mp hcy) (hnonneg y hy)
          rw [hcz, zero_mul]
      refine ⟨hzero, ?_⟩
      unfold err41CounterPoly
      rw [hzero]
      norm_num
    · refine ⟨?_, ?_, ?_⟩
      · intro x
        unfold dimerPoly
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Nat.descFactorial_succ, Nat.descFactorial_zero]
        cases x with
        | zero => norm_num
        | succ k =>
          push_cast
          ring
      · have hc0 : dimerPoly.coeff 0 = 0 := by
          unfold dimerPoly; simp [Polynomial.coeff_X_pow]
        have hc1 : dimerPoly.coeff 1 = -1 := by
          unfold dimerPoly; simp [Polynomial.coeff_X_pow]
        have hne : dimerPoly ≠ 0 := by
          intro h; rw [h, Polynomial.coeff_zero] at hc1; norm_num at hc1
        have hle1 : dimerPoly.natTrailingDegree ≤ 1 :=
          Polynomial.natTrailingDegree_le_of_ne_zero (by rw [hc1]; norm_num)
        have hne0 : dimerPoly.natTrailingDegree ≠ 0 := by
          intro h0
          have hcoeff_ne := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hne
          unfold Polynomial.trailingCoeff at hcoeff_ne
          rw [h0, hc0] at hcoeff_ne
          exact hcoeff_ne rfl
        omega
      · have hc0 : dimerPoly.coeff 0 = 0 := by
          unfold dimerPoly; simp [Polynomial.coeff_X_pow]
        have hc1 : dimerPoly.coeff 1 = -1 := by
          unfold dimerPoly; simp [Polynomial.coeff_X_pow]
        have hle1 : dimerPoly.natTrailingDegree ≤ 1 :=
          Polynomial.natTrailingDegree_le_of_ne_zero (by rw [hc1]; norm_num)
        change dimerPoly.natTrailingDegree < 2
        omega
  · intro d N z c hc
    constructor
    · intro hvalid x ⟨i, hi⟩
      unfold massActionRate
      apply Finset.sum_eq_zero
      intro y hy
      by_cases hcy : 0 < c y
      · have hyi : (0 : ℤ) ≤ (y i : ℤ) + z i := hvalid y hy hcy i
        have hlt : x i < y i := by omega
        rw [multiFallingFact_eq_zero_of_lt hlt, mul_zero]
      · have hcz : c y = 0 := le_antisymm (not_lt.mp hcy) (hc y hy)
        rw [hcz, zero_mul]
    · intro hbdry y hy hcy i
      by_contra hneg
      push Not at hneg
      have h0 := hbdry y ⟨i, hneg⟩
      unfold massActionRate at h0
      have hnonneg : ∀ w ∈ simplexFinset d N, 0 ≤ c w * multiFallingFact y w := fun w hw =>
        mul_nonneg (hc w hw) (multiFallingFact_nonneg y w)
      have hpos : 0 < ∑ w ∈ simplexFinset d N, c w * multiFallingFact y w :=
        lt_of_lt_of_le (mul_pos hcy (multiFallingFact_self_pos y))
          (Finset.single_le_sum hnonneg hy)
      linarith

theorem solution_intensity_distance_erratum_and_confidence_bound :
    StatementIntensityDistanceErratumAndConfidenceBound := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d U Z lam ⟨x, hx, z, hz, hpos⟩
    unfold printedIntensityDist
    have h1 : lam z x ≤ finsetMax0 Z (fun z => lam z x) :=
      le_finsetMax0 (f := fun z => lam z x) hz
    have h2 : finsetMax0 Z (fun z => lam z x) ≤
        max (finsetMax0 (Z ∩ Z) fun z => |lam z x - lam z x|)
          (max (finsetMax0 Z fun z => lam z x) (finsetMax0 Z fun z => lam z x)) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 := le_finsetMax0 (s := U)
      (f := fun x => max (finsetMax0 (Z ∩ Z) fun z => |lam z x - lam z x|)
        (max (finsetMax0 Z fun z => lam z x) (finsetMax0 Z fun z => lam z x))) hx
    linarith
  · intro Z lam hz hval
    unfold printedIntensityDist
    have hx : (![3, 0] : Fin 2 → ℕ) ∈ simplexFinset 2 3 := by
      rw [mem_simplexFinset_iff]
      unfold l1Norm
      simp [Fin.sum_univ_two]
    have h1 : lam ![(-1 : ℤ), 0] ![3, 0] ≤ finsetMax0 Z (fun z => lam z ![3, 0]) :=
      le_finsetMax0 (f := fun z => lam z ![3, 0]) hz
    have h2 : finsetMax0 Z (fun z => lam z ![3, 0]) ≤
        max (finsetMax0 (Z ∩ Z) fun z => |lam z ![3, 0] - lam z ![3, 0]|)
          (max (finsetMax0 Z fun z => lam z ![3, 0]) (finsetMax0 Z fun z => lam z ![3, 0])) :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h3 := le_finsetMax0 (s := simplexFinset 2 3)
      (f := fun x => max (finsetMax0 (Z ∩ Z) fun z => |lam z x - lam z x|)
        (max (finsetMax0 Z fun z => lam z x) (finsetMax0 Z fun z => lam z x))) hx
    linarith
  · intro d U Z₁ Z₂ Z₃ lam₁ lam₂ lam₃
    refine ⟨finsetMax0_nonneg _ _, ?_, ?_, ?_⟩
    · rw [correctedIntensityDist_eq_union]
      apply le_antisymm
      · rw [finsetMax0_le_iff]
        refine ⟨le_rfl, fun x _ => ?_⟩
        rw [finsetMax0_le_iff]
        refine ⟨le_rfl, fun z _ => ?_⟩
        simp
      · exact finsetMax0_nonneg _ _
    · rw [correctedIntensityDist_eq_union, correctedIntensityDist_eq_union]
      have hsym : ∀ (A B : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → (Fin d → ℕ) → ℝ),
          finsetMax0 U (fun x => finsetMax0 (A ∪ B) fun z =>
            |(if z ∈ A then f z x else 0) - (if z ∈ B then g z x else 0)|) ≤
          finsetMax0 U (fun x => finsetMax0 (B ∪ A) fun z =>
            |(if z ∈ B then g z x else 0) - (if z ∈ A then f z x else 0)|) := by
        intro A B f g
        rw [finsetMax0_le_iff]
        refine ⟨finsetMax0_nonneg _ _, fun x hx => ?_⟩
        refine le_trans ?_ (le_finsetMax0 (f := fun x => finsetMax0 (B ∪ A) fun z =>
            |(if z ∈ B then g z x else 0) - (if z ∈ A then f z x else 0)|) hx)
        rw [finsetMax0_le_iff]
        refine ⟨finsetMax0_nonneg _ _, fun z hz => ?_⟩
        rw [abs_sub_comm]
        exact le_finsetMax0 (s := B ∪ A)
          (f := fun z => |(if z ∈ B then g z x else 0) - (if z ∈ A then f z x else 0)|)
          (by rwa [Finset.union_comm])
      exact le_antisymm (hsym Z₁ Z₂ lam₁ lam₂) (hsym Z₂ Z₁ lam₂ lam₁)
    · intro h1 h2 h3
      rw [correctedIntensityDist_eq_union, correctedIntensityDist_eq_union,
        correctedIntensityDist_eq_union]
      rw [finsetMax0_le_iff]
      refine ⟨add_nonneg (finsetMax0_nonneg _ _) (finsetMax0_nonneg _ _), fun x hx => ?_⟩
      rw [finsetMax0_le_iff]
      refine ⟨add_nonneg (finsetMax0_nonneg _ _) (finsetMax0_nonneg _ _), fun z hz => ?_⟩
      have hext1 : (if z ∈ Z₁ then lam₁ z x else 0) = lam₁ z x := by
        split_ifs with h
        · rfl
        · exact (h1 z h x hx).symm
      have hext2 : (if z ∈ Z₂ then lam₂ z x else 0) = lam₂ z x := by
        split_ifs with h
        · rfl
        · exact (h2 z h x hx).symm
      have hext3 : (if z ∈ Z₃ then lam₃ z x else 0) = lam₃ z x := by
        split_ifs with h
        · rfl
        · exact (h3 z h x hx).symm
      rw [hext1, hext3]
      have htri : |lam₁ z x - lam₃ z x| ≤ |lam₁ z x - lam₂ z x| + |lam₂ z x - lam₃ z x| :=
        abs_sub_le (lam₁ z x) (lam₂ z x) (lam₃ z x)
      have hleft : |lam₁ z x - lam₂ z x| ≤
          finsetMax0 U (fun x => finsetMax0 (Z₁ ∪ Z₂) fun z =>
            |(if z ∈ Z₁ then lam₁ z x else 0) - (if z ∈ Z₂ then lam₂ z x else 0)|) := by
        by_cases h12 : z ∈ Z₁ ∪ Z₂
        · refine le_trans ?_ (le_finsetMax0 hx)
          have := le_finsetMax0 (s := Z₁ ∪ Z₂)
            (f := fun z => |(if z ∈ Z₁ then lam₁ z x else 0) - (if z ∈ Z₂ then lam₂ z x else 0)|)
            h12
          rwa [hext1, hext2] at this
        · have hz1 : z ∉ Z₁ := fun h => h12 (Finset.mem_union_left Z₂ h)
          have hz2 : z ∉ Z₂ := fun h => h12 (Finset.mem_union_right Z₁ h)
          rw [h1 z hz1 x hx, h2 z hz2 x hx, sub_self, abs_zero]
          exact finsetMax0_nonneg _ _
      have hright : |lam₂ z x - lam₃ z x| ≤
          finsetMax0 U (fun x => finsetMax0 (Z₂ ∪ Z₃) fun z =>
            |(if z ∈ Z₂ then lam₂ z x else 0) - (if z ∈ Z₃ then lam₃ z x else 0)|) := by
        by_cases h23 : z ∈ Z₂ ∪ Z₃
        · refine le_trans ?_ (le_finsetMax0 hx)
          have := le_finsetMax0 (s := Z₂ ∪ Z₃)
            (f := fun z => |(if z ∈ Z₂ then lam₂ z x else 0) - (if z ∈ Z₃ then lam₃ z x else 0)|)
            h23
          rwa [hext2, hext3] at this
        · have hz2 : z ∉ Z₂ := fun h => h23 (Finset.mem_union_left Z₃ h)
          have hz3 : z ∉ Z₃ := fun h => h23 (Finset.mem_union_right Z₂ h)
          rw [h2 z hz2 x hx, h3 z hz3 x hx, sub_self, abs_zero]
          exact finsetMax0_nonneg _ _
      linarith
  · intro d N Z₁ Z₂ c₁ c₂
    rw [correctedIntensityDist_eq_union]
    constructor
    · intro h0 z hz y hy
      have hle0 : finsetMax0 (simplexFinset d N) (fun x => finsetMax0 (Z₁ ∪ Z₂) fun z =>
          |(if z ∈ Z₁ then massActionRate N (c₁ z) x else 0) -
           (if z ∈ Z₂ then massActionRate N (c₂ z) x else 0)|) ≤ 0 := le_of_eq h0
      have hall := (finsetMax0_le_iff.mp hle0).2
      have hrate_eq : ∀ x ∈ simplexFinset d N,
          massActionRate N (fun u => if z ∈ Z₁ then c₁ z u else 0) x =
          massActionRate N (fun u => if z ∈ Z₂ then c₂ z u else 0) x := by
        intro x hx
        have hinner := (finsetMax0_le_iff.mp (hall x hx)).2 z hz
        have habs : |(if z ∈ Z₁ then massActionRate N (c₁ z) x else 0) -
            (if z ∈ Z₂ then massActionRate N (c₂ z) x else 0)| = 0 :=
          le_antisymm hinner (abs_nonneg _)
        have heq := sub_eq_zero.mp (abs_eq_zero.mp habs)
        have hma : ∀ (P : Prop) [Decidable P] (c : (Fin d → ℕ) → ℝ),
            massActionRate N (fun u => if P then c u else 0) x =
              if P then massActionRate N c x else 0 := by
          intro P _ c
          split_ifs
          · rfl
          · unfold massActionRate; simp
        rw [hma, hma]
        exact heq
      exact simplex_uniqueness_aux hrate_eq (l1Norm y) y hy rfl
    · intro hcoeff
      apply le_antisymm
      · rw [finsetMax0_le_iff]
        refine ⟨le_rfl, fun x _ => ?_⟩
        rw [finsetMax0_le_iff]
        refine ⟨le_rfl, fun z hz => ?_⟩
        have hma_eq : (if z ∈ Z₁ then massActionRate N (c₁ z) x else 0) =
            (if z ∈ Z₂ then massActionRate N (c₂ z) x else 0) := by
          have hma : ∀ (P : Prop) [Decidable P] (c : (Fin d → ℕ) → ℝ),
              (if P then massActionRate N c x else 0) =
                ∑ y ∈ simplexFinset d N, (if P then c y else 0) * multiFallingFact x y := by
            intro P _ c
            split_ifs
            · rfl
            · simp
          rw [hma, hma]
          apply Finset.sum_congr rfl
          intro y hy
          rw [hcoeff z hz y hy]
        rw [hma_eq, sub_self, abs_zero]
      · exact finsetMax0_nonneg _ _
  · intro d U Z₁ Z₂ lam₁ lam₂ eps heps hlt
    rw [correctedIntensityDist_eq_union, finsetMax0_lt_iff heps]
    intro x hx
    rw [finsetMax0_lt_iff heps]
    intro z hz
    exact hlt x hx z hz
  · refine ⟨?_, ?_⟩
    · unfold ex51Rate; norm_num
    · intro tauPrev dt htp hdt
      refine ⟨by linarith, ?_⟩
      exact one_div_lt_one_div_of_lt hdt (by linarith)

end BioProblems.StochasticCRNIdentifiability
