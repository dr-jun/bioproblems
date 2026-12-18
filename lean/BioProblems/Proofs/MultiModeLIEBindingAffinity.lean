import BioProblems.Statements.MultiModeLIEBindingAffinity

/-!
# Formal Proofs for Multi-Binding-Mode Linear Interaction Energy (LIE) Statistical Mechanics

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
and all 4 verbatim-verified mathematical/statistical-mechanical errata and gaps (audited directly
against `PMC2877349.html`) for:

Eva Stjernschantz & Chris Oostenbrink (2010),
*Improved Ligand-Protein Binding Affinity Predictions Using Multiple Binding Modes*,
*Biophysical Journal* 98(11), 2682-2691,
DOI:10.1016/j.bpj.2010.02.034, PMID:20513413, PMCID:PMC2877349.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.MultiModeLIEBindingAffinity

noncomputable section

open Finset

/-! ### Auxiliary Analytical & Information-Theoretic Helpers -/

private lemma boltzmannPartition_pos {N : ℕ} (hN : 0 < N) (kBT : ℝ) (g : Fin N → ℝ) :
    0 < boltzmannPartition kBT g := by
  unfold boltzmannPartition
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) hne

private lemma boltzmannWeights_isStrictProbDist {N : ℕ} (hN : 0 < N) (kBT : ℝ) (g : Fin N → ℝ) :
    isStrictProbDist (boltzmannWeights kBT g) := by
  have hZ : 0 < boltzmannPartition kBT g := boltzmannPartition_pos hN kBT g
  constructor
  · intro i
    unfold boltzmannWeights
    exact div_pos (Real.exp_pos _) hZ
  · unfold boltzmannWeights
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ)

private lemma boltzmannWeights_isProbDist {N : ℕ} (hN : 0 < N) (kBT : ℝ) (g : Fin N → ℝ) :
    isProbDist (boltzmannWeights kBT g) := by
  have h := boltzmannWeights_isStrictProbDist hN kBT g
  exact ⟨fun i => le_of_lt (h.1 i), h.2⟩

private lemma boltzmannWeights_lt_one {N : ℕ} (hN : 2 ≤ N) (kBT : ℝ) (g : Fin N → ℝ) (i : Fin N) :
    boltzmannWeights kBT g i < 1 := by
  have hN0 : 0 < N := by omega
  have hst := boltzmannWeights_isStrictProbDist hN0 kBT g
  have hex : ∃ j : Fin N, j ≠ i := by
    by_cases hi : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · refine ⟨⟨0, hN0⟩, ?_⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
  obtain ⟨j, hji⟩ := hex
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin N)) (boltzmannWeights kBT g)
    (Finset.mem_univ i)
  have hpos_rest : 0 < ∑ k ∈ Finset.univ.erase i, boltzmannWeights kBT g k :=
    Finset.sum_pos (fun k _ => hst.1 k) ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
  linarith [hst.2]

private lemma boltzmannPartition_translate {N : ℕ} (kBT c : ℝ) (g : Fin N → ℝ) :
    boltzmannPartition kBT (fun i => g i + c) =
      Real.exp (-c / kBT) * boltzmannPartition kBT g := by
  unfold boltzmannPartition
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.exp_add]
  congr 1
  ring

private lemma boltzmannWeights_translate {N : ℕ} (kBT c : ℝ) (g : Fin N → ℝ) :
    boltzmannWeights kBT (fun i => g i + c) = boltzmannWeights kBT g := by
  funext i
  unfold boltzmannWeights
  rw [boltzmannPartition_translate]
  have hnum : Real.exp (-(g i + c) / kBT) = Real.exp (-c / kBT) * Real.exp (-g i / kBT) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hnum]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))

private lemma boltzmannWeights_ratio {N : ℕ} (hN : 0 < N) (kBT : ℝ) (g : Fin N → ℝ) (i j : Fin N) :
    boltzmannWeights kBT g i / boltzmannWeights kBT g j = Real.exp (-(g i - g j) / kBT) := by
  unfold boltzmannWeights
  have hZ : boltzmannPartition kBT g ≠ 0 := ne_of_gt (boltzmannPartition_pos hN kBT g)
  rw [div_div_div_cancel_right₀ hZ, ← Real.exp_sub]
  congr 1
  ring

private lemma kl_term_ge_sub (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ (if p ≤ 0 then 0 else p * Real.log (p / q)) := by
  by_cases h0 : p ≤ 0
  · have hp0 : p = 0 := le_antisymm h0 hp
    rw [if_pos h0, hp0]
    linarith
  · rw [if_neg h0]
    have hp_pos : 0 < p := lt_of_not_ge h0
    have hlog : Real.log (q / p) ≤ q / p - 1 := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
    have hinv : Real.log (p / q) = -Real.log (q / p) := by
      rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq),
        Real.log_div (ne_of_gt hq) (ne_of_gt hp_pos)]
      ring
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
    have hcancel : p * (q / p - 1) = q - p := by
      field_simp [ne_of_gt hp_pos]
    linarith

private lemma kl_term_gt_sub (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) (hne : p ≠ q) :
    p - q < (if p ≤ 0 then 0 else p * Real.log (p / q)) := by
  by_cases h0 : p ≤ 0
  · have hp0 : p = 0 := le_antisymm h0 hp
    rw [if_pos h0, hp0]
    linarith
  · rw [if_neg h0]
    have hp_pos : 0 < p := lt_of_not_ge h0
    have hratio_ne : q / p ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (ne_of_gt hp_pos)] at h
      exact hne h.symm
    have hlog : Real.log (q / p) < q / p - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hq hp_pos) hratio_ne
    have hinv : Real.log (p / q) = -Real.log (q / p) := by
      rw [Real.log_div (ne_of_gt hp_pos) (ne_of_gt hq),
        Real.log_div (ne_of_gt hq) (ne_of_gt hp_pos)]
      ring
    rw [hinv]
    have hmul := mul_lt_mul_of_pos_left hlog hp_pos
    have hcancel : p * (q / p - 1) = q - p := by
      field_simp [ne_of_gt hp_pos]
    linarith

private lemma klDiv_nonneg_of_prob {N : ℕ} {p q : Fin N → ℝ}
    (hp : isProbDist p) (hq : isStrictProbDist q) :
    0 ≤ klDiv p q := by
  unfold klDiv
  have hsum :
      ∑ i : Fin N, (p i - q i) ≤
        ∑ i : Fin N, (if p i ≤ 0 then 0 else p i * Real.log (p i / q i)) :=
    Finset.sum_le_sum fun i _ => kl_term_ge_sub (p i) (q i) (hp.1 i) (hq.1 i)
  have hzero : ∑ i : Fin N, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  linarith

private lemma klDiv_pos_of_ne {N : ℕ} {p q : Fin N → ℝ}
    (hp : isProbDist p) (hq : isStrictProbDist q) (hne : p ≠ q) :
    0 < klDiv p q := by
  have hex : ∃ i : Fin N, p i ≠ q i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i0, hi0⟩ := hex
  unfold klDiv
  have hsum :
      ∑ i : Fin N, (p i - q i) <
        ∑ i : Fin N, (if p i ≤ 0 then 0 else p i * Real.log (p i / q i)) :=
    Finset.sum_lt_sum
      (fun i _ => kl_term_ge_sub (p i) (q i) (hp.1 i) (hq.1 i))
      ⟨i0, Finset.mem_univ i0, kl_term_gt_sub (p i0) (q i0) (hp.1 i0) (hq.1 i0) hi0⟩
  have hzero : ∑ i : Fin N, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  linarith

private lemma klDiv_self_zero {N : ℕ} (p : Fin N → ℝ) :
    klDiv p p = 0 := by
  unfold klDiv
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h0 : p i ≤ 0
  · simp [h0]
  · have hp : p i ≠ 0 := ne_of_gt (lt_of_not_ge h0)
    simp [h0, div_self hp]

private lemma klDiv_eq_zero_iff {N : ℕ} {p q : Fin N → ℝ}
    (hp : isProbDist p) (hq : isStrictProbDist q) :
    klDiv p q = 0 ↔ p = q := by
  constructor
  · intro h0
    by_contra hne
    linarith [klDiv_pos_of_ne hp hq hne]
  · rintro rfl
    exact klDiv_self_zero p

private lemma uniformDist_isStrictProbDist {N : ℕ} (hN : 0 < N) :
    isStrictProbDist (uniformDist N) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  constructor
  · intro _; unfold uniformDist; positivity
  · unfold uniformDist
    simp [ne_of_gt hNr]

private lemma variational_identity_aux {N : ℕ} (hN : 0 < N) {kBT : ℝ} (hkBT : 0 < kBT)
    (g q : Fin N → ℝ) (hq : isProbDist q) :
    variationalFreeEnergy kBT g q =
      freeEnergySum kBT g + kBT * klDiv q (boltzmannWeights kBT g) := by
  have hZ : 0 < boltzmannPartition kBT g := boltzmannPartition_pos hN kBT g
  have hW : isStrictProbDist (boltzmannWeights kBT g) := boltzmannWeights_isStrictProbDist hN kBT g
  have hkl :
      kBT * klDiv q (boltzmannWeights kBT g) =
        ∑ i : Fin N, (if q i ≤ 0 then 0 else kBT * (q i * Real.log (q i / boltzmannWeights kBT g i))) := by
    unfold klDiv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hterm :
      ∀ i : Fin N,
        (if q i ≤ 0 then 0 else kBT * (q i * Real.log (q i / boltzmannWeights kBT g i))) =
          q i * g i - kBT * negMulLog (q i) + kBT * Real.log (boltzmannPartition kBT g) * q i := by
    intro i
    by_cases h0 : q i ≤ 0
    · have hq0 : q i = 0 := le_antisymm h0 (hq.1 i)
      unfold negMulLog
      simp [hq0]
    · have hq_pos : 0 < q i := lt_of_not_ge h0
      unfold negMulLog
      rw [if_neg h0, if_neg h0]
      have hlogW :
          Real.log (boltzmannWeights kBT g i) = -g i / kBT - Real.log (boltzmannPartition kBT g) := by
        unfold boltzmannWeights
        rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ), Real.log_exp]
      rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt (hW.1 i)), hlogW]
      have hk_ne : kBT ≠ 0 := ne_of_gt hkBT
      field_simp [hk_ne]
      ring
  have hsum_eq :
      kBT * klDiv q (boltzmannWeights kBT g) =
        (∑ i : Fin N, q i * g i) - kBT * shannonEntropy q +
          kBT * Real.log (boltzmannPartition kBT g) * (∑ i : Fin N, q i) := by
    rw [hkl]
    have h1 := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i)
    rw [h1]
    unfold shannonEntropy
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hq.2, mul_one] at hsum_eq
  unfold variationalFreeEnergy freeEnergySum
  linarith

private lemma weightedVar_eq_sum_sq {N : ℕ} (w x : Fin N → ℝ) :
    weightedVar w x = ∑ i : Fin N, w i * (x i - ∑ j : Fin N, w j * x j) ^ 2 := by
  unfold weightedVar weightedCov
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma weightedVar_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (x : Fin N → ℝ) :
    0 ≤ weightedVar w x := by
  rw [weightedVar_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)

private lemma weightedVar_pos_of_nonconst {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ i, 0 < w i) (x : Fin N → ℝ) (hnc : ∃ i j : Fin N, x i ≠ x j) :
    0 < weightedVar w x := by
  obtain ⟨i1, i2, hne⟩ := hnc
  set μ := ∑ j : Fin N, w j * x j
  have hex : ∃ i0 : Fin N, x i0 ≠ μ := by
    by_cases h1 : x i1 = μ
    · exact ⟨i2, fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨i1, h1⟩
  obtain ⟨i0, hi0⟩ := hex
  rw [weightedVar_eq_sum_sq]
  have hlt :
      ∑ i : Fin N, (0 : ℝ) < ∑ i : Fin N, w i * (x i - μ) ^ 2 :=
    Finset.sum_lt_sum
      (fun i _ => mul_nonneg (le_of_lt (hw i)) (sq_nonneg _))
      ⟨i0, Finset.mem_univ i0, mul_pos (hw i0) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi0))⟩
  simpa using hlt

private lemma weightedCov_expand {N : ℕ} {w : Fin N → ℝ} (hsum : ∑ i : Fin N, w i = 1)
    (x y : Fin N → ℝ) :
    weightedCov w x y =
      (∑ i : Fin N, w i * (x i * y i)) - (∑ i : Fin N, w i * x i) * (∑ i : Fin N, w i * y i) := by
  unfold weightedCov
  set μx := ∑ j : Fin N, w j * x j
  set μy := ∑ j : Fin N, w j * y j
  have hexp :
      ∀ i : Fin N,
        w i * (x i - μx) * (y i - μy) =
          w i * (x i * y i) - μy * (w i * x i) - μx * (w i * y i) + μx * μy * w i := by
    intro i; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum]
  change (∑ i : Fin N, w i * (x i * y i)) - μy * μx - μx * μy + μx * μy * 1 =
    (∑ i : Fin N, w i * (x i * y i)) - μx * μy
  ring

private lemma two_mul_ne_zero {c : ℝ} (hc : c ≠ 0) : 2 * c ≠ 0 :=
  mul_ne_zero (by norm_num) hc

private lemma weightedCauchySchwarz' {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : Fin N → ℝ) :
    (weightedCov w x y) ^ 2 ≤ weightedVar w x * weightedVar w y := by
  set μx := ∑ j : Fin N, w j * x j
  set μy := ∑ j : Fin N, w j * y j
  set dx : Fin N → ℝ := fun i => x i - μx
  set dy : Fin N → ℝ := fun i => y i - μy
  have hnonneg : ∀ t : ℝ, 0 ≤ ∑ i : Fin N, w i * (t * dx i + dy i) ^ 2 := fun t =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hquad :
      ∀ t : ℝ,
        ∑ i : Fin N, w i * (t * dx i + dy i) ^ 2 =
          weightedVar w x * t ^ 2 + 2 * weightedCov w x y * t + weightedVar w y := by
    intro t
    have hterm :
        ∀ i : Fin N,
          w i * (t * dx i + dy i) ^ 2 =
            t ^ 2 * (w i * dx i ^ 2) + 2 * t * (w i * dx i * dy i) + w i * dy i ^ 2 := by
      intro i; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [weightedVar_eq_sum_sq, weightedVar_eq_sum_sq]
    unfold weightedCov
    dsimp [dx, dy, μx, μy]
    ring
  have hA : 0 ≤ weightedVar w x := weightedVar_nonneg hw x
  by_cases hA0 : weightedVar w x = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * weightedCov w x y * t + weightedVar w y := by
      intro t
      have := hnonneg t
      rw [hquad t, hA0] at this
      linarith
    have hcov0 : weightedCov w x y = 0 := by
      by_contra hne
      set t0 := -(weightedVar w y + 1) / (2 * weightedCov w x y)
      have h1 := hlin t0
      have h2 : 2 * weightedCov w x y * t0 = -(weightedVar w y + 1) := by
        dsimp [t0]
        field_simp [two_mul_ne_zero hne]
      linarith
    rw [hcov0, hA0]; norm_num
  · have hApos : 0 < weightedVar w x := lt_of_le_of_ne hA (Ne.symm hA0)
    set t0 := -weightedCov w x y / weightedVar w x
    have h1 := hnonneg t0
    rw [hquad t0] at h1
    have hmul := mul_nonneg hA h1
    have hcancel :
        weightedVar w x *
            (weightedVar w x * t0 ^ 2 + 2 * weightedCov w x y * t0 + weightedVar w y) =
          weightedVar w x * weightedVar w y - (weightedCov w x y) ^ 2 := by
      dsimp [t0]
      field_simp [ne_of_gt hApos]
      ring
    linarith

private lemma hasDerivAt_boltzmann_avg_linear {N : ℕ} (hN : 0 < N)
    (a b u : Fin N → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ =>
        (∑ i : Fin N, Real.exp (a i + s * b i) * u i) /
          (∑ i : Fin N, Real.exp (a i + s * b i)))
      (weightedCov
        (fun i => Real.exp (a i + t * b i) / ∑ j : Fin N, Real.exp (a j + t * b j))
        b u)
      t := by
  set Z : ℝ → ℝ := fun s => ∑ i : Fin N, Real.exp (a i + s * b i)
  set Num : ℝ → ℝ := fun s => ∑ i : Fin N, Real.exp (a i + s * b i) * u i
  have hZ_pos : 0 < Z t :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hZ_ne : Z t ≠ 0 := ne_of_gt hZ_pos
  have hterm_exp : ∀ i : Fin N,
      HasDerivAt (fun s : ℝ => Real.exp (a i + s * b i))
        (Real.exp (a i + t * b i) * b i) t := by
    intro i
    have hlin : HasDerivAt (fun s : ℝ => a i + s * b i) (0 + 1 * b i) t :=
      (hasDerivAt_const t (a i)).add ((hasDerivAt_id t).mul_const (b i))
    simpa using hlin.exp
  have hZ_deriv : HasDerivAt Z (∑ i : Fin N, Real.exp (a i + t * b i) * b i) t :=
    HasDerivAt.fun_sum fun i _ => hterm_exp i
  have hNum_deriv : HasDerivAt Num (∑ i : Fin N, Real.exp (a i + t * b i) * b i * u i) t :=
    HasDerivAt.fun_sum fun i _ => (hterm_exp i).mul_const (u i)
  have hdiv := hNum_deriv.div hZ_deriv hZ_ne
  refine hdiv.congr_deriv ?_
  set w : Fin N → ℝ := fun i => Real.exp (a i + t * b i) / Z t
  have hw_sum : ∑ i : Fin N, w i = 1 := by
    dsimp [w]
    rw [← Finset.sum_div]
    exact div_self hZ_ne
  rw [weightedCov_expand hw_sum]
  dsimp only [w, Num]
  have h1 : ∑ i : Fin N, Real.exp (a i + t * b i) / Z t * (b i * u i) =
      (∑ i : Fin N, Real.exp (a i + t * b i) * b i * u i) / Z t := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i : Fin N, Real.exp (a i + t * b i) / Z t * b i =
      (∑ i : Fin N, Real.exp (a i + t * b i) * b i) / Z t := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ i : Fin N, Real.exp (a i + t * b i) / Z t * u i =
      (∑ i : Fin N, Real.exp (a i + t * b i) * u i) / Z t := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, h3]
  field_simp [hZ_ne]

private lemma log_ge_pade_of_ge_one {t : ℝ} (ht : 1 ≤ t) :
    2 * (t - 1) / (t + 1) ≤ Real.log t := by
  set f : ℝ → ℝ := fun x => Real.log x - 2 * (x - 1) / (x + 1)
  have hf_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt f ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := by
    intro x hx
    have hlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx)
    have hnum : HasDerivAt (fun y : ℝ => 2 * (y - 1)) (2 * (1 - 0)) x :=
      ((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))).const_mul 2
    have hden : HasDerivAt (fun y : ℝ => y + 1) (1 + 0) x :=
      (hasDerivAt_id x).add (hasDerivAt_const x (1 : ℝ))
    have hden_ne : x + 1 ≠ 0 := by linarith
    have hq := hnum.div hden hden_ne
    have hsub := hlog.sub hq
    refine hsub.congr_deriv ?_
    have hx_ne : x ≠ 0 := ne_of_gt hx
    field_simp [hx_ne, hden_ne]
    ring
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp
  · have hcont : ContinuousOn f (Set.Icc 1 t) := fun x hx =>
      (hf_deriv x (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo 1 t,
        HasDerivAt f ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := fun x hx =>
      hf_deriv x (by linarith [hx.1])
    obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope f _ hgt hcont hdiff
    have hc_pos : 0 < c := by linarith [hc_mem.1]
    have hslope_nonneg : 0 ≤ (c - 1) ^ 2 / (c * (c + 1) ^ 2) := by positivity
    have hsub_pos : 0 < t - 1 := sub_pos.mpr hgt
    have hf1 : f 1 = 0 := by dsimp [f]; simp
    have hft_nonneg : 0 ≤ f t := by
      have : f t - f 1 = ((c - 1) ^ 2 / (c * (c + 1) ^ 2)) * (t - 1) := by
        have hne : t - 1 ≠ 0 := ne_of_gt hsub_pos
        rw [hc]
        field_simp [hne]
      rw [hf1, sub_zero] at this
      rw [this]
      exact mul_nonneg hslope_nonneg (le_of_lt hsub_pos)
    dsimp [f] at hft_nonneg
    linarith

private lemma neg_log_ge_pade {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    2 * (1 - x) / (1 + x) ≤ -Real.log x := by
  have hinv_ge : 1 ≤ x⁻¹ := one_le_inv₀ hx0 |>.mpr hx1
  have hp := log_ge_pade_of_ge_one hinv_ge
  rw [Real.log_inv] at hp
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have hden1 : x⁻¹ + 1 ≠ 0 := by positivity
  have hden2 : 1 + x ≠ 0 := by linarith
  have heq : 2 * (x⁻¹ - 1) / (x⁻¹ + 1) = 2 * (1 - x) / (1 + x) := by
    field_simp [hx_ne, hden1, hden2]
  linarith

/-! ### Theorem Suite 1: Single-Mode LIE Equation, Thermodynamic Cycle & Affine Invariance -/

/-- **Suite 1 (`Eqs. 1-3`; Introduction & `sec2.1`)**:
    Proves the exact thermodynamic-cycle decomposition of single-mode LIE, bilinearity in
    `(alpha, beta)`, exact baseline-shift cancellation between protein and free-in-solution
    environments, reduction of extended LIE `(alpha, beta, gamma, delta)` to Eq. (1), exact
    linear-response electrostatic limit `beta = 1/2`, and strict monotonicity in interaction
    energy differences. -/
theorem solution_single_mode_lie_cycle_and_invariance :
    (∀ α β vEL_p vEL_f vVdW_p vVdW_f : ℝ,
      lieBindingFreeEnergy α β vEL_p vEL_f vVdW_p vVdW_f =
        lieSolvationFreeEnergy α β vEL_p vVdW_p - lieSolvationFreeEnergy α β vEL_f vVdW_f) ∧
    (∀ α β vEL_p vEL_f vVdW_p vVdW_f cEL cVdW : ℝ,
      lieBindingFreeEnergy α β (vEL_p + cEL) (vEL_f + cEL) (vVdW_p + cVdW) (vVdW_f + cVdW) =
        lieBindingFreeEnergy α β vEL_p vEL_f vVdW_p vVdW_f) ∧
    (∀ α β vEL vVdW cEL cVdW : ℝ,
      lieSolvationFreeEnergy α β (vEL + cEL) (vVdW + cVdW) =
        lieSolvationFreeEnergy α β vEL vVdW + β * cEL + α * cVdW) ∧
    (∀ α1 α2 β1 β2 vEL_p vEL_f vVdW_p vVdW_f : ℝ,
      lieBindingFreeEnergy (α1 + α2) (β1 + β2) vEL_p vEL_f vVdW_p vVdW_f =
        lieBindingFreeEnergy α1 β1 vEL_p vEL_f vVdW_p vVdW_f +
          lieBindingFreeEnergy α2 β2 vEL_p vEL_f vVdW_p vVdW_f) ∧
    (∀ α β vEL_p vEL_f vVdW_p vVdW_f vIntra_p vIntra_f cIntra : ℝ,
      lieExtendedBinding α β 0 0 vEL_p vEL_f vVdW_p vVdW_f vIntra_p vIntra_f =
        lieBindingFreeEnergy α β vEL_p vEL_f vVdW_p vVdW_f ∧
      ∀ γ δ : ℝ,
        lieExtendedBinding α β γ δ vEL_p vEL_f vVdW_p vVdW_f (vIntra_p + cIntra) (vIntra_f + cIntra) =
          lieExtendedBinding α β γ δ vEL_p vEL_f vVdW_p vVdW_f vIntra_p vIntra_f) ∧
    (∀ α vEL_p vEL_f vVdW_p vVdW_f : ℝ,
      lieBindingFreeEnergy α linearResponseBeta vEL_p vEL_f vVdW_p vVdW_f =
        ((1 : ℝ) / 2) * (vEL_p - vEL_f) + α * (vVdW_p - vVdW_f)) ∧
    (∀ α β vEL_p1 vEL_p2 vEL_f vVdW_p1 vVdW_p2 vVdW_f : ℝ,
      0 < α → 0 < β → vEL_p1 < vEL_p2 → vVdW_p1 ≤ vVdW_p2 →
      lieBindingFreeEnergy α β vEL_p1 vEL_f vVdW_p1 vVdW_f <
        lieBindingFreeEnergy α β vEL_p2 vEL_f vVdW_p2 vVdW_f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α β vEL_p vEL_f vVdW_p vVdW_f
    unfold lieBindingFreeEnergy lieSolvationFreeEnergy; ring
  · intro α β vEL_p vEL_f vVdW_p vVdW_f cEL cVdW
    unfold lieBindingFreeEnergy; ring
  · intro α β vEL vVdW cEL cVdW
    unfold lieSolvationFreeEnergy; ring
  · intro α1 α2 β1 β2 vEL_p vEL_f vVdW_p vVdW_f
    unfold lieBindingFreeEnergy; ring
  · intro α β vEL_p vEL_f vVdW_p vVdW_f vIntra_p vIntra_f cIntra
    constructor
    · unfold lieExtendedBinding; ring
    · intro γ δ; unfold lieExtendedBinding; ring
  · intro α vEL_p vEL_f vVdW_p vVdW_f
    unfold lieBindingFreeEnergy linearResponseBeta; ring
  · intro α β vEL_p1 vEL_p2 vEL_f vVdW_p1 vVdW_p2 vVdW_f hα hβ hEL hVdW
    unfold lieBindingFreeEnergy
    nlinarith

/-! ### Theorem Suite 2: Boltzmann Weight Simplex, Eq. (5)->(6) Reference Cancellation & Multi-Mode LIE -/

/-- **Suite 2 (`Eqs. 5-8`; `sec2.1`)**:
    Proves that the multi-mode Boltzmann weights `W_i = exp(-g_i / k_B T) / Z` form a strictly
    positive probability simplex, are strictly translation invariant, strictly reverse pose energy
    ordering (`g_i < g_j <-> W_i > W_j`), satisfy the exact necessary-and-sufficient condition for
    Eq. (5)->(6) (dropping `G_unsolv^i` preserves all weights iff `G_unsolv^i` is pose-independent),
    and that substituting Eqs. (7)-(8) into Eq. (1) yields identically the linear Boltzmann-weighted
    average `sum_i W_i Delta G_bind^i` with weights identical to those computed from `Delta G_bind^i`. -/
theorem solution_boltzmann_weights_simplex_and_lie_equivalence :
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g : Fin N → ℝ),
      0 < boltzmannPartition kBT g ∧
      isStrictProbDist (boltzmannWeights kBT g) ∧
      (∀ c : ℝ, boltzmannWeights kBT (fun i => g i + c) = boltzmannWeights kBT g)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g : Fin N → ℝ) (i j : Fin N),
      boltzmannWeights kBT g i / boltzmannWeights kBT g j = Real.exp (-(g i - g j) / kBT) ∧
      (g i < g j ↔ boltzmannWeights kBT g j < boltzmannWeights kBT g i) ∧
      (g i = g j ↔ boltzmannWeights kBT g i = boltzmannWeights kBT g j)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g_unsolv dg_sol : Fin N → ℝ),
      boltzmannWeights kBT (fun i => g_unsolv i + dg_sol i) = boltzmannWeights kBT dg_sol ↔
        ∀ i j : Fin N, g_unsolv i = g_unsolv j) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT →
      ∀ (α β vEL_f vVdW_f : ℝ) (vEL_p vVdW_p : Fin N → ℝ),
        boltzmannWeights kBT (poseSolvEnergies α β vEL_p vVdW_p) =
          boltzmannWeights kBT (poseBindEnergies α β vEL_f vVdW_f vEL_p vVdW_p) ∧
        multiModeLIEBinding kBT α β vEL_f vVdW_f vEL_p vVdW_p =
          boltzmannMeanEnergy kBT (poseBindEnergies α β vEL_f vVdW_f vEL_p vVdW_p)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN kBT _hkBT g
    exact ⟨boltzmannPartition_pos hN kBT g,
      boltzmannWeights_isStrictProbDist hN kBT g,
      fun c => boltzmannWeights_translate kBT c g⟩
  · intro N hN kBT hkBT g i j
    have hZ : 0 < boltzmannPartition kBT g := boltzmannPartition_pos hN kBT g
    refine ⟨boltzmannWeights_ratio hN kBT g i j, ?_, ?_⟩
    · unfold boltzmannWeights
      rw [div_lt_div_iff_of_pos_right hZ, Real.exp_lt_exp]
      rw [div_lt_div_iff_of_pos_right hkBT]
      constructor <;> intro h <;> linarith
    · unfold boltzmannWeights
      constructor
      · intro h; rw [h]
      · intro h
        have h1 : Real.exp (-g i / kBT) = Real.exp (-g j / kBT) := by
          have := congrArg (· * boltzmannPartition kBT g) h
          rwa [div_mul_cancel₀ _ (ne_of_gt hZ), div_mul_cancel₀ _ (ne_of_gt hZ)] at this
        have h2 := Real.exp_injective h1
        have h3 := congrArg (· * kBT) h2
        rw [div_mul_cancel₀ _ (ne_of_gt hkBT), div_mul_cancel₀ _ (ne_of_gt hkBT)] at h3
        linarith
  · intro N hN kBT hkBT g_unsolv dg_sol
    constructor
    · intro heq i j
      have hratio1 := boltzmannWeights_ratio hN kBT (fun k => g_unsolv k + dg_sol k) i j
      have hratio2 := boltzmannWeights_ratio hN kBT dg_sol i j
      rw [heq] at hratio1
      have hexp : Real.exp (-((g_unsolv i + dg_sol i) - (g_unsolv j + dg_sol j)) / kBT) =
          Real.exp (-(dg_sol i - dg_sol j) / kBT) := hratio1.symm.trans hratio2
      have harg := Real.exp_injective hexp
      have hmul := congrArg (· * kBT) harg
      rw [div_mul_cancel₀ _ (ne_of_gt hkBT), div_mul_cancel₀ _ (ne_of_gt hkBT)] at hmul
      linarith
    · intro hconst
      have h0 : Fin N := ⟨0, hN⟩
      have hfun : (fun i => g_unsolv i + dg_sol i) = (fun i => dg_sol i + g_unsolv h0) := by
        funext i
        rw [hconst i h0]
        ring
      rw [hfun]
      exact boltzmannWeights_translate kBT (g_unsolv h0) dg_sol
  · intro N hN kBT _hkBT α β vEL_f vVdW_f vEL_p vVdW_p
    have hshift :
        poseBindEnergies α β vEL_f vVdW_f vEL_p vVdW_p =
          fun i => poseSolvEnergies α β vEL_p vVdW_p i +
            (-lieSolvationFreeEnergy α β vEL_f vVdW_f) := by
      funext i
      unfold poseBindEnergies poseSolvEnergies lieBindingFreeEnergy lieSolvationFreeEnergy
      ring
    have hweq :
        boltzmannWeights kBT (poseSolvEnergies α β vEL_p vVdW_p) =
          boltzmannWeights kBT (poseBindEnergies α β vEL_f vVdW_f vEL_p vVdW_p) := by
      rw [hshift, boltzmannWeights_translate]
    refine ⟨hweq, ?_⟩
    unfold multiModeLIEBinding boltzmannMeanEnergy
    dsimp only
    rw [← hweq]
    set w := boltzmannWeights kBT (poseSolvEnergies α β vEL_p vVdW_p)
    have hw_sum : ∑ i : Fin N, w i = 1 := (boltzmannWeights_isStrictProbDist hN kBT _).2
    unfold lieBindingFreeEnergy multiModeEnergyAvg poseBindEnergies
    simp only [lieBindingFreeEnergy]
    have hrhs :
        ∑ i : Fin N, w i * (β * (vEL_p i - vEL_f) + α * (vVdW_p i - vVdW_f)) =
          β * (∑ i : Fin N, w i * vEL_p i) - β * vEL_f * (∑ i : Fin N, w i) +
            α * (∑ i : Fin N, w i * vVdW_p i) - α * vVdW_f * (∑ i : Fin N, w i) := by
      have hterm :
          ∀ i : Fin N,
            w i * (β * (vEL_p i - vEL_f) + α * (vVdW_p i - vVdW_f)) =
              β * (w i * vEL_p i) - β * vEL_f * w i + (α * (w i * vVdW_p i) - α * vVdW_f * w i) := by
        intro i; ring
      have h1 := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i)
      rw [h1]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [hrhs, hw_sum]
    ring

/-! ### Theorem Suite 3: Exact Multi-State Free Energy (Eq. 4), Bounds & Strict Jensen Inequality -/

/-- **Suite 3 (`Eq. 4`; `sec2.1`)**:
    Proves exact translation invariance, sharp min/max bounds, coordinate monotonicity, and the
    exact strict Jensen inequality `Delta G_AB <= sum_i p_i Delta G_AB^i` (with equality iff all
    pose free energies are equal) for Eq. (4) `Delta G_AB = -k_B T ln sum_i p_i exp(-Delta G_i / k_B T)`,
    together with sharp `min_i g_i - k_B T ln N` and `min_i g_i` bounds and degenerate-pose limit
    for the disjoint-basin binding free energy `F_sum(g) = -k_B T ln sum_i exp(-g_i / k_B T)`. -/
theorem solution_exact_multistate_free_energy_bounds_and_jensen :
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (p dg : Fin N → ℝ) (c : ℝ),
      isProbDist p →
      weightedFreeEnergy kBT p (fun i => dg i + c) = weightedFreeEnergy kBT p dg + c) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (p dg : Fin N → ℝ) (m M : ℝ),
      isProbDist p → (∀ i, m ≤ dg i) → (∀ i, dg i ≤ M) →
      m ≤ weightedFreeEnergy kBT p dg ∧ weightedFreeEnergy kBT p dg ≤ M) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (p dg1 dg2 : Fin N → ℝ),
      isProbDist p → (∀ i, dg1 i ≤ dg2 i) →
      weightedFreeEnergy kBT p dg1 ≤ weightedFreeEnergy kBT p dg2) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (p dg : Fin N → ℝ),
      isStrictProbDist p →
      weightedFreeEnergy kBT p dg ≤ ∑ i : Fin N, p i * dg i ∧
      (weightedFreeEnergy kBT p dg = ∑ i : Fin N, p i * dg i ↔ ∀ i j : Fin N, dg i = dg j)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g : Fin N → ℝ) (c m M : ℝ),
      freeEnergySum kBT (fun i => g i + c) = freeEnergySum kBT g + c ∧
      ((∀ i, m ≤ g i) → m - kBT * Real.log (N : ℝ) ≤ freeEnergySum kBT g) ∧
      ((∀ i, g i ≤ M) → freeEnergySum kBT g ≤ M - kBT * Real.log (N : ℝ)) ∧
      (∀ i0 : Fin N, freeEnergySum kBT g ≤ g i0) ∧
      (2 ≤ N → ∀ i0 : Fin N, freeEnergySum kBT g < g i0)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g0 : ℝ),
      freeEnergySum kBT (fun _ : Fin N => g0) = g0 - kBT * Real.log (N : ℝ) ∧
      boltzmannMeanEnergy kBT (fun _ : Fin N => g0) = g0 ∧
      freeEnergyEq4Uniform kBT (fun _ : Fin N => g0) = g0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N _hN kBT hkBT p dg c hp
    have hsum_pos : 0 < ∑ i : Fin N, p i * Real.exp (-dg i / kBT) := by
      have hex : ∃ i0 : Fin N, 0 < p i0 := by
        by_contra h
        push Not at h
        have hzero : ∑ i : Fin N, p i = 0 :=
          Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hp.1 i)
        linarith [hp.2]
      obtain ⟨i0, hi0⟩ := hex
      exact Finset.sum_lt_sum
        (fun i _ => mul_nonneg (hp.1 i) (le_of_lt (Real.exp_pos _)))
        ⟨i0, Finset.mem_univ i0, mul_pos hi0 (Real.exp_pos _)⟩ |> fun h => by simpa using h
    unfold weightedFreeEnergy
    have hfac :
        ∑ i : Fin N, p i * Real.exp (-(dg i + c) / kBT) =
          Real.exp (-c / kBT) * ∑ i : Fin N, p i * Real.exp (-dg i / kBT) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp : Real.exp (-(dg i + c) / kBT) = Real.exp (-c / kBT) * Real.exp (-dg i / kBT) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hsum_pos), Real.log_exp]
    have hk_ne : kBT ≠ 0 := ne_of_gt hkBT
    field_simp [hk_ne]
    ring
  · intro N _hN kBT hkBT p dg m M hp hm hM
    have hS_pos : 0 < ∑ i : Fin N, p i * Real.exp (-dg i / kBT) := by
      have hge : Real.exp (-M / kBT) ≤ ∑ i : Fin N, p i * Real.exp (-dg i / kBT) := by
        calc
          Real.exp (-M / kBT) = (∑ i : Fin N, p i) * Real.exp (-M / kBT) := by rw [hp.2, one_mul]
          _ = ∑ i : Fin N, p i * Real.exp (-M / kBT) := by rw [Finset.sum_mul]
          _ ≤ ∑ i : Fin N, p i * Real.exp (-dg i / kBT) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hM i]) (le_of_lt hkBT)))
                (hp.1 i)
      exact lt_of_lt_of_le (Real.exp_pos _) hge
    have hle_m : ∑ i : Fin N, p i * Real.exp (-dg i / kBT) ≤ Real.exp (-m / kBT) := by
      calc
        ∑ i : Fin N, p i * Real.exp (-dg i / kBT) ≤ ∑ i : Fin N, p i * Real.exp (-m / kBT) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hm i]) (le_of_lt hkBT)))
              (hp.1 i)
        _ = (∑ i : Fin N, p i) * Real.exp (-m / kBT) := by rw [← Finset.sum_mul]
        _ = Real.exp (-m / kBT) := by rw [hp.2, one_mul]
    have hge_M : Real.exp (-M / kBT) ≤ ∑ i : Fin N, p i * Real.exp (-dg i / kBT) := by
      calc
        Real.exp (-M / kBT) = (∑ i : Fin N, p i) * Real.exp (-M / kBT) := by rw [hp.2, one_mul]
        _ = ∑ i : Fin N, p i * Real.exp (-M / kBT) := by rw [Finset.sum_mul]
        _ ≤ ∑ i : Fin N, p i * Real.exp (-dg i / kBT) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hM i]) (le_of_lt hkBT)))
              (hp.1 i)
    unfold weightedFreeEnergy
    have hk_ne : kBT ≠ 0 := ne_of_gt hkBT
    constructor
    · have hlog : Real.log (∑ i : Fin N, p i * Real.exp (-dg i / kBT)) ≤ -m / kBT := by
        calc
          Real.log (∑ i : Fin N, p i * Real.exp (-dg i / kBT)) ≤ Real.log (Real.exp (-m / kBT)) :=
            Real.log_le_log hS_pos hle_m
          _ = -m / kBT := Real.log_exp _
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hkBT)
      have hcancel : kBT * (-m / kBT) = -m := by field_simp [hk_ne]
      linarith
    · have hlog : -M / kBT ≤ Real.log (∑ i : Fin N, p i * Real.exp (-dg i / kBT)) := by
        calc
          -M / kBT = Real.log (Real.exp (-M / kBT)) := (Real.log_exp _).symm
          _ ≤ Real.log (∑ i : Fin N, p i * Real.exp (-dg i / kBT)) :=
            Real.log_le_log (Real.exp_pos _) hge_M
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hkBT)
      have hcancel : kBT * (-M / kBT) = -M := by field_simp [hk_ne]
      linarith
  · intro N _hN kBT hkBT p dg1 dg2 hp hle
    have hS2_pos : 0 < ∑ i : Fin N, p i * Real.exp (-dg2 i / kBT) := by
      have hex : ∃ i0 : Fin N, 0 < p i0 := by
        by_contra h; push Not at h
        have hzero : ∑ i : Fin N, p i = 0 :=
          Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hp.1 i)
        linarith [hp.2]
      obtain ⟨i0, hi0⟩ := hex
      exact Finset.sum_lt_sum
        (fun i _ => mul_nonneg (hp.1 i) (le_of_lt (Real.exp_pos _)))
        ⟨i0, Finset.mem_univ i0, mul_pos hi0 (Real.exp_pos _)⟩ |> fun h => by simpa using h
    have hsum_le : ∑ i : Fin N, p i * Real.exp (-dg2 i / kBT) ≤
        ∑ i : Fin N, p i * Real.exp (-dg1 i / kBT) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hle i]) (le_of_lt hkBT)))
          (hp.1 i)
    unfold weightedFreeEnergy
    have hlog := Real.log_le_log hS2_pos hsum_le
    nlinarith
  · intro N hN kBT hkBT p dg hp
    set μ := ∑ i : Fin N, p i * dg i
    set S := ∑ i : Fin N, p i * Real.exp (-(dg i - μ) / kBT)
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun i _ => mul_pos (hp.1 i) (Real.exp_pos _)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hsum_u : ∑ i : Fin N, p i * (-(dg i - μ) / kBT) = 0 := by
      have h1 :
          ∑ i : Fin N, p i * (-(dg i - μ) / kBT) =
            -(1 / kBT) * ((∑ i : Fin N, p i * dg i) - μ * (∑ i : Fin N, p i)) := by
        have hterm :
            ∀ i : Fin N, p i * (-(dg i - μ) / kBT) =
              -(1 / kBT) * (p i * dg i - μ * p i) := by
          intro i; ring
        have hc := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i)
        rw [hc, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, hp.2, mul_one]
      dsimp [μ]
      ring
    have hS_ge_one : 1 ≤ S := by
      have hlin : ∑ i : Fin N, p i * (1 + -(dg i - μ) / kBT) ≤ S :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(dg i - μ) / kBT)])
            (le_of_lt (hp.1 i))
      have heval : ∑ i : Fin N, p i * (1 + -(dg i - μ) / kBT) = 1 := by
        have hterm : ∀ i : Fin N, p i * (1 + -(dg i - μ) / kBT) = p i + p i * (-(dg i - μ) / kBT) := by
          intro i; ring
        simp_rw [hterm, Finset.sum_add_distrib]
        rw [hp.2, hsum_u, add_zero]
      linarith
    have hshift : weightedFreeEnergy kBT p dg = μ - kBT * Real.log S := by
      have hfac :
          ∑ i : Fin N, p i * Real.exp (-dg i / kBT) = Real.exp (-μ / kBT) * S := by
        dsimp [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hexp : Real.exp (-dg i / kBT) = Real.exp (-μ / kBT) * Real.exp (-(dg i - μ) / kBT) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      unfold weightedFreeEnergy
      rw [hfac, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hS_pos), Real.log_exp]
      have hk_ne : kBT ≠ 0 := ne_of_gt hkBT
      field_simp [hk_ne]
      ring
    constructor
    · rw [hshift]
      have hlog : 0 ≤ Real.log S := Real.log_nonneg hS_ge_one
      nlinarith
    · rw [hshift]
      constructor
      · intro heq i j
        have hlog0 : Real.log S = 0 := by nlinarith
        have hS1 : S = 1 := by
          have := congrArg Real.exp hlog0
          rwa [Real.exp_log hS_pos, Real.exp_zero] at this
        have hall : ∀ k : Fin N, dg k = μ := by
          intro k
          by_contra hne
          have hu_ne : -(dg k - μ) / kBT ≠ 0 :=
            div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hne)) (ne_of_gt hkBT)
          have hstrict :
              ∑ r : Fin N, p r * (1 + -(dg r - μ) / kBT) < S :=
            Finset.sum_lt_sum
              (fun r _ =>
                mul_le_mul_of_nonneg_left
                  (by linarith [Real.add_one_le_exp (-(dg r - μ) / kBT)])
                  (le_of_lt (hp.1 r)))
              ⟨k, Finset.mem_univ k,
                mul_lt_mul_of_pos_left
                  (by linarith [Real.add_one_lt_exp hu_ne])
                  (hp.1 k)⟩
          have heval : ∑ r : Fin N, p r * (1 + -(dg r - μ) / kBT) = 1 := by
            have hterm : ∀ r : Fin N, p r * (1 + -(dg r - μ) / kBT) = p r + p r * (-(dg r - μ) / kBT) := by
              intro r; ring
            simp_rw [hterm, Finset.sum_add_distrib]
            rw [hp.2, hsum_u, add_zero]
          linarith
        exact (hall i).trans (hall j).symm
      · intro hconst
        have h0 : Fin N := ⟨0, hN⟩
        have hμ : μ = dg h0 := by
          dsimp [μ]
          have hterm : ∀ i : Fin N, p i * dg i = p i * dg h0 := fun i => by rw [hconst i h0]
          simp_rw [hterm, ← Finset.sum_mul, hp.2, one_mul]
        have hS1 : S = 1 := by
          dsimp [S]
          have hterm : ∀ i : Fin N, p i * Real.exp (-(dg i - μ) / kBT) = p i := by
            intro i; rw [hconst i h0, hμ]; simp
          simp_rw [hterm, hp.2]
        rw [hS1, Real.log_one]; ring
  · intro N hN kBT hkBT g c m M
    have hZ : 0 < boltzmannPartition kBT g := boltzmannPartition_pos hN kBT g
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hk_ne : kBT ≠ 0 := ne_of_gt hkBT
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold freeEnergySum
      rw [boltzmannPartition_translate,
        Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ), Real.log_exp]
      field_simp [hk_ne]
      ring
    · intro hm
      have hZ_le : boltzmannPartition kBT g ≤ (N : ℝ) * Real.exp (-m / kBT) := by
        unfold boltzmannPartition
        calc
          ∑ i : Fin N, Real.exp (-g i / kBT) ≤ ∑ _i : Fin N, Real.exp (-m / kBT) :=
            Finset.sum_le_sum fun i _ =>
              Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hm i]) (le_of_lt hkBT))
          _ = (N : ℝ) * Real.exp (-m / kBT) := by simp
      have hlog : Real.log (boltzmannPartition kBT g) ≤ Real.log (N : ℝ) + (-m / kBT) := by
        calc
          Real.log (boltzmannPartition kBT g) ≤ Real.log ((N : ℝ) * Real.exp (-m / kBT)) :=
            Real.log_le_log hZ hZ_le
          _ = Real.log (N : ℝ) + (-m / kBT) := by
            rw [Real.log_mul (ne_of_gt hNr) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      unfold freeEnergySum
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hkBT)
      have hcancel : kBT * (-m / kBT) = -m := by field_simp [hk_ne]
      nlinarith
    · intro hM
      have hZ_ge : (N : ℝ) * Real.exp (-M / kBT) ≤ boltzmannPartition kBT g := by
        unfold boltzmannPartition
        calc
          (N : ℝ) * Real.exp (-M / kBT) = ∑ _i : Fin N, Real.exp (-M / kBT) := by simp
          _ ≤ ∑ i : Fin N, Real.exp (-g i / kBT) :=
            Finset.sum_le_sum fun i _ =>
              Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hM i]) (le_of_lt hkBT))
      have hlog : Real.log (N : ℝ) + (-M / kBT) ≤ Real.log (boltzmannPartition kBT g) := by
        calc
          Real.log (N : ℝ) + (-M / kBT) = Real.log ((N : ℝ) * Real.exp (-M / kBT)) := by
            rw [Real.log_mul (ne_of_gt hNr) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
          _ ≤ Real.log (boltzmannPartition kBT g) :=
            Real.log_le_log (mul_pos hNr (Real.exp_pos _)) hZ_ge
      unfold freeEnergySum
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hkBT)
      have hcancel : kBT * (-M / kBT) = -M := by field_simp [hk_ne]
      nlinarith
    · intro i0
      have hle : Real.exp (-g i0 / kBT) ≤ boltzmannPartition kBT g := by
        unfold boltzmannPartition
        exact Finset.single_le_sum (f := fun i => Real.exp (-g i / kBT))
          (fun i _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i0)
      have hlog : -g i0 / kBT ≤ Real.log (boltzmannPartition kBT g) := by
        calc
          -g i0 / kBT = Real.log (Real.exp (-g i0 / kBT)) := (Real.log_exp _).symm
          _ ≤ Real.log (boltzmannPartition kBT g) := Real.log_le_log (Real.exp_pos _) hle
      unfold freeEnergySum
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hkBT)
      have hcancel : kBT * (-g i0 / kBT) = -g i0 := by field_simp [hk_ne]
      linarith
    · intro hN2 i0
      have hex : ∃ j0 : Fin N, j0 ≠ i0 := by
        by_cases hi : i0.val = 0
        · refine ⟨⟨1, by omega⟩, fun h => by have hval := congrArg Fin.val h; dsimp at hval; omega⟩
        · refine ⟨⟨0, hN⟩, fun h => by have hval := congrArg Fin.val h; dsimp at hval; omega⟩
      obtain ⟨j0, hj0⟩ := hex
      have hlt : Real.exp (-g i0 / kBT) < boltzmannPartition kBT g := by
        unfold boltzmannPartition
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : 0 < ∑ k ∈ Finset.univ.erase i0, Real.exp (-g k / kBT) :=
          Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨j0, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ _⟩⟩
        linarith
      have hlog : -g i0 / kBT < Real.log (boltzmannPartition kBT g) := by
        calc
          -g i0 / kBT = Real.log (Real.exp (-g i0 / kBT)) := (Real.log_exp _).symm
          _ < Real.log (boltzmannPartition kBT g) := Real.log_lt_log (Real.exp_pos _) hlt
      unfold freeEnergySum
      have hmul := mul_lt_mul_of_pos_left hlog hkBT
      have hcancel : kBT * (-g i0 / kBT) = -g i0 := by field_simp [hk_ne]
      linarith
  · intro N hN kBT hkBT g0
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hk_ne : kBT ≠ 0 := ne_of_gt hkBT
    refine ⟨?_, ?_, ?_⟩
    · unfold freeEnergySum boltzmannPartition
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.log_mul (ne_of_gt hNr) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
      field_simp [hk_ne]
      ring
    · unfold boltzmannMeanEnergy
      have hw := (boltzmannWeights_isStrictProbDist hN kBT (fun _ : Fin N => g0)).2
      rw [← Finset.sum_mul, hw, one_mul]
    · unfold freeEnergyEq4Uniform weightedFreeEnergy uniformDist
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcancel : (N : ℝ) * ((N : ℝ)⁻¹ * Real.exp (-g0 / kBT)) = Real.exp (-g0 / kBT) := by
        field_simp [ne_of_gt hNr]
      rw [hcancel, Real.log_exp]
      field_simp [hk_ne]

/-! ### Theorem Suite 4: Gibbs-Bogoliubov Variational Identity & Verbatim Erratum 1 -/

/-- **Suite 4 (`Eqs. 1, 4-8`; `sec2.1` — Verbatim Erratum / Theoretical Gap 1)**:
    Proves Gibbs' inequality, the exact Gibbs-Bogoliubov / Donsker-Varadhan variational free-energy
    identity `sum q_i g_i - k_B T H(q) = F_sum(g) + k_B T D_KL(q || W)` with unique minimizer `q = W`,
    and **Verbatim Erratum 1**:
    1. Substituting Eqs. (7)-(8) into Eq. (1) drops the exact conformational entropy term
       `k_B T H(W) > 0` (strictly positive for every `N >= 2`) relative to exact disjoint-basin
       binding free energy `F_sum(g) = -k_B T ln sum_i exp(-g_i / k_B T)`.
    2. Evaluating Eq. (4) literally for `A = solvated -> B = unsolvated` (`[i]^A = W_i`, `dg_i = -g_i`)
       yields `-F_Eq4(g)` where `F_Eq4(g) = -k_B T ln ((1/N) sum_i exp(-g_i / k_B T))`, which differs
       from linear Boltzmann-weighted LIE `F_avg(g)` by `+k_B T D_KL(W || U_N) >= 0`.
    3. Exact 4-way statistical-mechanical hierarchy & KL decomposition:
       `F_sum(g) < F_avg(g) <= F_Eq4(g) <= F_unif(g)` (for `N >= 2`, with strict `<` on the last
       two inequalities whenever `g` is non-constant). -/
theorem solution_gibbs_bogoliubov_variational_and_erratum1 :
    (∀ {N : ℕ} (p q : Fin N → ℝ),
      isProbDist p → isStrictProbDist q →
      0 ≤ klDiv p q ∧ (klDiv p q = 0 ↔ p = q)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g q : Fin N → ℝ),
      isProbDist q →
      variationalFreeEnergy kBT g q = freeEnergySum kBT g + kBT * klDiv q (boltzmannWeights kBT g) ∧
      freeEnergySum kBT g ≤ variationalFreeEnergy kBT g q ∧
      (variationalFreeEnergy kBT g q = freeEnergySum kBT g ↔ q = boltzmannWeights kBT g)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g : Fin N → ℝ),
      boltzmannMeanEnergy kBT g - freeEnergySum kBT g =
        kBT * shannonEntropy (boltzmannWeights kBT g) ∧
      0 ≤ shannonEntropy (boltzmannWeights kBT g) ∧
      shannonEntropy (boltzmannWeights kBT g) ≤ Real.log (N : ℝ) ∧
      (2 ≤ N → 0 < shannonEntropy (boltzmannWeights kBT g) ∧
        freeEnergySum kBT g < boltzmannMeanEnergy kBT g)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g : Fin N → ℝ),
      weightedFreeEnergy kBT (boltzmannWeights kBT g) (fun i => -g i) =
        -freeEnergyEq4Uniform kBT g) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g : Fin N → ℝ),
      freeEnergyEq4Uniform kBT g - freeEnergySum kBT g = kBT * Real.log (N : ℝ) ∧
      freeEnergyEq4Uniform kBT g - boltzmannMeanEnergy kBT g =
        kBT * klDiv (boltzmannWeights kBT g) (uniformDist N) ∧
      uniformMeanEnergy g - freeEnergyEq4Uniform kBT g =
        kBT * klDiv (uniformDist N) (boltzmannWeights kBT g) ∧
      freeEnergySum kBT g ≤ boltzmannMeanEnergy kBT g ∧
      boltzmannMeanEnergy kBT g ≤ freeEnergyEq4Uniform kBT g ∧
      freeEnergyEq4Uniform kBT g ≤ uniformMeanEnergy g ∧
      ((∃ i j : Fin N, g i ≠ g j) →
        boltzmannMeanEnergy kBT g < freeEnergyEq4Uniform kBT g ∧
        freeEnergyEq4Uniform kBT g < uniformMeanEnergy g)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N p q hp hq
    exact ⟨klDiv_nonneg_of_prob hp hq, klDiv_eq_zero_iff hp hq⟩
  · intro N hN kBT hkBT g q hq
    have hvar := variational_identity_aux hN hkBT g q hq
    have hW := boltzmannWeights_isStrictProbDist hN kBT g
    have hkl_nonneg := klDiv_nonneg_of_prob hq hW
    refine ⟨hvar, ?_, ?_⟩
    · nlinarith
    · rw [hvar]
      constructor
      · intro h
        have hkl0 : klDiv q (boltzmannWeights kBT g) = 0 := by nlinarith
        exact (klDiv_eq_zero_iff hq hW).mp hkl0
      · intro h
        rw [h, klDiv_self_zero]; ring
  · intro N hN kBT hkBT g
    have hW_st := boltzmannWeights_isStrictProbDist hN kBT g
    have hW_p := boltzmannWeights_isProbDist hN kBT g
    have hU := uniformDist_isStrictProbDist hN
    have hvar := variational_identity_aux hN hkBT g (boltzmannWeights kBT g) hW_p
    rw [klDiv_self_zero, mul_zero, add_zero] at hvar
    have hgap : boltzmannMeanEnergy kBT g - freeEnergySum kBT g =
        kBT * shannonEntropy (boltzmannWeights kBT g) := by
      unfold variationalFreeEnergy at hvar
      unfold boltzmannMeanEnergy
      linarith
    have hH_le : shannonEntropy (boltzmannWeights kBT g) ≤ Real.log (N : ℝ) := by
      have hkl_ge := klDiv_nonneg_of_prob hW_p hU
      have hrel :
          klDiv (boltzmannWeights kBT g) (uniformDist N) =
            Real.log (N : ℝ) - shannonEntropy (boltzmannWeights kBT g) := by
        unfold klDiv shannonEntropy negMulLog uniformDist
        have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hterm :
            ∀ i : Fin N,
              (if boltzmannWeights kBT g i ≤ 0 then 0
                else boltzmannWeights kBT g i * Real.log (boltzmannWeights kBT g i / (N : ℝ)⁻¹)) =
                boltzmannWeights kBT g i * Real.log (N : ℝ) -
                  (if boltzmannWeights kBT g i ≤ 0 then 0
                    else -boltzmannWeights kBT g i * Real.log (boltzmannWeights kBT g i)) := by
          intro i
          have hpos := hW_st.1 i
          rw [if_neg (not_le.mpr hpos), if_neg (not_le.mpr hpos),
            Real.log_div (ne_of_gt hpos) (inv_ne_zero (ne_of_gt hNr)), Real.log_inv]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hW_st.2, one_mul]
      linarith
    have hH_nonneg : 0 ≤ shannonEntropy (boltzmannWeights kBT g) := by
      unfold shannonEntropy negMulLog
      refine Finset.sum_nonneg fun i _ => ?_
      have hpos := hW_st.1 i
      rw [if_neg (not_le.mpr hpos)]
      have hle1 : boltzmannWeights kBT g i ≤ 1 := by
        calc
          boltzmannWeights kBT g i ≤ ∑ j : Fin N, boltzmannWeights kBT g j :=
            Finset.single_le_sum (fun j _ => le_of_lt (hW_st.1 j)) (Finset.mem_univ i)
          _ = 1 := hW_st.2
      have hlog_le : Real.log (boltzmannWeights kBT g i) ≤ 0 := Real.log_nonpos (le_of_lt hpos) hle1
      nlinarith
    refine ⟨hgap, hH_nonneg, hH_le, ?_⟩
    intro hN2
    have hH_pos : 0 < shannonEntropy (boltzmannWeights kBT g) := by
      unfold shannonEntropy negMulLog
      refine Finset.sum_pos (fun i _ => ?_) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      have hpos := hW_st.1 i
      have hlt1 := boltzmannWeights_lt_one hN2 kBT g i
      rw [if_neg (not_le.mpr hpos)]
      have hlog_neg : Real.log (boltzmannWeights kBT g i) < 0 := Real.log_neg hpos hlt1
      nlinarith
    exact ⟨hH_pos, by nlinarith⟩
  · intro N hN kBT hkBT g
    have hZ : 0 < boltzmannPartition kBT g := boltzmannPartition_pos hN kBT g
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    unfold freeEnergyEq4Uniform weightedFreeEnergy boltzmannWeights uniformDist
    have hsum1 :
        ∑ i : Fin N,
          Real.exp (-g i / kBT) / boltzmannPartition kBT g * Real.exp (-(-g i) / kBT) =
          (N : ℝ) / boltzmannPartition kBT g := by
      have hterm :
          ∀ i : Fin N,
            Real.exp (-g i / kBT) / boltzmannPartition kBT g * Real.exp (-(-g i) / kBT) =
              1 / boltzmannPartition kBT g := by
        intro i
        have hprod : Real.exp (-g i / kBT) * Real.exp (-(-g i) / kBT) = 1 := by
          rw [← Real.exp_add]
          have : -g i / kBT + -(-g i) / kBT = 0 := by ring
          rw [this, Real.exp_zero]
        calc
          Real.exp (-g i / kBT) / boltzmannPartition kBT g * Real.exp (-(-g i) / kBT) =
              (Real.exp (-g i / kBT) * Real.exp (-(-g i) / kBT)) / boltzmannPartition kBT g := by ring
          _ = 1 / boltzmannPartition kBT g := by rw [hprod]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hsum2 :
        ∑ i : Fin N, (N : ℝ)⁻¹ * Real.exp (-g i / kBT) = boltzmannPartition kBT g / (N : ℝ) := by
      rw [← Finset.mul_sum]
      unfold boltzmannPartition
      ring
    rw [hsum1, hsum2, Real.log_div (ne_of_gt hNr) (ne_of_gt hZ),
      Real.log_div (ne_of_gt hZ) (ne_of_gt hNr)]
    ring
  · intro N hN kBT hkBT g
    have hZ : 0 < boltzmannPartition kBT g := boltzmannPartition_pos hN kBT g
    have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hW_st := boltzmannWeights_isStrictProbDist hN kBT g
    have hW_p := boltzmannWeights_isProbDist hN kBT g
    have hU_st := uniformDist_isStrictProbDist hN
    have hU_p : isProbDist (uniformDist N) := ⟨fun i => le_of_lt (hU_st.1 i), hU_st.2⟩
    have hEq4_sum :
        freeEnergyEq4Uniform kBT g - freeEnergySum kBT g = kBT * Real.log (N : ℝ) := by
      unfold freeEnergyEq4Uniform weightedFreeEnergy freeEnergySum uniformDist
      have hfac : ∑ i : Fin N, (N : ℝ)⁻¹ * Real.exp (-g i / kBT) =
          (N : ℝ)⁻¹ * boltzmannPartition kBT g := by
        rw [← Finset.mul_sum]; rfl
      rw [hfac, Real.log_mul (inv_ne_zero (ne_of_gt hNr)) (ne_of_gt hZ), Real.log_inv]
      ring
    have hvarW := variational_identity_aux hN hkBT g (boltzmannWeights kBT g) hW_p
    rw [klDiv_self_zero, mul_zero, add_zero] at hvarW
    have hvarU := variational_identity_aux hN hkBT g (uniformDist N) hU_p
    have hH_U : shannonEntropy (uniformDist N) = Real.log (N : ℝ) := by
      unfold shannonEntropy negMulLog uniformDist
      have hterm :
          ∀ i : Fin N, (if (N : ℝ)⁻¹ ≤ 0 then 0 else -(N : ℝ)⁻¹ * Real.log (N : ℝ)⁻¹) =
            (N : ℝ)⁻¹ * Real.log (N : ℝ) := by
        intro _
        rw [if_neg (not_le.mpr (inv_pos.mpr hNr)), Real.log_inv]
        ring
      rw [Finset.sum_congr rfl fun i _ => hterm i]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hNr]
    have hkl_WU :
        klDiv (boltzmannWeights kBT g) (uniformDist N) =
          Real.log (N : ℝ) - shannonEntropy (boltzmannWeights kBT g) := by
      unfold klDiv shannonEntropy negMulLog uniformDist
      have hterm :
          ∀ i : Fin N,
            (if boltzmannWeights kBT g i ≤ 0 then 0
              else boltzmannWeights kBT g i * Real.log (boltzmannWeights kBT g i / (N : ℝ)⁻¹)) =
              boltzmannWeights kBT g i * Real.log (N : ℝ) -
                (if boltzmannWeights kBT g i ≤ 0 then 0
                  else -boltzmannWeights kBT g i * Real.log (boltzmannWeights kBT g i)) := by
        intro i
        have hpos := hW_st.1 i
        rw [if_neg (not_le.mpr hpos), if_neg (not_le.mpr hpos),
          Real.log_div (ne_of_gt hpos) (inv_ne_zero (ne_of_gt hNr)), Real.log_inv]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hW_st.2, one_mul]
    have hgap1 :
        freeEnergyEq4Uniform kBT g - boltzmannMeanEnergy kBT g =
          kBT * klDiv (boltzmannWeights kBT g) (uniformDist N) := by
      rw [hkl_WU]
      unfold variationalFreeEnergy at hvarW
      unfold boltzmannMeanEnergy
      linarith
    have hgap2 :
        uniformMeanEnergy g - freeEnergyEq4Uniform kBT g =
          kBT * klDiv (uniformDist N) (boltzmannWeights kBT g) := by
      unfold variationalFreeEnergy at hvarU
      rw [hH_U] at hvarU
      have hsumU : ∑ i : Fin N, uniformDist N i * g i = uniformMeanEnergy g := rfl
      rw [hsumU] at hvarU
      linarith
    have hH_nonneg : 0 ≤ shannonEntropy (boltzmannWeights kBT g) := by
      unfold shannonEntropy negMulLog
      refine Finset.sum_nonneg fun i _ => ?_
      have hpos := hW_st.1 i
      rw [if_neg (not_le.mpr hpos)]
      have hle1 : boltzmannWeights kBT g i ≤ 1 := by
        calc
          boltzmannWeights kBT g i ≤ ∑ j : Fin N, boltzmannWeights kBT g j :=
            Finset.single_le_sum (fun j _ => le_of_lt (hW_st.1 j)) (Finset.mem_univ i)
          _ = 1 := hW_st.2
      have hlog_le : Real.log (boltzmannWeights kBT g i) ≤ 0 := Real.log_nonpos (le_of_lt hpos) hle1
      nlinarith
    have hkl1_nn := klDiv_nonneg_of_prob hW_p hU_st
    have hkl2_nn := klDiv_nonneg_of_prob hU_p hW_st
    refine ⟨hEq4_sum, hgap1, hgap2, ?_, ?_, ?_, ?_⟩
    · unfold variationalFreeEnergy at hvarW; unfold boltzmannMeanEnergy; nlinarith
    · nlinarith
    · nlinarith
    · rintro ⟨i0, j0, hne⟩
      have hW_ne_U : boltzmannWeights kBT g ≠ uniformDist N := by
        intro heq
        have h1 : boltzmannWeights kBT g i0 = boltzmannWeights kBT g j0 := by
          rw [heq]; rfl
        have hratio := boltzmannWeights_ratio hN kBT g i0 j0
        rw [h1, div_self (ne_of_gt (hW_st.1 j0))] at hratio
        have harg : -(g i0 - g j0) / kBT = 0 := Real.exp_injective (hratio.symm.trans Real.exp_zero.symm)
        have hmul := congrArg (· * kBT) harg
        rw [div_mul_cancel₀ _ (ne_of_gt hkBT), zero_mul] at hmul
        exact hne (by linarith)
      have hkl1_pos := klDiv_pos_of_ne hW_p hU_st hW_ne_U
      have hkl2_pos := klDiv_pos_of_ne hU_p hW_st hW_ne_U.symm
      exact ⟨by nlinarith, by nlinarith⟩

/-! ### Theorem Suite 5: Free-Energy Derivatives, Strict Concavity, Thermal Entropy & Cooling -/

/-- **Suite 5 (`Eqs. 4-6`; Statistical Thermodynamics)**:
    Proves the exact analytic gradient `d F_sum / d g_k = W_k in (0, 1)`, sharp 1-Lipschitz `l_infty`
    stability `|F_sum(g_1) - F_sum(g_2)| <= ||g_1 - g_2||_infty`, exact concavity gap of `F_sum` in `g`
    via KL divergences (strict concavity whenever `g_1 - g_2` is non-constant), exact inverse-temperature
    cumulant derivatives `d Phi / d beta_T = F_avg` and `d F_avg / d beta_T = -Var_W(g) <= 0`
    (yielding strict cooling monotonicity and strict concavity in `beta_T`), and the fundamental
    thermodynamic entropy identity `d F_sum / d(k_B T) = -H(W) < 0` (for `N >= 2`). -/
theorem solution_free_energy_derivatives_concavity_and_cooling :
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g : Fin N → ℝ) (k : Fin N),
      HasDerivAt (fun x : ℝ => freeEnergySum kBT (Function.update g k x))
        (boltzmannWeights kBT g k) (g k)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g1 g2 : Fin N → ℝ) (M : ℝ),
      0 ≤ M → (∀ i, |g1 i - g2 i| ≤ M) →
      |freeEnergySum kBT g1 - freeEnergySum kBT g2| ≤ M) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (g1 g2 : Fin N → ℝ) (θ : ℝ),
      0 < θ → θ < 1 →
      let m : Fin N → ℝ := fun i => (1 - θ) * g1 i + θ * g2 i
      freeEnergySum kBT m - ((1 - θ) * freeEnergySum kBT g1 + θ * freeEnergySum kBT g2) =
        kBT * ((1 - θ) * klDiv (boltzmannWeights kBT m) (boltzmannWeights kBT g1) +
          θ * klDiv (boltzmannWeights kBT m) (boltzmannWeights kBT g2)) ∧
      (1 - θ) * freeEnergySum kBT g1 + θ * freeEnergySum kBT g2 ≤ freeEnergySum kBT m ∧
      (boltzmannWeights kBT g1 ≠ boltzmannWeights kBT g2 →
        (1 - θ) * freeEnergySum kBT g1 + θ * freeEnergySum kBT g2 < freeEnergySum kBT m)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (g : Fin N → ℝ) (βT : ℝ),
      HasDerivAt (fun b : ℝ => cumulantLogZ b g) (boltzmannMeanBeta βT g) βT ∧
      HasDerivAt (fun b : ℝ => boltzmannMeanBeta b g)
        (-weightedVar (boltzmannWeightsBeta βT g) g) βT ∧
      0 ≤ weightedVar (boltzmannWeightsBeta βT g) g) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (g : Fin N → ℝ) (β1 β2 : ℝ),
      β1 < β2 →
      boltzmannMeanBeta β2 g ≤ boltzmannMeanBeta β1 g ∧
      ((∃ i j : Fin N, g i ≠ g j) → boltzmannMeanBeta β2 g < boltzmannMeanBeta β1 g)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (g : Fin N → ℝ) (β1 β2 θ : ℝ),
      β1 ≠ β2 → 0 < θ → θ < 1 → (∃ i j : Fin N, g i ≠ g j) →
      (1 - θ) * cumulantLogZ β1 g + θ * cumulantLogZ β2 g <
        cumulantLogZ ((1 - θ) * β1 + θ * β2) g) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (g : Fin N → ℝ) (τ : ℝ),
      0 < τ →
      HasDerivAt (fun t : ℝ => freeEnergySum t g) (-shannonEntropy (boltzmannWeights τ g)) τ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN kBT hkBT g k
    have hZ_pos : 0 < boltzmannPartition kBT g := boltzmannPartition_pos hN kBT g
    have hZ_fun :
        (fun x : ℝ => boltzmannPartition kBT (Function.update g k x)) =
          fun x : ℝ =>
            Real.exp (-x / kBT) + ∑ i ∈ Finset.univ.erase k, Real.exp (-g i / kBT) := by
      funext x
      unfold boltzmannPartition
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    have hexp_d : HasDerivAt (fun x : ℝ => Real.exp (-x / kBT))
        (Real.exp (-g k / kBT) * (-1 / kBT)) (g k) := by
      have hlin : HasDerivAt (fun x : ℝ => -x / kBT) (-1 / kBT) (g k) := by
        simpa using ((hasDerivAt_id (g k)).neg).div_const kBT
      exact hlin.exp
    have hZ_d : HasDerivAt (fun x : ℝ => boltzmannPartition kBT (Function.update g k x))
        (Real.exp (-g k / kBT) * (-1 / kBT)) (g k) := by
      rw [hZ_fun]
      exact hexp_d.add_const (∑ i ∈ Finset.univ.erase k, Real.exp (-g i / kBT))
    have hval : boltzmannPartition kBT (Function.update g k (g k)) = boltzmannPartition kBT g := by
      simp
    have hlog_d : HasDerivAt (fun x : ℝ => Real.log (boltzmannPartition kBT (Function.update g k x)))
        ((Real.exp (-g k / kBT) * (-1 / kBT)) / boltzmannPartition kBT g) (g k) := by
      have hd := hZ_d.log (by rw [hval]; exact ne_of_gt hZ_pos)
      rwa [hval] at hd
    have hF_d := hlog_d.const_mul (-kBT)
    refine hF_d.congr_deriv ?_
    unfold boltzmannWeights
    have hk_ne : kBT ≠ 0 := ne_of_gt hkBT
    field_simp [hk_ne, ne_of_gt hZ_pos]
  · intro N hN kBT hkBT g1 g2 M _hM hbound
    have hZ1 : 0 < boltzmannPartition kBT g1 := boltzmannPartition_pos hN kBT g1
    have hZ2 : 0 < boltzmannPartition kBT g2 := boltzmannPartition_pos hN kBT g2
    have hle12 : freeEnergySum kBT g1 - freeEnergySum kBT g2 ≤ M := by
      have hZ_le : boltzmannPartition kBT g2 ≤ Real.exp (M / kBT) * boltzmannPartition kBT g1 := by
        unfold boltzmannPartition
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Real.exp_add]
        have hi : g1 i - g2 i ≤ M := (le_abs_self _).trans (hbound i)
        apply Real.exp_le_exp.mpr
        have : -g2 i / kBT ≤ (M - g1 i) / kBT :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hkBT)
        have hring : M / kBT + -g1 i / kBT = (M - g1 i) / kBT := by ring
        linarith
      have hlog : Real.log (boltzmannPartition kBT g2) ≤ M / kBT + Real.log (boltzmannPartition kBT g1) := by
        calc
          Real.log (boltzmannPartition kBT g2) ≤
              Real.log (Real.exp (M / kBT) * boltzmannPartition kBT g1) :=
            Real.log_le_log hZ2 hZ_le
          _ = M / kBT + Real.log (boltzmannPartition kBT g1) := by
            rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ1), Real.log_exp]
      unfold freeEnergySum
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hkBT)
      have hcancel : kBT * (M / kBT) = M := by field_simp [ne_of_gt hkBT]
      linarith
    have hle21 : freeEnergySum kBT g2 - freeEnergySum kBT g1 ≤ M := by
      have hZ_le : boltzmannPartition kBT g1 ≤ Real.exp (M / kBT) * boltzmannPartition kBT g2 := by
        unfold boltzmannPartition
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Real.exp_add]
        have hi : g2 i - g1 i ≤ M := by
          have := (neg_le_abs (g1 i - g2 i)).trans (hbound i)
          linarith
        apply Real.exp_le_exp.mpr
        have : -g1 i / kBT ≤ (M - g2 i) / kBT :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hkBT)
        have hring : M / kBT + -g2 i / kBT = (M - g2 i) / kBT := by ring
        linarith
      have hlog : Real.log (boltzmannPartition kBT g1) ≤ M / kBT + Real.log (boltzmannPartition kBT g2) := by
        calc
          Real.log (boltzmannPartition kBT g1) ≤
              Real.log (Real.exp (M / kBT) * boltzmannPartition kBT g2) :=
            Real.log_le_log hZ1 hZ_le
          _ = M / kBT + Real.log (boltzmannPartition kBT g2) := by
            rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hZ2), Real.log_exp]
      unfold freeEnergySum
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hkBT)
      have hcancel : kBT * (M / kBT) = M := by field_simp [ne_of_gt hkBT]
      linarith
    exact abs_sub_le_iff.mpr ⟨hle12, hle21⟩
  · intro N hN kBT hkBT g1 g2 θ hθ0 hθ1
    dsimp only
    set m : Fin N → ℝ := fun i => (1 - θ) * g1 i + θ * g2 i
    set Wm := boltzmannWeights kBT m
    have hWm_p := boltzmannWeights_isProbDist hN kBT m
    have hW1_st := boltzmannWeights_isStrictProbDist hN kBT g1
    have hW2_st := boltzmannWeights_isStrictProbDist hN kBT g2
    have hvar_m := variational_identity_aux hN hkBT m Wm hWm_p
    rw [klDiv_self_zero, mul_zero, add_zero] at hvar_m
    have hvar_1 := variational_identity_aux hN hkBT g1 Wm hWm_p
    have hvar_2 := variational_identity_aux hN hkBT g2 Wm hWm_p
    have hlin :
        variationalFreeEnergy kBT m Wm =
          (1 - θ) * variationalFreeEnergy kBT g1 Wm + θ * variationalFreeEnergy kBT g2 Wm := by
      unfold variationalFreeEnergy
      have hsum :
          ∑ i : Fin N, Wm i * m i =
            (1 - θ) * (∑ i : Fin N, Wm i * g1 i) + θ * (∑ i : Fin N, Wm i * g2 i) := by
        dsimp [m]
        have hterm : ∀ i : Fin N, Wm i * ((1 - θ) * g1 i + θ * g2 i) =
            (1 - θ) * (Wm i * g1 i) + θ * (Wm i * g2 i) := fun i => by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum]
      ring
    have hgap :
        freeEnergySum kBT m - ((1 - θ) * freeEnergySum kBT g1 + θ * freeEnergySum kBT g2) =
          kBT * ((1 - θ) * klDiv Wm (boltzmannWeights kBT g1) +
            θ * klDiv Wm (boltzmannWeights kBT g2)) := by
      rw [← hvar_m, hlin, hvar_1, hvar_2]
      ring
    have hkl1_nn := klDiv_nonneg_of_prob hWm_p hW1_st
    have hkl2_nn := klDiv_nonneg_of_prob hWm_p hW2_st
    have hterm1_nn : 0 ≤ (1 - θ) * klDiv Wm (boltzmannWeights kBT g1) :=
      mul_nonneg (by linarith) hkl1_nn
    have hterm2_nn : 0 ≤ θ * klDiv Wm (boltzmannWeights kBT g2) :=
      mul_nonneg (le_of_lt hθ0) hkl2_nn
    refine ⟨hgap, by nlinarith, ?_⟩
    intro hne
    have hdisj : Wm ≠ boltzmannWeights kBT g1 ∨ Wm ≠ boltzmannWeights kBT g2 := by
      by_cases h1 : Wm = boltzmannWeights kBT g1
      · right; intro h2; exact hne (h1.symm.trans h2)
      · left; exact h1
    rcases hdisj with hne1 | hne2
    · have hpos := klDiv_pos_of_ne hWm_p hW1_st hne1
      have hpos1 : 0 < (1 - θ) * klDiv Wm (boltzmannWeights kBT g1) :=
        mul_pos (by linarith) hpos
      nlinarith
    · have hpos := klDiv_pos_of_ne hWm_p hW2_st hne2
      have hpos2 : 0 < θ * klDiv Wm (boltzmannWeights kBT g2) :=
        mul_pos hθ0 hpos
      nlinarith
  · intro N hN g βT
    have hZ_pos : 0 < ∑ i : Fin N, Real.exp (-βT * g i) :=
      Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hZ_ne : ∑ i : Fin N, Real.exp (-βT * g i) ≠ 0 := ne_of_gt hZ_pos
    have hd_cum : HasDerivAt (fun b : ℝ => cumulantLogZ b g) (boltzmannMeanBeta βT g) βT := by
      have hterm : ∀ i : Fin N,
          HasDerivAt (fun b : ℝ => Real.exp (-b * g i)) (Real.exp (-βT * g i) * (-g i)) βT := by
        intro i
        have hlin : HasDerivAt (fun b : ℝ => -b * g i) (-1 * g i) βT :=
          ((hasDerivAt_id βT).neg).mul_const (g i)
        simpa using hlin.exp
      have hZ_d : HasDerivAt (fun b : ℝ => ∑ i : Fin N, Real.exp (-b * g i))
          (∑ i : Fin N, Real.exp (-βT * g i) * (-g i)) βT :=
        HasDerivAt.fun_sum fun i _ => hterm i
      have hneg := (hZ_d.log hZ_ne).neg
      refine hneg.congr_deriv ?_
      unfold boltzmannMeanBeta boltzmannWeightsBeta
      rw [← neg_div, ← Finset.sum_neg_distrib]
      have hnum : ∑ i : Fin N, -(Real.exp (-βT * g i) * (-g i)) =
          ∑ i : Fin N, Real.exp (-βT * g i) * g i :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [hnum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hd_mean : HasDerivAt (fun b : ℝ => boltzmannMeanBeta b g)
        (-weightedVar (boltzmannWeightsBeta βT g) g) βT := by
      have hraw := hasDerivAt_boltzmann_avg_linear hN (fun _ => 0) (fun i => -g i) g βT
      have hfun :
          (fun s : ℝ =>
            (∑ i : Fin N, Real.exp (0 + s * -g i) * g i) /
              ∑ i : Fin N, Real.exp (0 + s * -g i)) =
            fun b : ℝ => boltzmannMeanBeta b g := by
        funext s
        unfold boltzmannMeanBeta boltzmannWeightsBeta
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have ha : (0 : ℝ) + s * -g i = -s * g i := by ring
        have hb : ∑ j : Fin N, Real.exp (0 + s * -g j) = ∑ j : Fin N, Real.exp (-s * g j) :=
          Finset.sum_congr rfl fun j _ => by congr 1; ring
        rw [ha, hb]; ring
      rw [hfun] at hraw
      refine hraw.congr_deriv ?_
      have hw :
          (fun i : Fin N =>
              Real.exp (0 + βT * -g i) / ∑ j : Fin N, Real.exp (0 + βT * -g j)) =
            boltzmannWeightsBeta βT g := by
        funext i
        unfold boltzmannWeightsBeta
        have ha : (0 : ℝ) + βT * -g i = -βT * g i := by ring
        have hb : ∑ j : Fin N, Real.exp (0 + βT * -g j) = ∑ j : Fin N, Real.exp (-βT * g j) :=
          Finset.sum_congr rfl fun j _ => by congr 1; ring
        rw [ha, hb]
      rw [hw]
      unfold weightedVar weightedCov
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hneg_sum : ∑ j : Fin N, boltzmannWeightsBeta βT g j * -g j =
          -(∑ j : Fin N, boltzmannWeightsBeta βT g j * g j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hneg_sum]
      ring
    have hw_pos : ∀ i : Fin N, 0 < boltzmannWeightsBeta βT g i := fun i =>
      div_pos (Real.exp_pos _) hZ_pos
    exact ⟨hd_cum, hd_mean, weightedVar_nonneg (fun i => le_of_lt (hw_pos i)) g⟩
  · intro N hN g β1 β2 hlt
    have hd_all : ∀ b : ℝ, HasDerivAt (fun x : ℝ => boltzmannMeanBeta x g)
        (-weightedVar (boltzmannWeightsBeta b g) g) b := by
      intro b
      have hraw := hasDerivAt_boltzmann_avg_linear hN (fun _ => 0) (fun i => -g i) g b
      have hfun :
          (fun s : ℝ =>
            (∑ i : Fin N, Real.exp (0 + s * -g i) * g i) /
              ∑ i : Fin N, Real.exp (0 + s * -g i)) =
            fun x : ℝ => boltzmannMeanBeta x g := by
        funext s
        unfold boltzmannMeanBeta boltzmannWeightsBeta
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have ha : (0 : ℝ) + s * -g i = -s * g i := by ring
        have hb : ∑ j : Fin N, Real.exp (0 + s * -g j) = ∑ j : Fin N, Real.exp (-s * g j) :=
          Finset.sum_congr rfl fun j _ => by congr 1; ring
        rw [ha, hb]; ring
      rw [hfun] at hraw
      refine hraw.congr_deriv ?_
      have hw :
          (fun i : Fin N =>
              Real.exp (0 + b * -g i) / ∑ j : Fin N, Real.exp (0 + b * -g j)) =
            boltzmannWeightsBeta b g := by
        funext i; unfold boltzmannWeightsBeta
        have ha : (0 : ℝ) + b * -g i = -b * g i := by ring
        have hb : ∑ j : Fin N, Real.exp (0 + b * -g j) = ∑ j : Fin N, Real.exp (-b * g j) :=
          Finset.sum_congr rfl fun j _ => by congr 1; ring
        rw [ha, hb]
      rw [hw]
      unfold weightedVar weightedCov
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hneg_sum : ∑ j : Fin N, boltzmannWeightsBeta b g j * -g j =
          -(∑ j : Fin N, boltzmannWeightsBeta b g j * g j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hneg_sum]; ring
    have hcont : ContinuousOn (fun x => boltzmannMeanBeta x g) (Set.Icc β1 β2) := fun x _ =>
      (hd_all x).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun x => boltzmannMeanBeta x g)
      (fun x => -weightedVar (boltzmannWeightsBeta x g) g) hlt hcont (fun x _ => hd_all x)
    have hdiff : boltzmannMeanBeta β2 g - boltzmannMeanBeta β1 g =
        -weightedVar (boltzmannWeightsBeta c g) g * (β2 - β1) := by
      have hne : β2 - β1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      field_simp [hne] at hc
      linarith
    have hw_pos : ∀ i : Fin N, 0 < boltzmannWeightsBeta c g i := fun i =>
      div_pos (Real.exp_pos _)
        (Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
    constructor
    · have hv := weightedVar_nonneg (fun i => le_of_lt (hw_pos i)) g
      nlinarith
    · intro hnc
      have hv := weightedVar_pos_of_nonconst hw_pos g hnc
      nlinarith
  · intro N hN g β1 β2 θ hne hθ0 hθ1 hnc
    -- Reduce directly to `freeEnergySum 1` concavity on `g1 = β1 • g`, `g2 = β2 • g`!
    set g1 : Fin N → ℝ := fun i => β1 * g i
    set g2 : Fin N → ℝ := fun i => β2 * g i
    set m : Fin N → ℝ := fun i => (1 - θ) * g1 i + θ * g2 i
    have hcum1 : cumulantLogZ β1 g = freeEnergySum 1 g1 := by
      unfold cumulantLogZ freeEnergySum boltzmannPartition
      simp only [g1, div_one, one_mul, neg_mul]
    have hcum2 : cumulantLogZ β2 g = freeEnergySum 1 g2 := by
      unfold cumulantLogZ freeEnergySum boltzmannPartition
      simp only [g2, div_one, one_mul, neg_mul]
    have hcumm : cumulantLogZ ((1 - θ) * β1 + θ * β2) g = freeEnergySum 1 m := by
      unfold cumulantLogZ freeEnergySum boltzmannPartition
      simp only [m, g1, g2, div_one, neg_one_mul]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ring
    rw [hcum1, hcum2, hcumm]
    have hW_ne : boltzmannWeights 1 g1 ≠ boltzmannWeights 1 g2 := by
      intro heq
      obtain ⟨i0, j0, hij⟩ := hnc
      have hr1 := boltzmannWeights_ratio hN 1 g1 i0 j0
      have hr2 := boltzmannWeights_ratio hN 1 g2 i0 j0
      rw [heq] at hr1
      have harg := Real.exp_injective (hr1.symm.trans hr2)
      dsimp [g1, g2] at harg
      have : (β1 - β2) * (g i0 - g j0) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hne (sub_eq_zero.mp h1)
      · exact hij (sub_eq_zero.mp h2)
    set Wm := boltzmannWeights 1 m
    have hWm_p := boltzmannWeights_isProbDist hN 1 m
    have hW1_st := boltzmannWeights_isStrictProbDist hN 1 g1
    have hW2_st := boltzmannWeights_isStrictProbDist hN 1 g2
    have hvar_m := variational_identity_aux hN (by norm_num : (0 : ℝ) < 1) m Wm hWm_p
    rw [klDiv_self_zero, mul_zero, add_zero] at hvar_m
    have hvar_1 := variational_identity_aux hN (by norm_num : (0 : ℝ) < 1) g1 Wm hWm_p
    have hvar_2 := variational_identity_aux hN (by norm_num : (0 : ℝ) < 1) g2 Wm hWm_p
    have hlin :
        variationalFreeEnergy 1 m Wm =
          (1 - θ) * variationalFreeEnergy 1 g1 Wm + θ * variationalFreeEnergy 1 g2 Wm := by
      unfold variationalFreeEnergy
      have hsum :
          ∑ i : Fin N, Wm i * m i =
            (1 - θ) * (∑ i : Fin N, Wm i * g1 i) + θ * (∑ i : Fin N, Wm i * g2 i) := by
        dsimp [m]
        have hterm : ∀ i : Fin N, Wm i * ((1 - θ) * g1 i + θ * g2 i) =
            (1 - θ) * (Wm i * g1 i) + θ * (Wm i * g2 i) := fun i => by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum]; ring
    have hgap :
        freeEnergySum 1 m - ((1 - θ) * freeEnergySum 1 g1 + θ * freeEnergySum 1 g2) =
          (1 - θ) * klDiv Wm (boltzmannWeights 1 g1) +
            θ * klDiv Wm (boltzmannWeights 1 g2) := by
      rw [← hvar_m, hlin, hvar_1, hvar_2]; ring
    have hkl1_nn := klDiv_nonneg_of_prob hWm_p hW1_st
    have hkl2_nn := klDiv_nonneg_of_prob hWm_p hW2_st
    by_cases h1 : Wm = boltzmannWeights 1 g1
    · have hne2 : Wm ≠ boltzmannWeights 1 g2 := fun h2 => hW_ne (h1.symm.trans h2)
      have hpos := klDiv_pos_of_ne hWm_p hW2_st hne2
      nlinarith
    · have hpos := klDiv_pos_of_ne hWm_p hW1_st h1
      nlinarith
  · intro N hN g τ hτ
    have hτ_ne : τ ≠ 0 := ne_of_gt hτ
    have hZ_pos : 0 < boltzmannPartition τ g := boltzmannPartition_pos hN τ g
    have hZ_ne : boltzmannPartition τ g ≠ 0 := ne_of_gt hZ_pos
    have hterm : ∀ i : Fin N,
        HasDerivAt (fun t : ℝ => Real.exp (-g i / t))
          (Real.exp (-g i / τ) * (g i / τ ^ 2)) τ := by
      intro i
      have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(τ ^ 2)⁻¹) τ := hasDerivAt_inv hτ_ne
      have hmul : HasDerivAt (fun t : ℝ => -g i * t⁻¹) (-g i * -(τ ^ 2)⁻¹) τ :=
        hinv.const_mul (-g i)
      have hdiv : HasDerivAt (fun t : ℝ => -g i / t) (g i / τ ^ 2) τ := by
        have hfun : (fun t : ℝ => -g i * t⁻¹) = (fun t : ℝ => -g i / t) := by
          funext t; rw [div_eq_mul_inv]
        rw [hfun] at hmul
        refine hmul.congr_deriv ?_
        field_simp [hτ_ne]
      exact hdiv.exp
    have hZ_d : HasDerivAt (fun t : ℝ => boltzmannPartition t g)
        (∑ i : Fin N, Real.exp (-g i / τ) * (g i / τ ^ 2)) τ :=
      HasDerivAt.fun_sum fun i _ => hterm i
    have hlog_d : HasDerivAt (fun t : ℝ => Real.log (boltzmannPartition t g))
        ((∑ i : Fin N, Real.exp (-g i / τ) * (g i / τ ^ 2)) / boltzmannPartition τ g) τ :=
      hZ_d.log hZ_ne
    have hprod := (hasDerivAt_id τ).neg.mul hlog_d
    change HasDerivAt (fun t : ℝ => -t * Real.log (boltzmannPartition t g)) _ τ
    refine hprod.congr_deriv ?_
    have hW_p := boltzmannWeights_isProbDist hN τ g
    have hvar := variational_identity_aux hN hτ g (boltzmannWeights τ g) hW_p
    rw [klDiv_self_zero, mul_zero, add_zero] at hvar
    have hH_eq :
        -shannonEntropy (boltzmannWeights τ g) =
          -Real.log (boltzmannPartition τ g) - boltzmannMeanEnergy τ g / τ := by
      unfold variationalFreeEnergy freeEnergySum at hvar
      unfold boltzmannMeanEnergy
      have h1 : τ * (-shannonEntropy (boltzmannWeights τ g)) =
          τ * (-Real.log (boltzmannPartition τ g) - (∑ i : Fin N, boltzmannWeights τ g i * g i) / τ) := by
        field_simp [hτ_ne]
        linarith
      exact mul_left_cancel₀ hτ_ne h1
    rw [hH_eq]
    unfold boltzmannMeanEnergy boltzmannWeights
    have hsum_eq :
        (∑ i : Fin N, Real.exp (-g i / τ) * (g i / τ ^ 2)) / boltzmannPartition τ g =
          (∑ i : Fin N, Real.exp (-g i / τ) / boltzmannPartition τ g * g i) / τ ^ 2 := by
      rw [Finset.sum_div, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_eq]
    dsimp only [Pi.neg_apply, id_eq]
    field_simp [hτ_ne]
    ring

/-! ### Theorem Suite 6: Iterative LIE Scheme 1 Sensitivity, OLS Normal Equations & Verbatim Erratum 2 -/

/-- **Suite 6 (`Eqs. 1, 3, 6-8`, `Scheme 1`, `Table 4` — Verbatim Erratum 2)**:
    Proves:
    1. Exact Hellmann-Feynman derivatives of `F_sum(alpha, beta)` w.r.t. `(beta, alpha)`.
    2. Exact symmetric negative-semidefinite `2 x 2` Scheme 1 sensitivity Jacobian of
       `(<V^EL>_prot, <V^VdW>_prot)` w.r.t. `(beta, alpha)`, exact **Maxwell/Onsager reciprocity**
       `d<V^EL>/d alpha = d<V^VdW>/d beta = -Cov_W(V^EL, V^VdW) / k_B T`, and Cauchy-Schwarz
       determinant nonnegativity `Var_W(V^EL) Var_W(V^VdW) - Cov_W(V^EL, V^VdW)^2 >= 0`.
    3. Exact Scheme 1 Step 5 OLS normal-equation global optimality (`olsDet >= 0`) and strict
       uniqueness whenever `olsDet > 0`.
    4. **Verbatim Erratum 2 (Replicate-Basin Overcounting in Model 8 / Table 4 / Eq. 6)**:
       Entering `m` velocity replicates of pose `N_1` alongside single runs of `N_2/S_1/S_2` in
       Eq. (6) multiplies basin odds by `m`, introduces an artificial `-k_B T ln m` bias
       (`3/4` vs `1/4` at equal affinity for Model 8's `m = 3`, bias `> 2.69 kJ/mol` at `298 K`),
       and is exactly repaired by multiplicity-corrected prior weights `pi = 1/m`! -/
theorem solution_iterative_lie_sensitivity_ols_and_erratum2 :
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (α β : ℝ) (vEL vVdW : Fin N → ℝ),
      HasDerivAt (fun b : ℝ => lieFreeEnergySum kBT α b vEL vVdW)
        (lieMeanEL kBT α β vEL vVdW) β ∧
      HasDerivAt (fun a : ℝ => lieFreeEnergySum kBT a β vEL vVdW)
        (lieMeanVdW kBT α β vEL vVdW) α) ∧
    (∀ {N : ℕ}, 0 < N → ∀ {kBT : ℝ}, 0 < kBT → ∀ (α β : ℝ) (vEL vVdW : Fin N → ℝ),
      let W := boltzmannWeights kBT (poseSolvEnergies α β vEL vVdW)
      HasDerivAt (fun b : ℝ => lieMeanEL kBT α b vEL vVdW) (-(weightedVar W vEL / kBT)) β ∧
      HasDerivAt (fun a : ℝ => lieMeanVdW kBT a β vEL vVdW) (-(weightedVar W vVdW / kBT)) α ∧
      HasDerivAt (fun a : ℝ => lieMeanEL kBT a β vEL vVdW) (-(weightedCov W vEL vVdW / kBT)) α ∧
      HasDerivAt (fun b : ℝ => lieMeanVdW kBT α b vEL vVdW) (-(weightedCov W vEL vVdW / kBT)) β ∧
      0 ≤ weightedVar W vEL ∧
      0 ≤ weightedVar W vVdW ∧
      0 ≤ weightedVar W vEL * weightedVar W vVdW - (weightedCov W vEL vVdW) ^ 2) ∧
    (∀ {M : ℕ} (dE dV y : Fin M → ℝ) (αs βs : ℝ),
      0 ≤ olsDet dE dV ∧
      ((∑ c : Fin M, (βs * dE c + αs * dV c - y c) * dE c = 0) →
       (∑ c : Fin M, (βs * dE c + αs * dV c - y c) * dV c = 0) →
        (∀ α β : ℝ,
          olsLoss dE dV y α β =
            olsLoss dE dV y αs βs + ∑ c : Fin M, ((β - βs) * dE c + (α - αs) * dV c) ^ 2 ∧
          olsLoss dE dV y αs βs ≤ olsLoss dE dV y α β) ∧
        (0 < olsDet dE dV → ∀ α β : ℝ,
          olsLoss dE dV y α β = olsLoss dE dV y αs βs → α = αs ∧ β = βs))) ∧
    (∀ {kBT : ℝ}, 0 < kBT → ∀ (gA gB : ℝ) (m : ℕ), 0 < m →
      replicatedTwoBasinWeightA kBT gA gB m + replicatedTwoBasinWeightB kBT gA gB m = 1 ∧
      replicatedTwoBasinWeightA kBT gA gB m / replicatedTwoBasinWeightB kBT gA gB m =
        (m : ℝ) * (replicatedTwoBasinWeightA kBT gA gB 1 / replicatedTwoBasinWeightB kBT gA gB 1) ∧
      replicatedTwoBasinWeightA kBT gA gB m =
        replicatedTwoBasinWeightA kBT (gA - kBT * Real.log (m : ℝ)) gB 1 ∧
      (2 ≤ m → replicatedTwoBasinWeightA kBT gA gB 1 < replicatedTwoBasinWeightA kBT gA gB m)) ∧
    (∀ {kBT : ℝ}, 0 < kBT → ∀ (g : ℝ),
      replicatedTwoBasinWeightA kBT g g 3 = (3 : ℝ) / 4 ∧
      replicatedTwoBasinWeightB kBT g g 3 = (1 : ℝ) / 4 ∧
      replicatedTwoBasinWeightA kBT g g 1 = (1 : ℝ) / 2 ∧
      (269 : ℝ) / 100 < paperRT298 * Real.log 3) ∧
    (∀ {kBT : ℝ}, 0 < kBT → ∀ (gA gB : ℝ),
      let π : Fin 4 → ℝ := ![(1 : ℝ) / 3, (1 : ℝ) / 3, (1 : ℝ) / 3, 1]
      let g4 : Fin 4 → ℝ := ![gA, gA, gA, gB]
      priorBoltzmannWeights kBT π g4 0 + priorBoltzmannWeights kBT π g4 1 +
          priorBoltzmannWeights kBT π g4 2 =
        replicatedTwoBasinWeightA kBT gA gB 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN kBT hkBT α β vEL vVdW
    have hk_ne : kBT ≠ 0 := ne_of_gt hkBT
    constructor
    · have hZ_pos : 0 < boltzmannPartition kBT (poseSolvEnergies α β vEL vVdW) :=
        boltzmannPartition_pos hN kBT _
      have hterm : ∀ i : Fin N,
          HasDerivAt (fun b : ℝ => Real.exp (-(b * vEL i + α * vVdW i) / kBT))
            (Real.exp (-(β * vEL i + α * vVdW i) / kBT) * (-vEL i / kBT)) β := by
        intro i
        have hlin : HasDerivAt (fun b : ℝ => -(b * vEL i + α * vVdW i) / kBT) (-vEL i / kBT) β := by
          have h1 : HasDerivAt (fun b : ℝ => b * vEL i + α * vVdW i) (1 * vEL i + 0) β :=
            ((hasDerivAt_id β).mul_const (vEL i)).add (hasDerivAt_const β _)
          simpa using h1.neg.div_const kBT
        exact hlin.exp
      have hZ_d : HasDerivAt (fun b : ℝ => boltzmannPartition kBT (poseSolvEnergies α b vEL vVdW))
          (∑ i : Fin N, Real.exp (-(β * vEL i + α * vVdW i) / kBT) * (-vEL i / kBT)) β :=
        HasDerivAt.fun_sum fun i _ => hterm i
      have hF_d := (hZ_d.log (ne_of_gt hZ_pos)).const_mul (-kBT)
      change HasDerivAt (fun b : ℝ => -kBT * Real.log (boltzmannPartition kBT (poseSolvEnergies α b vEL vVdW))) _ β
      refine hF_d.congr_deriv ?_
      unfold lieMeanEL multiModeEnergyAvg boltzmannWeights poseSolvEnergies lieSolvationFreeEnergy
      have hnum :
          -kBT * ((∑ i : Fin N, Real.exp (-(β * vEL i + α * vVdW i) / kBT) * (-vEL i / kBT)) /
              boltzmannPartition kBT (fun i => β * vEL i + α * vVdW i)) =
            ∑ i : Fin N, -kBT * (Real.exp (-(β * vEL i + α * vVdW i) / kBT) * (-vEL i / kBT) /
              boltzmannPartition kBT (fun i => β * vEL i + α * vVdW i)) := by
        rw [Finset.sum_div, Finset.mul_sum]
      rw [hnum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hk_ne, ne_of_gt hZ_pos]
    · have hZ_pos : 0 < boltzmannPartition kBT (poseSolvEnergies α β vEL vVdW) :=
        boltzmannPartition_pos hN kBT _
      have hterm : ∀ i : Fin N,
          HasDerivAt (fun a : ℝ => Real.exp (-(β * vEL i + a * vVdW i) / kBT))
            (Real.exp (-(β * vEL i + α * vVdW i) / kBT) * (-vVdW i / kBT)) α := by
        intro i
        have hlin : HasDerivAt (fun a : ℝ => -(β * vEL i + a * vVdW i) / kBT) (-vVdW i / kBT) α := by
          have h1 : HasDerivAt (fun a : ℝ => β * vEL i + a * vVdW i) (0 + 1 * vVdW i) α :=
            (hasDerivAt_const α _).add ((hasDerivAt_id α).mul_const (vVdW i))
          simpa using h1.neg.div_const kBT
        exact hlin.exp
      have hZ_d : HasDerivAt (fun a : ℝ => boltzmannPartition kBT (poseSolvEnergies a β vEL vVdW))
          (∑ i : Fin N, Real.exp (-(β * vEL i + α * vVdW i) / kBT) * (-vVdW i / kBT)) α :=
        HasDerivAt.fun_sum fun i _ => hterm i
      have hF_d := (hZ_d.log (ne_of_gt hZ_pos)).const_mul (-kBT)
      change HasDerivAt (fun a : ℝ => -kBT * Real.log (boltzmannPartition kBT (poseSolvEnergies a β vEL vVdW))) _ α
      refine hF_d.congr_deriv ?_
      unfold lieMeanVdW multiModeEnergyAvg boltzmannWeights poseSolvEnergies lieSolvationFreeEnergy
      have hnum :
          -kBT * ((∑ i : Fin N, Real.exp (-(β * vEL i + α * vVdW i) / kBT) * (-vVdW i / kBT)) /
              boltzmannPartition kBT (fun i => β * vEL i + α * vVdW i)) =
            ∑ i : Fin N, -kBT * (Real.exp (-(β * vEL i + α * vVdW i) / kBT) * (-vVdW i / kBT) /
              boltzmannPartition kBT (fun i => β * vEL i + α * vVdW i)) := by
        rw [Finset.sum_div, Finset.mul_sum]
      rw [hnum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hk_ne, ne_of_gt hZ_pos]
  · intro N hN kBT hkBT α β vEL vVdW
    dsimp only
    set W := boltzmannWeights kBT (poseSolvEnergies α β vEL vVdW)
    have hW_p := boltzmannWeights_isProbDist hN kBT (poseSolvEnergies α β vEL vVdW)
    have hcov_scale : ∀ (c : ℝ) (x y : Fin N → ℝ),
        weightedCov W (fun i => c * x i) y = c * weightedCov W x y := by
      intro c x y
      unfold weightedCov
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hμ : ∑ j : Fin N, W j * (c * x j) = c * ∑ j : Fin N, W j * x j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hμ]; ring
    have hderiv_beta : ∀ (u : Fin N → ℝ),
        HasDerivAt
          (fun b : ℝ => multiModeEnergyAvg (boltzmannWeights kBT (poseSolvEnergies α b vEL vVdW)) u)
          (-(weightedCov W vEL u / kBT)) β := by
      intro u
      have hraw := hasDerivAt_boltzmann_avg_linear hN
        (fun i => -(α * vVdW i) / kBT) (fun i => -vEL i / kBT) u β
      have hfun :
          (fun s : ℝ =>
            (∑ i : Fin N, Real.exp (-(α * vVdW i) / kBT + s * (-vEL i / kBT)) * u i) /
              ∑ i : Fin N, Real.exp (-(α * vVdW i) / kBT + s * (-vEL i / kBT))) =
            fun b : ℝ => multiModeEnergyAvg (boltzmannWeights kBT (poseSolvEnergies α b vEL vVdW)) u := by
        funext s
        unfold multiModeEnergyAvg boltzmannWeights boltzmannPartition poseSolvEnergies lieSolvationFreeEnergy
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have harg : ∀ j : Fin N, -(α * vVdW j) / kBT + s * (-vEL j / kBT) =
            -(s * vEL j + α * vVdW j) / kBT := fun j => by ring
        simp_rw [harg]; ring
      rw [hfun] at hraw
      refine hraw.congr_deriv ?_
      have hw :
          (fun i : Fin N =>
              Real.exp (-(α * vVdW i) / kBT + β * (-vEL i / kBT)) /
                ∑ j : Fin N, Real.exp (-(α * vVdW j) / kBT + β * (-vEL j / kBT))) = W := by
        funext i
        dsimp [W]
        unfold boltzmannWeights boltzmannPartition poseSolvEnergies lieSolvationFreeEnergy
        have harg : ∀ j : Fin N, -(α * vVdW j) / kBT + β * (-vEL j / kBT) =
            -(β * vEL j + α * vVdW j) / kBT := fun j => by ring
        simp_rw [harg]
      rw [hw]
      have hsc : (fun i : Fin N => -vEL i / kBT) = (fun i : Fin N => (-kBT⁻¹) * vEL i) := by
        funext i; ring
      rw [hsc, hcov_scale]
      ring
    have hderiv_alpha : ∀ (u : Fin N → ℝ),
        HasDerivAt
          (fun a : ℝ => multiModeEnergyAvg (boltzmannWeights kBT (poseSolvEnergies a β vEL vVdW)) u)
          (-(weightedCov W vVdW u / kBT)) α := by
      intro u
      have hraw := hasDerivAt_boltzmann_avg_linear hN
        (fun i => -(β * vEL i) / kBT) (fun i => -vVdW i / kBT) u α
      have hfun :
          (fun s : ℝ =>
            (∑ i : Fin N, Real.exp (-(β * vEL i) / kBT + s * (-vVdW i / kBT)) * u i) /
              ∑ i : Fin N, Real.exp (-(β * vEL i) / kBT + s * (-vVdW i / kBT))) =
            fun a : ℝ => multiModeEnergyAvg (boltzmannWeights kBT (poseSolvEnergies a β vEL vVdW)) u := by
        funext s
        unfold multiModeEnergyAvg boltzmannWeights boltzmannPartition poseSolvEnergies lieSolvationFreeEnergy
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        have harg : ∀ j : Fin N, -(β * vEL j) / kBT + s * (-vVdW j / kBT) =
            -(β * vEL j + s * vVdW j) / kBT := fun j => by ring
        simp_rw [harg]; ring
      rw [hfun] at hraw
      refine hraw.congr_deriv ?_
      have hw :
          (fun i : Fin N =>
              Real.exp (-(β * vEL i) / kBT + α * (-vVdW i / kBT)) /
                ∑ j : Fin N, Real.exp (-(β * vEL j) / kBT + α * (-vVdW j / kBT))) = W := by
        funext i
        dsimp [W]
        unfold boltzmannWeights boltzmannPartition poseSolvEnergies lieSolvationFreeEnergy
        have harg : ∀ j : Fin N, -(β * vEL j) / kBT + α * (-vVdW j / kBT) =
            -(β * vEL j + α * vVdW j) / kBT := fun j => by ring
        simp_rw [harg]
      rw [hw]
      have hsc : (fun i : Fin N => -vVdW i / kBT) = (fun i : Fin N => (-kBT⁻¹) * vVdW i) := by
        funext i; ring
      rw [hsc, hcov_scale]
      ring
    have hcov_sym : weightedCov W vVdW vEL = weightedCov W vEL vVdW := by
      unfold weightedCov
      refine Finset.sum_congr rfl fun i _ => by ring
    refine ⟨hderiv_beta vEL, hderiv_alpha vVdW, ?_, hderiv_beta vVdW,
      weightedVar_nonneg hW_p.1 vEL, weightedVar_nonneg hW_p.1 vVdW, ?_⟩
    · unfold lieMeanEL
      simpa [hcov_sym] using hderiv_alpha vEL
    · linarith [weightedCauchySchwarz' hW_p.1 vEL vVdW]
  · intro M dE dV y αs βs
    have hdet_nn : 0 ≤ olsDet dE dV := by
      unfold olsDet
      have hnonneg : ∀ t : ℝ, 0 ≤ ∑ c : Fin M, (t * dE c + dV c) ^ 2 := fun t =>
        Finset.sum_nonneg fun c _ => sq_nonneg _
      have hquad : ∀ t : ℝ,
          ∑ c : Fin M, (t * dE c + dV c) ^ 2 =
            (∑ c : Fin M, dE c ^ 2) * t ^ 2 + 2 * (∑ c : Fin M, dE c * dV c) * t +
              (∑ c : Fin M, dV c ^ 2) := by
        intro t
        have hterm : ∀ c : Fin M, (t * dE c + dV c) ^ 2 =
            t ^ 2 * dE c ^ 2 + 2 * t * (dE c * dV c) + dV c ^ 2 := fun c => by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      set A := ∑ c : Fin M, dE c ^ 2
      set B := ∑ c : Fin M, dE c * dV c
      set C := ∑ c : Fin M, dV c ^ 2
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun c _ => sq_nonneg _
      by_cases hA0 : A = 0
      · have hB0 : B = 0 := by
          by_contra hne
          set t0 := -(C + 1) / (2 * B)
          have h1 := hnonneg t0
          rw [hquad t0] at h1
          have h2 : 2 * B * t0 = -(C + 1) := by dsimp [t0]; field_simp [two_mul_ne_zero hne]
          change 0 ≤ A * t0 ^ 2 + 2 * B * t0 + C at h1
          rw [hA0, h2] at h1
          linarith
        rw [hA0, hB0]; norm_num
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        set t0 := -B / A
        have h1 := hnonneg t0
        rw [hquad t0] at h1
        have hmul := mul_nonneg hA_nn h1
        have hcancel : A * (A * t0 ^ 2 + 2 * B * t0 + C) = A * C - B ^ 2 := by
          dsimp [t0]; field_simp [ne_of_gt hA_pos]; ring
        dsimp [A, B, C] at hmul hcancel
        linarith
    refine ⟨hdet_nn, ?_⟩
    intro hne1 hne2
    have hdecomp : ∀ α β : ℝ,
        olsLoss dE dV y α β =
          olsLoss dE dV y αs βs + ∑ c : Fin M, ((β - βs) * dE c + (α - αs) * dV c) ^ 2 := by
      intro α β
      unfold olsLoss
      have hterm : ∀ c : Fin M,
          (β * dE c + α * dV c - y c) ^ 2 =
            (βs * dE c + αs * dV c - y c) ^ 2 +
              2 * (β - βs) * ((βs * dE c + αs * dV c - y c) * dE c) +
              2 * (α - αs) * ((βs * dE c + αs * dV c - y c) * dV c) +
              ((β - βs) * dE c + (α - αs) * dV c) ^ 2 := by
        intro c; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hne1, hne2]
      ring
    refine ⟨fun α β => ⟨hdecomp α β, ?_⟩, ?_⟩
    · rw [hdecomp α β]
      have hnn : 0 ≤ ∑ c : Fin M, ((β - βs) * dE c + (α - αs) * dV c) ^ 2 :=
        Finset.sum_nonneg fun c _ => sq_nonneg _
      linarith
    · intro hdet_pos α β heq
      have hsum0 : ∑ c : Fin M, ((β - βs) * dE c + (α - αs) * dV c) ^ 2 = 0 := by
        linarith [hdecomp α β]
      set db := β - βs
      set da := α - αs
      have hquad_eq :
          db ^ 2 * (∑ c : Fin M, dE c ^ 2) + 2 * db * da * (∑ c : Fin M, dE c * dV c) +
            da ^ 2 * (∑ c : Fin M, dV c ^ 2) = 0 := by
        have hterm : ∀ c : Fin M, (db * dE c + da * dV c) ^ 2 =
            db ^ 2 * dE c ^ 2 + 2 * db * da * (dE c * dV c) + da ^ 2 * dV c ^ 2 := fun c => by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum0
        exact hsum0
      set A := ∑ c : Fin M, dE c ^ 2
      set B := ∑ c : Fin M, dE c * dV c
      set C := ∑ c : Fin M, dV c ^ 2
      have hA_nn : 0 ≤ A := Finset.sum_nonneg fun c _ => sq_nonneg _
      have hC_nn : 0 ≤ C := Finset.sum_nonneg fun c _ => sq_nonneg _
      have hAC_pos : 0 < A * C := by
        unfold olsDet at hdet_pos
        nlinarith [sq_nonneg B]
      have hA_pos : 0 < A := by nlinarith
      have hmulA : (A * db + B * da) ^ 2 + olsDet dE dV * da ^ 2 = 0 := by
        unfold olsDet
        dsimp [A, B, C] at hquad_eq ⊢
        nlinarith
      have hda2 : da ^ 2 = 0 := by nlinarith [sq_nonneg (A * db + B * da), sq_nonneg da]
      have hda0 : da = 0 := sq_eq_zero_iff.mp hda2
      rw [hda0] at hmulA
      have hdb0 : db = 0 := by
        have hsq : (A * db) ^ 2 = 0 := by nlinarith
        rcases mul_eq_zero.mp (sq_eq_zero_iff.mp hsq) with h1 | h2
        · linarith
        · exact h2
      exact ⟨by linarith, by linarith⟩
  · intro kBT hkBT gA gB m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have heA : 0 < Real.exp (-gA / kBT) := Real.exp_pos _
    have heB : 0 < Real.exp (-gB / kBT) := Real.exp_pos _
    have hden_m : 0 < (m : ℝ) * Real.exp (-gA / kBT) + Real.exp (-gB / kBT) := by positivity
    have hden_1 : 0 < (1 : ℝ) * Real.exp (-gA / kBT) + Real.exp (-gB / kBT) := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold replicatedTwoBasinWeightA replicatedTwoBasinWeightB
      field_simp [ne_of_gt hden_m]
    · unfold replicatedTwoBasinWeightA replicatedTwoBasinWeightB
      simp only [Nat.cast_one]
      field_simp [ne_of_gt hden_m, ne_of_gt hden_1, ne_of_gt heB]
    · unfold replicatedTwoBasinWeightA
      simp only [Nat.cast_one, one_mul]
      have hexp_shift :
          Real.exp (-(gA - kBT * Real.log (m : ℝ)) / kBT) =
            (m : ℝ) * Real.exp (-gA / kBT) := by
        have harg : -(gA - kBT * Real.log (m : ℝ)) / kBT = Real.log (m : ℝ) + (-gA / kBT) := by
          field_simp [ne_of_gt hkBT]
          ring
        rw [harg, Real.exp_add, Real.exp_log hm_pos]
      rw [hexp_shift]
    · intro hm2
      have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      unfold replicatedTwoBasinWeightA
      simp only [Nat.cast_one, one_mul]
      rw [div_lt_div_iff₀ (by positivity) hden_m]
      nlinarith [mul_pos heA heB]
  · intro kBT hkBT g
    have he : 0 < Real.exp (-g / kBT) := Real.exp_pos _
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold replicatedTwoBasinWeightA
      norm_num
      field_simp [ne_of_gt he]
      ring
    · unfold replicatedTwoBasinWeightB
      norm_num
      field_simp [ne_of_gt he]
      ring
    · unfold replicatedTwoBasinWeightA
      norm_num
      field_simp [ne_of_gt he]
      ring
    · -- Certify `paperRT298 * log 3 > 2.69` via `log 3 = 2 log(3/2) + log(4/3)` + Padé lower bound
      have hlog3_eq : Real.log 3 = 2 * Real.log ((3 : ℝ) / 2) + Real.log ((4 : ℝ) / 3) := by
        have h3 : (3 : ℝ) = ((3 : ℝ) / 2) * ((3 : ℝ) / 2) * ((4 : ℝ) / 3) := by norm_num
        conv_lhs => rw [h3]
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
        ring
      have h1 := log_ge_pade_of_ge_one (by norm_num : (1 : ℝ) ≤ 3 / 2)
      have h2 := log_ge_pade_of_ge_one (by norm_num : (1 : ℝ) ≤ 4 / 3)
      have hlog3_ge : (38 : ℝ) / 35 ≤ Real.log 3 := by
        rw [hlog3_eq]
        norm_num at h1 h2
        linarith
      unfold paperRT298
      nlinarith
  · intro kBT _hkBT gA gB
    dsimp only
    unfold priorBoltzmannWeights replicatedTwoBasinWeightA
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, Matrix.cons_val, Nat.cast_one, one_mul, add_zero]
    have hden_pos : 0 < Real.exp (-gA / kBT) + Real.exp (-gB / kBT) :=
      add_pos (Real.exp_pos _) (Real.exp_pos _)
    have hden_eq :
        (1 : ℝ) / 3 * Real.exp (-gA / kBT) +
            ((1 : ℝ) / 3 * Real.exp (-gA / kBT) +
              ((1 : ℝ) / 3 * Real.exp (-gA / kBT) + Real.exp (-gB / kBT))) =
          Real.exp (-gA / kBT) + Real.exp (-gB / kBT) := by ring
    rw [hden_eq]
    field_simp [ne_of_gt hden_pos]
    ring

/-! ### Theorem Suite 7: Concrete CYP2C9 12-Thiourea Benchmarks & Verbatim Errata 3 & 4 -/

/-- **Suite 7 (`Tables 2-4`, `Fig. 5`, `sec3.3` — Concrete CYP2C9 Witnesses & Verbatim Errata 3-4)**:
    Verifies all published cytochrome P450 2C9 thiourea benchmarks in Tables 2-4 and proves
    **Verbatim Errata 3 & 4**:
    1. Exact Model 8 MSE from Table 3 Error column (`2527 / 300`, certifying `2.90 < RMSE < 2.91`)
       and from exact `calc - exp` (`3373 / 400`, also `2.90 < RMSE < 2.91`).
    2. Exact Table 3 Spearman rank `rho = 9 / 13` (`0.69 < rho < 0.70`, matching published `0.69`),
       plus exact order consistency of the 12 experimental and calculated ranks.
    3. Table 2 Models 1-9 stability (`alpha in [0.50, 0.54]`), linear-response convergence
       (`beta_1 < beta_7 < beta_3 < beta_8 = 0.51`, `|beta_8 - 1/2| = 0.01`), and strict optimality
       of Model 8 across all 9 models.
    4. Concrete CYP2C9 multi-mode entropy witness (`TH9` Table 4 weights `[0.11, 0.54, 0.35]`):
       `H(W_TH9) > 0.80 nats` and omitted conformational entropy `RT * H(W_TH9) > 2.0 kJ/mol`!
    5. **Verbatim Erratum 3 (Table 4, `TH7` Boltzmann Weight Normalization Violation)**:
       printed sum `961 / 1000 = 0.9610`, and even under worst-case simultaneous upward rounding +
       footnote `< 0.001`, ANY compatible weights satisfy `w0 + w1 + w2 + w3 < 19351 / 20000 < 1`
       (irreducible probability deficit `> 649 / 20000 = 3.245%`).
    6. **Verbatim Erratum 4 (Internal Numerical Discrepancies across Tables 2-3, Fig. 5 & Text)**:
       `TH4` error (`-6.4` in Table 3 vs `6.5` in Fig. 5 caption & `sec3.3` text), Model 9 RMS error
       (`3.0` in Table 2 vs `3.1` in `sec3.3` text), and `TH8` displayed `-0.6` vs printed `-0.5`
       (with explicit 1-decimal rounding-feasibility witness `(-35.84, -36.36)`). -/
theorem solution_cyp2c9_benchmarks_and_errata3_4 :
    (((∑ i : Fin 12, (paperTable3Err i) ^ 2) / 12 = (2527 : ℝ) / 300) ∧
      ((29 : ℝ) / 10) ^ 2 < (2527 : ℝ) / 300 ∧
      (2527 : ℝ) / 300 < ((291 : ℝ) / 100) ^ 2 ∧
      ((∑ i : Fin 12, (paperTable3Calc i - paperTable3Exp i) ^ 2) / 12 = (3373 : ℝ) / 400) ∧
      ((29 : ℝ) / 10) ^ 2 < (3373 : ℝ) / 400 ∧
      (3373 : ℝ) / 400 < ((291 : ℝ) / 100) ^ 2) ∧
    (spearmanRankNoTies paperTable3RankExp paperTable3RankCalc = (9 : ℝ) / 13 ∧
      (69 : ℝ) / 100 < (9 : ℝ) / 13 ∧ (9 : ℝ) / 13 < (70 : ℝ) / 100 ∧
      (∀ i j : Fin 12, paperTable3Exp i < paperTable3Exp j ↔
        paperTable3RankExp i < paperTable3RankExp j) ∧
      (∀ i j : Fin 12, paperTable3Calc i < paperTable3Calc j ↔
        paperTable3RankCalc i < paperTable3RankCalc j)) ∧
    ((∀ m : Fin 9, (1 : ℝ) / 2 ≤ paperTable2Alpha m ∧ paperTable2Alpha m ≤ (27 : ℝ) / 50) ∧
      paperTable2Beta 0 < paperTable2Beta 6 ∧
      paperTable2Beta 6 < paperTable2Beta 2 ∧
      paperTable2Beta 2 < paperTable2Beta 7 ∧
      |paperTable2Beta 7 - linearResponseBeta| = (1 : ℝ) / 100 ∧
      (∀ m : Fin 9, m ≠ 7 →
        paperTable2RMSE 7 < paperTable2RMSE m ∧
        paperTable2Spearman m < paperTable2Spearman 7)) ∧
    (isStrictProbDist witnessTH9Weights ∧
      (83 : ℝ) / 100 < shannonEntropy witnessTH9Weights ∧
      (2 : ℝ) < paperRT298 * shannonEntropy witnessTH9Weights) ∧
    ((∑ i : Fin 4, witnessTH7PrintedWeights i = (961 : ℝ) / 1000) ∧
      (∀ w0 w1 w2 w3 : ℝ,
        w0 ≤ (175 : ℝ) / 10000 →
        w1 < (1 : ℝ) / 1000 →
        w2 ≤ (405 : ℝ) / 100000 →
        w3 ≤ (945 : ℝ) / 1000 →
        w0 + w1 + w2 + w3 < (19351 : ℝ) / 20000 ∧
        (649 : ℝ) / 20000 < 1 - (w0 + w1 + w2 + w3))) ∧
    (paperTable3Calc 3 - paperTable3Exp 3 = -(32 : ℝ) / 5 ∧
      |paperTable3Err 3| = (32 : ℝ) / 5 ∧
      (13 : ℝ) / 2 - |paperTable3Err 3| = (1 : ℝ) / 10 ∧
      paperTable2RMSE 8 = 3 ∧
      (31 : ℝ) / 10 - paperTable2RMSE 8 = (1 : ℝ) / 10 ∧
      paperTable3Calc 7 - paperTable3Exp 7 = -(3 : ℝ) / 5 ∧
      paperTable3Err 7 = -(1 : ℝ) / 2 ∧
      paperTable3Err 7 - (paperTable3Calc 7 - paperTable3Exp 7) = (1 : ℝ) / 10 ∧
      ∃ e8 c8 : ℝ,
        |e8 - paperTable3Exp 7| < (5 : ℝ) / 100 ∧
        |c8 - paperTable3Calc 7| < (5 : ℝ) / 100 ∧
        |(c8 - e8) - paperTable3Err 7| < (5 : ℝ) / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
    · unfold paperTable3Err
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    · unfold paperTable3Calc paperTable3Exp
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
  · refine ⟨?_, by norm_num, by norm_num, ?_, ?_⟩
    · unfold spearmanRankNoTies paperTable3RankExp paperTable3RankCalc
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [paperTable3Exp, paperTable3RankExp] <;> norm_num
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [paperTable3Calc, paperTable3RankCalc] <;> norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m; fin_cases m <;> simp [paperTable2Alpha] <;> norm_num
    · simp [paperTable2Beta]; norm_num
    · simp [paperTable2Beta]; norm_num
    · simp [paperTable2Beta]; norm_num
    · simp [paperTable2Beta, linearResponseBeta]; norm_num
    · intro m hm
      fin_cases m <;> simp [paperTable2RMSE, paperTable2Spearman] at hm ⊢ <;> norm_num
  · have hst : isStrictProbDist witnessTH9Weights := by
      constructor
      · intro i; fin_cases i <;> simp [witnessTH9Weights]
      · simp [witnessTH9Weights, Fin.sum_univ_three]; norm_num
    have hH_gt : (83 : ℝ) / 100 < shannonEntropy witnessTH9Weights := by
      have h0 : witnessTH9Weights 0 = (11 : ℝ) / 100 := rfl
      have h1 : witnessTH9Weights 1 = (54 : ℝ) / 100 := rfl
      have h2 : witnessTH9Weights 2 = (35 : ℝ) / 100 := rfl
      unfold shannonEntropy
      rw [Fin.sum_univ_three, h0, h1, h2]
      unfold negMulLog
      have h1_pos : ¬((11 : ℝ) / 100 ≤ 0) := by norm_num
      have h2_pos : ¬((54 : ℝ) / 100 ≤ 0) := by norm_num
      have h3_pos : ¬((35 : ℝ) / 100 ≤ 0) := by norm_num
      rw [if_neg h1_pos, if_neg h2_pos, if_neg h3_pos]
      have hp1 := neg_log_ge_pade (by norm_num : (0 : ℝ) < 11 / 100) (by norm_num : (11 : ℝ) / 100 ≤ 1)
      have hp2 := neg_log_ge_pade (by norm_num : (0 : ℝ) < 54 / 100) (by norm_num : (54 : ℝ) / 100 ≤ 1)
      have hp3 := neg_log_ge_pade (by norm_num : (0 : ℝ) < 35 / 100) (by norm_num : (35 : ℝ) / 100 ≤ 1)
      norm_num at hp1 hp2 hp3
      nlinarith
    refine ⟨hst, hH_gt, ?_⟩
    unfold paperRT298
    nlinarith
  · refine ⟨?_, ?_⟩
    · unfold witnessTH7PrintedWeights
      rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · intro w0 w1 w2 w3 h0 h1 h2 h3
      exact ⟨by linarith, by linarith⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [paperTable3Calc, paperTable3Exp]; norm_num
    · simp [paperTable3Err]; norm_num
    · simp [paperTable3Err]; norm_num
    · simp [paperTable2RMSE]; norm_num
    · simp [paperTable2RMSE]; norm_num
    · simp [paperTable3Calc, paperTable3Exp]; norm_num
    · simp [paperTable3Err]; norm_num
    · simp [paperTable3Calc, paperTable3Exp, paperTable3Err]; norm_num
    · refine ⟨-(3584 : ℝ) / 100, -(3636 : ℝ) / 100, ?_, ?_, ?_⟩
      · simp [paperTable3Exp]; norm_num
      · simp [paperTable3Calc]; norm_num
      · simp [paperTable3Err]; norm_num

end

end BioProblems.MultiModeLIEBindingAffinity
