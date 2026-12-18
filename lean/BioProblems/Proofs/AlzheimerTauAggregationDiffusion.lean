import BioProblems.Statements.AlzheimerTauAggregationDiffusion

/-!
# Formal Proofs for Combined Model of Aggregation and Network Diffusion in Alzheimer's Tau-PET

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
5 verbatim-verified published mathematical errata (audited directly against `PMC8817716.html` and
the published equation/figure graphics `figure2.jpg`, `figure3.jpg`, `figure7.jpg`-`figure10.jpg`)
for:

Ashish Raj, Veronica Tora, Xiao Gao, Hanna Cho, Jae Yong Choi, Young Hoon Ryu, Chul Hyoung Lyoo &
Bruno Franchi (2021), *Combined Model of Aggregation and Network Diffusion Recapitulates
Alzheimer's Regional Tau-Positron Emission Tomography*, *Brain Connectivity* 11(8), 624-638,
DOI:10.1089/brain.2020.0841, PMID:33947253, PMCID:PMC8817716.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.AlzheimerTauAggregationDiffusion

noncomputable section

open Finset

/-! ### Auxiliary Analytical & Combinatorial Helpers -/

private lemma hasDerivAt_gammaKernel (σ t : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (gammaKernel σ) (gammaKernelDeriv σ t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x / σ) (1 / σ) t := (hasDerivAt_id t).div_const σ
  have h2 : HasDerivAt (fun x : ℝ => -x / σ) (-1 / σ) t :=
    ((hasDerivAt_id t).neg).div_const σ
  have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x / σ)) (Real.exp (-t / σ) * (-1 / σ)) t :=
    h2.exp
  have h4 := h1.mul h3
  refine h4.congr_deriv ?_
  unfold gammaKernelDeriv
  field_simp [hσ]
  ring

private lemma hasDerivAt_gammaKernelDeriv (σ t : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (gammaKernelDeriv σ) (gammaKernelDeriv2 σ t) t := by
  have h1 : HasDerivAt (fun x : ℝ => (σ - x) / σ ^ 2) ((0 - 1) / σ ^ 2) t :=
    ((hasDerivAt_const t σ).sub (hasDerivAt_id t)).div_const (σ ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => -x / σ) (-1 / σ) t :=
    ((hasDerivAt_id t).neg).div_const σ
  have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x / σ)) (Real.exp (-t / σ) * (-1 / σ)) t :=
    h2.exp
  have h4 := h1.mul h3
  refine h4.congr_deriv ?_
  unfold gammaKernelDeriv2
  field_simp [hσ]
  ring

private lemma hasDerivAt_gammaCumulative (σ t : ℝ) (hσ : σ ≠ 0) :
    HasDerivAt (gammaCumulative σ) (gammaKernel σ t) t := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x / σ) (0 + 1 / σ) t :=
    (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).div_const σ)
  have h2 : HasDerivAt (fun x : ℝ => -x / σ) (-1 / σ) t :=
    ((hasDerivAt_id t).neg).div_const σ
  have h3 : HasDerivAt (fun x : ℝ => Real.exp (-x / σ)) (Real.exp (-t / σ) * (-1 / σ)) t :=
    h2.exp
  have h4 : HasDerivAt (fun x : ℝ => (1 + x / σ) * Real.exp (-x / σ))
      ((0 + 1 / σ) * Real.exp (-t / σ) + (1 + t / σ) * (Real.exp (-t / σ) * (-1 / σ))) t :=
    h1.mul h3
  have h5 := ((hasDerivAt_const t (1 : ℝ)).sub h4).const_mul σ
  refine h5.congr_deriv ?_
  unfold gammaKernel
  field_simp [hσ]
  ring

private lemma gammaKernel_le_inv_exp_one (σ x : ℝ) (hσ : 0 < σ) :
    gammaKernel σ x ≤ 1 / Real.exp 1 := by
  unfold gammaKernel
  have hle : x / σ ≤ Real.exp (x / σ - 1) := by
    have h := Real.add_one_le_exp (x / σ - 1)
    linarith
  have hexp : 0 < Real.exp (-x / σ) := Real.exp_pos _
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hexp)
  rw [← Real.exp_add] at hmul
  have harg : x / σ - 1 + -x / σ = -1 := by
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    field_simp [hσ_ne]
    ring
  rw [harg, Real.exp_neg] at hmul
  simpa [one_div] using hmul

private lemma gammaKernel_lt_inv_exp_one (σ x : ℝ) (hσ : 0 < σ) (hne : x ≠ σ) :
    gammaKernel σ x < 1 / Real.exp 1 := by
  unfold gammaKernel
  have hne1 : x / σ - 1 ≠ 0 := by
    intro h0
    apply hne
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    have : x / σ = 1 := by linarith
    exact (div_eq_one_iff_eq hσ_ne).mp this
  have hlt : x / σ < Real.exp (x / σ - 1) := by
    have h := Real.add_one_lt_exp hne1
    linarith
  have hexp : 0 < Real.exp (-x / σ) := Real.exp_pos _
  have hmul := mul_lt_mul_of_pos_right hlt hexp
  rw [← Real.exp_add] at hmul
  have harg : x / σ - 1 + -x / σ = -1 := by
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    field_simp [hσ_ne]
    ring
  rw [harg, Real.exp_neg] at hmul
  simpa [one_div] using hmul

private lemma gammaKernel_at_scale (σ : ℝ) (hσ : 0 < σ) :
    gammaKernel σ σ = 1 / Real.exp 1 := by
  unfold gammaKernel
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have h1 : σ / σ = 1 := div_self hσ_ne
  have h2 : -σ / σ = -1 := by field_simp [hσ_ne]
  rw [h1, h2, one_mul, Real.exp_neg, one_div]

private lemma smol_gain_sum_eq (M : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 2 (M - 1), ∑ j ∈ Finset.Icc 1 (m - 1), f j (m - j) =
      ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
        if j + k < M then f j k else 0 := by
  have hlhs :
      ∑ m ∈ Finset.Icc 2 (M - 1), ∑ j ∈ Finset.Icc 1 (m - 1), f j (m - j) =
        ∑ x ∈ (Finset.Icc 2 (M - 1)).sigma (fun m => Finset.Icc 1 (m - 1)), f x.2 (x.1 - x.2) :=
    Finset.sum_sigma' (Finset.Icc 2 (M - 1)) (fun m => Finset.Icc 1 (m - 1))
      (fun m j => f j (m - j))
  rw [hlhs]
  have hrhs :
      ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1), (if j + k < M then f j k else 0) =
        ∑ p ∈ ((Finset.Icc 1 (M - 1)) ×ˢ (Finset.Icc 1 (M - 1))).filter (fun p => p.1 + p.2 < M),
          f p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [hrhs]
  refine Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega
  · intro x hx y hy hxy
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 : x.1 = y.1 := by omega
    have h2 : x.2 = y.2 := hxy.1
    cases x; cases y
    simp only at h1 h2
    subst h1; subst h2; rfl
  · intro p hp
    rcases p with ⟨j, k⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine ⟨⟨j + k, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc]
      omega
    · simp only [Prod.mk.injEq]
      exact ⟨trivial, by omega⟩
  · intro x _
    rfl

private lemma sum_Icc_split_one_M {M : ℕ} (hM : 2 ≤ M) (F : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 M, F m =
      F 1 + (∑ m ∈ Finset.Icc 2 (M - 1), F m) + F M := by
  have h1 : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hM_not_mem : M ∉ Finset.Icc 1 (M - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have h2 : Finset.Icc 1 (M - 1) = insert 1 (Finset.Icc 2 (M - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not_mem : 1 ∉ Finset.Icc 2 (M - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_insert hM_not_mem, h2, Finset.sum_insert h1_not_mem]
  ring

private lemma sum_Icc_split_last {M : ℕ} (hM : 1 ≤ M) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 M, F j = (∑ j ∈ Finset.Icc 1 (M - 1), F j) + F M := by
  have h1 : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hM_not_mem : M ∉ Finset.Icc 1 (M - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_insert hM_not_mem]
  ring

private lemma sym_weighted_sum_half (S : Finset ℕ) (P : ℕ → ℕ → Prop) [∀ j k, Decidable (P j k)]
    (g : ℕ → ℕ → ℝ)
    (hP : ∀ j k, P j k ↔ P k j)
    (hg : ∀ j k, g j k = g k j) :
    ((1 : ℝ) / 2) * ∑ j ∈ S, ∑ k ∈ S, (if P j k then ((j + k : ℕ) : ℝ) * g j k else 0) =
      ∑ j ∈ S, ∑ k ∈ S, (if P j k then (j : ℝ) * g j k else 0) := by
  have hswap :
      ∑ j ∈ S, ∑ k ∈ S, (if P j k then (k : ℝ) * g j k else 0) =
        ∑ j ∈ S, ∑ k ∈ S, (if P j k then (j : ℝ) * g j k else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases h : P j k
    · have h' : P k j := (hP j k).mp h
      rw [if_pos h', if_pos h, hg k j]
    · have h' : ¬ P k j := fun hc => h ((hP j k).mpr hc)
      rw [if_neg h', if_neg h]
  have hsplit :
      ∑ j ∈ S, ∑ k ∈ S, (if P j k then ((j + k : ℕ) : ℝ) * g j k else 0) =
        (∑ j ∈ S, ∑ k ∈ S, (if P j k then (j : ℝ) * g j k else 0)) +
          (∑ j ∈ S, ∑ k ∈ S, (if P j k then (k : ℝ) * g j k else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : P j k
    · rw [if_pos h, if_pos h, if_pos h, Nat.cast_add]; ring
    · rw [if_neg h, if_neg h, if_neg h]; ring
  rw [hsplit, hswap]
  ring

private lemma smol_truncatedMass_reaction_identity {M : ℕ} (hM : 2 ≤ M) (c1 : ℝ)
    (a : ℕ → ℕ → ℝ) (u : ℕ → ℝ) (ha_sym : ∀ j k, a j k = a k j) :
    ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * smolReaction M c1 a u m =
      -(c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * u j * u k else 0) -
        c1 * u M * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * u m := by
  have hM1 : 1 ≤ M := by omega
  rw [sum_Icc_split_one_M hM]
  have h_one : ((1 : ℕ) : ℝ) * smolReaction M c1 a u 1 =
      -c1 * ((1 : ℕ) : ℝ) * u 1 * ∑ j ∈ Finset.Icc 1 M, a 1 j * u j := by
    unfold smolReaction smolReactionMonomer
    simp
  have h_M : (M : ℝ) * smolReaction M c1 a u M =
      (c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
        if M ≤ j + k then (M : ℝ) * a j k * u j * u k else 0 := by
    have hM_ne1 : M ≠ 1 := by omega
    have hM_not_lt : ¬ M < M := Nat.lt_irrefl M
    unfold smolReaction smolReactionTangle
    rw [if_neg hM_ne1, if_neg hM_not_lt]
    rw [show (M : ℝ) * ((c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if M ≤ j + k then a j k * u j * u k else 0) =
        (c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          (M : ℝ) * (if M ≤ j + k then a j k * u j * u k else 0) by
      rw [← mul_assoc, mul_comm (M : ℝ) (c1 / 2), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]]
    congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  have h_mid :
      ∑ m ∈ Finset.Icc 2 (M - 1), (m : ℝ) * smolReaction M c1 a u m =
        (c1 / 2) * (∑ m ∈ Finset.Icc 2 (M - 1), ∑ j ∈ Finset.Icc 1 (m - 1),
            (m : ℝ) * a j (m - j) * u j * u (m - j)) -
          c1 * ∑ m ∈ Finset.Icc 2 (M - 1), (m : ℝ) * u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j := by
    have hcongr :
        ∑ m ∈ Finset.Icc 2 (M - 1), (m : ℝ) * smolReaction M c1 a u m =
          ∑ m ∈ Finset.Icc 2 (M - 1),
            ((c1 / 2) * ∑ j ∈ Finset.Icc 1 (m - 1), (m : ℝ) * a j (m - j) * u j * u (m - j) -
              c1 * ((m : ℝ) * u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_Icc] at hm
      have hm1 : m ≠ 1 := by omega
      have hmM : m < M := by omega
      unfold smolReaction smolReactionOligomer
      rw [if_neg hm1, if_pos hmM]
      have hterm :
          ∑ j ∈ Finset.Icc 1 (m - 1), (m : ℝ) * a j (m - j) * u j * u (m - j) =
            (m : ℝ) * ∑ j ∈ Finset.Icc 1 (m - 1), a j (m - j) * u j * u (m - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hterm]
      ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h_one, h_mid, h_M]
  -- Combine m = 1 and 2 <= m <= M - 1 loss terms
  have hloss_combine :
      -c1 * ((1 : ℕ) : ℝ) * u 1 * (∑ j ∈ Finset.Icc 1 M, a 1 j * u j) -
          c1 * ∑ m ∈ Finset.Icc 2 (M - 1), (m : ℝ) * u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j =
        -c1 * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j := by
    have h2 : Finset.Icc 1 (M - 1) = insert 1 (Finset.Icc 2 (M - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : 1 ∉ Finset.Icc 2 (M - 1) := by simp only [Finset.mem_Icc]; omega
    rw [h2, Finset.sum_insert h1_not]
    ring
  -- Reindex the gain sum
  have hgain_reindex :
      ∑ m ∈ Finset.Icc 2 (M - 1), ∑ j ∈ Finset.Icc 1 (m - 1),
          (m : ℝ) * a j (m - j) * u j * u (m - j) =
        ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if j + k < M then ((j + k : ℕ) : ℝ) * (a j k * u j * u k) else 0 := by
    have hrew :
        ∑ m ∈ Finset.Icc 2 (M - 1), ∑ j ∈ Finset.Icc 1 (m - 1),
            (m : ℝ) * a j (m - j) * u j * u (m - j) =
          ∑ m ∈ Finset.Icc 2 (M - 1), ∑ j ∈ Finset.Icc 1 (m - 1),
            ((j + (m - j) : ℕ) : ℝ) * (a j (m - j) * u j * u (m - j)) := by
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Icc] at hm hj
      have hjm : j + (m - j) = m := by omega
      rw [hjm]; ring
    rw [hrew]
    exact smol_gain_sum_eq M (fun j k => ((j + k : ℕ) : ℝ) * (a j k * u j * u k))
  -- Apply symmetry to gain sum
  have hgain_sym :
      (c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          (if j + k < M then ((j + k : ℕ) : ℝ) * (a j k * u j * u k) else 0) =
        c1 * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          (if j + k < M then (j : ℝ) * (a j k * u j * u k) else 0) := by
    have hs := sym_weighted_sum_half (Finset.Icc 1 (M - 1)) (fun j k => j + k < M)
      (fun j k => a j k * u j * u k)
      (fun j k => by omega)
      (fun j k => by rw [ha_sym j k]; ring)
    have hhalf : (c1 / 2) = c1 * ((1 : ℝ) / 2) := by ring
    rw [hhalf, mul_assoc, hs]
  -- Split the loss sum into j < M and j = M, then into j + k < M and M <= j + k
  have hloss_split :
      ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j =
        (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if j + k < M then (j : ℝ) * (a j k * u j * u k) else 0) +
          (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M ≤ j + k then (j : ℝ) * (a j k * u j * u k) else 0) +
          u M * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * u m := by
    have hstep1 :
        ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j =
          (∑ m ∈ Finset.Icc 1 (M - 1), ∑ j ∈ Finset.Icc 1 (M - 1), (m : ℝ) * (a m j * u m * u j)) +
            u M * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * u m := by
      have hcon :
          ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j =
            ∑ m ∈ Finset.Icc 1 (M - 1),
              ((∑ j ∈ Finset.Icc 1 (M - 1), (m : ℝ) * (a m j * u m * u j)) +
                u M * ((m : ℝ) * a m M * u m)) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [sum_Icc_split_last hM1, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => by ring
        · ring
      rw [hcon, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hstep1]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hlt : j + k < M
    · have hge : ¬ M ≤ j + k := by omega
      rw [if_pos hlt, if_neg hge, add_zero]
    · have hge : M ≤ j + k := by omega
      rw [if_neg hlt, if_pos hge, zero_add]
  -- Apply symmetry to the M <= j + k part of loss
  have hsuper_sym :
      c1 * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          (if M ≤ j + k then (j : ℝ) * (a j k * u j * u k) else 0) =
        (c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          (if M ≤ j + k then ((j + k : ℕ) : ℝ) * (a j k * u j * u k) else 0) := by
    have hs := sym_weighted_sum_half (Finset.Icc 1 (M - 1)) (fun j k => M ≤ j + k)
      (fun j k => a j k * u j * u k)
      (fun j k => by omega)
      (fun j k => by rw [ha_sym j k]; ring)
    have hhalf : (c1 / 2) = c1 * ((1 : ℝ) / 2) := by ring
    rw [hhalf, mul_assoc, hs]
  -- Combine everything cleanly
  have hsub_tangle :
      (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if M ≤ j + k then (M : ℝ) * a j k * u j * u k else 0) -
        (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if M ≤ j + k then ((j + k : ℕ) : ℝ) * (a j k * u j * u k) else 0) =
      -(c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * u j * u k else 0) := by
    rw [← mul_sub]
    have hneg :
        (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M ≤ j + k then (M : ℝ) * a j k * u j * u k else 0) -
          (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M ≤ j + k then ((j + k : ℕ) : ℝ) * (a j k * u j * u k) else 0) =
        -(∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * u j * u k else 0) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [hneg]; ring
  rw [hgain_reindex]
  have hcomb :
      -c1 * ((1 : ℕ) : ℝ) * u 1 * (∑ j ∈ Icc 1 M, a 1 j * u j) +
          ((c1 / 2) * ∑ j ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
              (if j + k < M then ↑(j + k) * (a j k * u j * u k) else 0) -
            c1 * ∑ m ∈ Icc 2 (M - 1), ↑m * u m * ∑ j ∈ Icc 1 M, a m j * u j) +
          (c1 / 2) * ∑ j ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
            (if M ≤ j + k then ↑M * a j k * u j * u k else 0) =
        (-c1 * ((1 : ℕ) : ℝ) * u 1 * (∑ j ∈ Icc 1 M, a 1 j * u j) -
            c1 * ∑ m ∈ Icc 2 (M - 1), ↑m * u m * ∑ j ∈ Icc 1 M, a m j * u j) +
          (c1 / 2) * ∑ j ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
            (if j + k < M then ↑(j + k) * (a j k * u j * u k) else 0) +
          (c1 / 2) * ∑ j ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
            (if M ≤ j + k then ↑M * a j k * u j * u k else 0) := by ring
  rw [hcomb, hloss_combine, hgain_sym, hloss_split]
  have hcancel :
      -c1 *
          ((∑ j ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
              if j + k < M then ↑j * (a j k * u j * u k) else 0) +
            (∑ j ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
              if M ≤ j + k then ↑j * (a j k * u j * u k) else 0) +
            u M * ∑ m ∈ Icc 1 (M - 1), ↑m * a m M * u m) +
        c1 * ∑ j ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
          (if j + k < M then ↑j * (a j k * u j * u k) else 0) +
        (c1 / 2) * ∑ j ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
          (if M ≤ j + k then ↑M * a j k * u j * u k else 0) =
      ((c1 / 2) * ∑ j ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
          (if M ≤ j + k then ↑M * a j k * u j * u k else 0) -
        c1 * ∑ j ∈ Icc 1 (M - 1), ∑ k ∈ Icc 1 (M - 1),
          (if M ≤ j + k then ↑j * (a j k * u j * u k) else 0)) -
        c1 * u M * ∑ m ∈ Icc 1 (M - 1), ↑m * a m M * u m := by ring
  rw [hcancel, hsuper_sym, hsub_tangle]

private lemma graphLaplacian_sum_zero {N : ℕ} (C : Fin N → Fin N → ℝ)
    (hC_sym : ∀ i j, C i j = C j i) (u : Fin N → ℝ) :
    ∑ i : Fin N, graphLaplacian C u i = 0 := by
  unfold graphLaplacian
  have hneg :
      ∑ i : Fin N, ∑ j : Fin N, C i j * (u i - u j) =
        -(∑ i : Fin N, ∑ j : Fin N, C i j * (u i - u j)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hC_sym j i]
    ring
  linarith

private lemma graphLaplacian_inner_eq_dirichlet {N : ℕ} (C : Fin N → Fin N → ℝ)
    (hC_sym : ∀ i j, C i j = C j i) (u : Fin N → ℝ) :
    ∑ i : Fin N, u i * graphLaplacian C u i = dirichletEnergy C u := by
  unfold graphLaplacian dirichletEnergy
  have h1 :
      ∑ i : Fin N, u i * ∑ j : Fin N, C i j * (u i - u j) =
        ∑ i : Fin N, ∑ j : Fin N, C i j * u i * (u i - u j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have h2 :
      ∑ i : Fin N, ∑ j : Fin N, C i j * u i * (u i - u j) =
        ∑ i : Fin N, ∑ j : Fin N, C i j * u j * (u j - u i) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hC_sym j i]
  have hadd :
      (∑ i : Fin N, ∑ j : Fin N, C i j * u i * (u i - u j)) +
        (∑ i : Fin N, ∑ j : Fin N, C i j * u j * (u j - u i)) =
      ∑ i : Fin N, ∑ j : Fin N, C i j * (u i - u j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  linarith

/-! ### Theorem Suite 1: Gamma-Shaped Focal Monomer Seeding Kernel & Cumulative Monomer Budget -/

/-- **Suite 1 (`disp-formula1`, Table 1)**:
    Proves exact calculus (`HasDerivAt` for first, second, and integral antiderivative),
    positivity, unique global peak `1/e` at `t = sigma_f`, strict unimodality, inflection point
    at `t = 2 sigma_f`, exact finite cumulative monomer supply `F(t) < sigma_f`, spatial sum
    conservation of focal entorhinal seeding, and the Table 1 nominal Alzheimer's budget witness
    (`sigma_f = 25`, `c_2 = 0.05`, total supply `5/4`, tangle ceiling `1/4`). -/
theorem solution_gamma_seeding_kernel_and_budget :
    (∀ σ t : ℝ, 0 < σ →
      HasDerivAt (gammaKernel σ) (gammaKernelDeriv σ t) t ∧
      HasDerivAt (gammaKernelDeriv σ) (gammaKernelDeriv2 σ t) t ∧
      HasDerivAt (gammaCumulative σ) (gammaKernel σ t) t) ∧
    (∀ σ t : ℝ, 0 < σ →
      gammaKernel σ 0 = 0 ∧
      gammaKernelDeriv σ 0 = 1 / σ ∧
      gammaCumulative σ 0 = 0 ∧
      (0 < t → 0 < gammaKernel σ t)) ∧
    (∀ σ t : ℝ, 0 < σ →
      gammaKernel σ σ = 1 / Real.exp 1 ∧
      gammaKernel σ t ≤ 1 / Real.exp 1 ∧
      (t ≠ σ → gammaKernel σ t < 1 / Real.exp 1) ∧
      (t < σ → 0 < gammaKernelDeriv σ t) ∧
      (σ < t → gammaKernelDeriv σ t < 0) ∧
      gammaKernelDeriv2 σ (2 * σ) = 0 ∧
      (t < 2 * σ → gammaKernelDeriv2 σ t < 0) ∧
      (2 * σ < t → 0 < gammaKernelDeriv2 σ t)) ∧
    (∀ σ t : ℝ, 0 < σ → 0 ≤ t →
      0 ≤ gammaCumulative σ t ∧
      gammaCumulative σ t < σ) ∧
    (∀ {N : ℕ} (v_seed : Fin N) (σ_f t : ℝ),
      ∑ v : Fin N, focalSeeding v_seed σ_f t v = gammaKernel σ_f t) ∧
    (witnessRaj2021Params.c2 * witnessRaj2021Params.sigmaF = (5 : ℝ) / 4 ∧
      witnessRaj2021Params.c2 * witnessRaj2021Params.sigmaF / (witnessRaj2021Params.nBins : ℝ) =
        (1 : ℝ) / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ t hσ
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    exact ⟨hasDerivAt_gammaKernel σ t hσ_ne,
      hasDerivAt_gammaKernelDeriv σ t hσ_ne,
      hasDerivAt_gammaCumulative σ t hσ_ne⟩
  · intro σ t hσ
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [gammaKernel]
    · unfold gammaKernelDeriv
      simp
      field_simp [hσ_ne]
    · unfold gammaCumulative
      simp
    · intro ht
      unfold gammaKernel
      have hexp := Real.exp_pos (-t / σ)
      positivity
  · intro σ t hσ
    have hexp := Real.exp_pos (-t / σ)
    refine ⟨gammaKernel_at_scale σ hσ, gammaKernel_le_inv_exp_one σ t hσ,
      gammaKernel_lt_inv_exp_one σ t hσ, ?_, ?_, ?_, ?_, ?_⟩
    · intro hlt
      unfold gammaKernelDeriv
      have hnum : 0 < σ - t := sub_pos.mpr hlt
      positivity
    · intro hgt
      unfold gammaKernelDeriv
      have hnum : σ - t < 0 := sub_neg.mpr hgt
      have hd : 0 < σ ^ 2 := by positivity
      have hdiv : (σ - t) / σ ^ 2 < 0 := div_neg_of_neg_of_pos hnum hd
      exact mul_neg_of_neg_of_pos hdiv hexp
    · unfold gammaKernelDeriv2
      have h0 : 2 * σ - 2 * σ = 0 := by ring
      rw [h0, zero_div, zero_mul]
    · intro hlt
      unfold gammaKernelDeriv2
      have hnum : t - 2 * σ < 0 := sub_neg.mpr hlt
      have hd : 0 < σ ^ 3 := by positivity
      have hdiv : (t - 2 * σ) / σ ^ 3 < 0 := div_neg_of_neg_of_pos hnum hd
      exact mul_neg_of_neg_of_pos hdiv hexp
    · intro hgt
      unfold gammaKernelDeriv2
      have hnum : 0 < t - 2 * σ := sub_pos.mpr hgt
      positivity
  · intro σ t hσ ht
    unfold gammaCumulative
    have hexp_pos : 0 < Real.exp (-t / σ) := Real.exp_pos _
    have h1 : 1 + t / σ ≤ Real.exp (t / σ) := by
      have h := Real.add_one_le_exp (t / σ)
      linarith
    have hmul : (1 + t / σ) * Real.exp (-t / σ) ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hexp_pos)
      rw [← Real.exp_add] at h2
      have h0 : t / σ + -t / σ = 0 := by ring
      rw [h0, Real.exp_zero] at h2
      exact h2
    have hpos_prod : 0 < (1 + t / σ) * Real.exp (-t / σ) := by
      have hnonneg : 0 ≤ t / σ := div_nonneg ht (le_of_lt hσ)
      positivity
    constructor
    · nlinarith
    · nlinarith
  · intro N v_seed σ_f t
    unfold focalSeeding
    simp
  · unfold witnessRaj2021Params
    norm_num

/-! ### Theorem Suite 2: Size-Dependent Aggregation & Diffusivity Scaling Laws -/

/-- **Suite 2 (`disp-formula2`-`disp-formula4`, Table 1)**:
    Proves exact symmetry, strict positivity (including at `j = M`), monotonicity, and peak
    structure for both thermodynamic and Gamma aggregation rates and both inverse and Gamma
    diffusivities, plus the concrete nominal witness (`sigma_agg = 2`, `M = 5`) proving
    `aggRateGamma 2 1 1 < aggRateGamma 2 1 5 < aggRateGamma 2 1 4 = 1/e` (monomers react strictly
    faster with tangles than with monomers under the Gamma law, underpinning Verbatim Erratum 2). -/
theorem solution_aggregation_and_diffusivity_scaling :
    (∀ σ_agg : ℝ, ∀ m j : ℕ, 0 < σ_agg → 1 ≤ m → 1 ≤ j →
      aggRateThermo σ_agg m j = aggRateThermo σ_agg j m ∧
      0 < aggRateThermo σ_agg m j ∧
      aggRateThermo σ_agg m j ≤ σ_agg ^ 2 ∧
      aggRateGamma σ_agg m j = aggRateGamma σ_agg j m ∧
      0 < aggRateGamma σ_agg m j ∧
      aggRateGamma σ_agg m j ≤ 1 / Real.exp 1) ∧
    (∀ σ_agg : ℝ, ∀ m1 m2 j : ℕ, 0 < σ_agg → 1 ≤ m1 → m1 < m2 → 1 ≤ j →
      aggRateThermo σ_agg m2 j < aggRateThermo σ_agg m1 j) ∧
    (aggRateGamma 2 1 4 = 1 / Real.exp 1 ∧
      aggRateGamma 2 2 2 = 1 / Real.exp 1 ∧
      aggRateGamma 2 4 1 = 1 / Real.exp 1 ∧
      aggRateGamma 2 1 1 < aggRateGamma 2 1 5 ∧
      aggRateGamma 2 1 5 < aggRateGamma 2 1 4) ∧
    (∀ m : ℕ, 1 ≤ m →
      0 < diffRateInv m ∧
      diffRateInv (m + 1) < diffRateInv m ∧
      diffRateInv 1 = 1 ∧
      diffRateInv 5 = (1 : ℝ) / 5) ∧
    (∀ σ_diff : ℝ, ∀ m : ℕ, 0 < σ_diff → 1 ≤ m →
      0 < diffRateGamma σ_diff m ∧
      diffRateGamma σ_diff m ≤ 1 / Real.exp 1) ∧
    (diffRateGamma 1 1 = 1 / Real.exp 1 ∧
      diffRateGamma 1 5 < diffRateGamma 1 4 ∧
      diffRateGamma 1 4 < diffRateGamma 1 3 ∧
      diffRateGamma 1 3 < diffRateGamma 1 2 ∧
      diffRateGamma 1 2 < diffRateGamma 1 1 ∧
      diffRateGamma 1 5 / diffRateGamma 1 1 = 5 * Real.exp (-4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ_agg m j hσ hm hj
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmj_ge1 : (1 : ℝ) ≤ (m : ℝ) * (j : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
      nlinarith
    have hσ2 : 0 < σ_agg ^ 2 := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold aggRateThermo; ring
    · unfold aggRateThermo; positivity
    · unfold aggRateThermo
      exact div_le_self (le_of_lt hσ2) hmj_ge1
    · unfold aggRateGamma gammaKernel; ring
    · unfold aggRateGamma gammaKernel
      have he := Real.exp_pos (-((m : ℝ) * (j : ℝ)) / σ_agg ^ 2)
      positivity
    · unfold aggRateGamma
      exact gammaKernel_le_inv_exp_one (σ_agg ^ 2) ((m : ℝ) * (j : ℝ)) hσ2
  · intro σ_agg m1 m2 j hσ hm1 hlt hj
    unfold aggRateThermo
    have hnum : 0 < σ_agg ^ 2 := by positivity
    have hm1_pos : (0 : ℝ) < (m1 : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_lt : (m1 : ℝ) < (m2 : ℝ) := by exact_mod_cast hlt
    have hd1 : 0 < (m1 : ℝ) * (j : ℝ) := mul_pos hm1_pos hj_pos
    have hd2 : (m1 : ℝ) * (j : ℝ) < (m2 : ℝ) * (j : ℝ) := mul_lt_mul_of_pos_right hm_lt hj_pos
    exact div_lt_div_of_pos_left hnum hd1 hd2
  · have h14 : aggRateGamma 2 1 4 = 1 / Real.exp 1 := by
      unfold aggRateGamma
      have harg : ((1 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [harg]
      exact gammaKernel_at_scale ((2 : ℝ) ^ 2) (by norm_num)
    have h22 : aggRateGamma 2 2 2 = 1 / Real.exp 1 := by
      unfold aggRateGamma
      have harg : ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [harg]
      exact gammaKernel_at_scale ((2 : ℝ) ^ 2) (by norm_num)
    have h41 : aggRateGamma 2 4 1 = 1 / Real.exp 1 := by
      unfold aggRateGamma
      have harg : ((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [harg]
      exact gammaKernel_at_scale ((2 : ℝ) ^ 2) (by norm_num)
    have h11_lt_15 : aggRateGamma 2 1 1 < aggRateGamma 2 1 5 := by
      unfold aggRateGamma gammaKernel
      have he1 : Real.exp 1 < 5 := by linarith [Real.exp_one_lt_d9]
      have hexp_split : Real.exp (-(((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / (2 : ℝ) ^ 2) =
          Real.exp 1 * Real.exp (-(((1 : ℕ) : ℝ) * ((5 : ℕ) : ℝ)) / (2 : ℝ) ^ 2) := by
        rw [← Real.exp_add]
        congr 1; norm_num
      rw [hexp_split]
      have he5 : 0 < Real.exp (-(((1 : ℕ) : ℝ) * ((5 : ℕ) : ℝ)) / (2 : ℝ) ^ 2) := Real.exp_pos _
      norm_num
      nlinarith
    have h15_lt_14 : aggRateGamma 2 1 5 < aggRateGamma 2 1 4 := by
      rw [h14]
      unfold aggRateGamma
      exact gammaKernel_lt_inv_exp_one ((2 : ℝ) ^ 2) (((1 : ℕ) : ℝ) * ((5 : ℕ) : ℝ))
        (by norm_num) (by norm_num)
    exact ⟨h14, h22, h41, h11_lt_15, h15_lt_14⟩
  · intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold diffRateInv; positivity
    · unfold diffRateInv
      have hlt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
      exact div_lt_div_of_pos_left (by norm_num) hm_pos hlt
    · unfold diffRateInv; norm_num
    · unfold diffRateInv; norm_num
  · intro σ_diff m hσ hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · unfold diffRateGamma gammaKernel
      have he := Real.exp_pos (-(m : ℝ) / σ_diff)
      positivity
    · unfold diffRateGamma
      exact gammaKernel_le_inv_exp_one σ_diff (m : ℝ) hσ
  · have hstep : ∀ k : ℕ, 1 ≤ k → diffRateGamma 1 (k + 1) < diffRateGamma 1 k := by
      intro k hk
      unfold diffRateGamma gammaKernel
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have he1 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hsplit : Real.exp (-(k : ℝ) / 1) = Real.exp 1 * Real.exp (-((k + 1 : ℕ) : ℝ) / 1) := by
        rw [← Real.exp_add]
        congr 1; push_cast; ring
      rw [hsplit]
      have hexp_pos : 0 < Real.exp (-((k + 1 : ℕ) : ℝ) / 1) := Real.exp_pos _
      push_cast at hexp_pos ⊢
      have hk1 : (k : ℝ) + 1 < (k : ℝ) * Real.exp 1 := by nlinarith
      have hmul := mul_lt_mul_of_pos_right hk1 hexp_pos
      have hlhs_eq : ((k : ℝ) + 1) / 1 * Real.exp (-(↑k + 1) / 1) =
          ((k : ℝ) + 1) * Real.exp (-(↑k + 1) / 1) := by ring
      have hrhs_eq : (k : ℝ) / 1 * (Real.exp 1 * Real.exp (-(↑k + 1) / 1)) =
          ((k : ℝ) * Real.exp 1) * Real.exp (-(↑k + 1) / 1) := by ring
      linarith
    refine ⟨?_, hstep 4 (by omega), hstep 3 (by omega), hstep 2 (by omega), hstep 1 (by omega), ?_⟩
    · unfold diffRateGamma
      simpa using gammaKernel_at_scale 1 (by norm_num)
    · unfold diffRateGamma gammaKernel
      have he_ne : Real.exp (-1) ≠ 0 := ne_of_gt (Real.exp_pos _)
      norm_num
      rw [show Real.exp (-5) = Real.exp (-4) * Real.exp (-1) by
        rw [← Real.exp_add]; congr 1; norm_num]
      field_simp [he_ne]

/-! ### Theorem Suite 3: Truncated Smoluchowski Coagulation, Conservation & Verbatim Errata 1-2 -/

/-- **Suite 3 (`Eqs. 1-3`, `<math id=M28>`)**:
    Proves the exact 0th-moment (polymer count) and 1st-moment (truncated monomer mass) dissipation
    identities for the Raj et al. (2021) truncated Smoluchowski system, exact mass conservation of
    the repaired tangle-mass closure, boundary quasi-positivity (forward invariance of the
    nonnegative orthant), tangle irreversibility (`smolReactionTangle >= 0`), **Verbatim Erratum 1**
    (Eq. 2 at `m = M` vs. Eq. 3 strictly disagree whenever `M >= 3`, `c_1, a, u > 0`, so prose
    `1 < m <= M` must be `1 < m < M`), and **Verbatim Erratum 2** (exact soluble mass depletion
    by tangles via the `j = M` term in Eqs. 1-2, refuting the Methods prose claim that tangles exit
    reaction kinetics). -/
theorem solution_smoluchowski_conservation_and_errata1_2
    {M : ℕ} (hM : 2 ≤ M) (c1 : ℝ) (hc1 : 0 < c1)
    (a : ℕ → ℕ → ℝ) (ha_sym : ∀ j k, a j k = a k j) (ha_nn : ∀ j k, 0 ≤ a j k)
    (u : ℕ → ℝ) (hu_nn : ∀ m ∈ Finset.Icc 1 M, 0 ≤ u m) :
    (∑ m ∈ Finset.Icc 1 M, smolReaction M c1 a u m =
      -(c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1), a j k * u j * u k) -
        c1 * u M * ∑ m ∈ Finset.Icc 1 (M - 1), a m M * u m) ∧
    (∑ m ∈ Finset.Icc 1 M, smolReaction M c1 a u m ≤ 0) ∧
    (∑ m ∈ Finset.Icc 1 M, (m : ℝ) * smolReaction M c1 a u m =
      -(c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * u j * u k else 0) -
        c1 * u M * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * u m) ∧
    (∑ m ∈ Finset.Icc 1 M, (m : ℝ) * smolReaction M c1 a u m ≤ 0) ∧
    ((∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * smolReaction M c1 a u m) +
        smolReactionTangleMass M c1 a u = 0) ∧
    (∀ m ∈ Finset.Icc 1 M, u m = 0 → 0 ≤ smolReaction M c1 a u m) ∧
    (0 ≤ smolReactionTangle M c1 a u) ∧
    (smolReactionTangle M c1 a u - smolReactionOligomer M c1 a u M =
      (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if M < j + k then a j k * u j * u k else 0) +
        c1 * u M * ∑ j ∈ Finset.Icc 1 M, a M j * u j) ∧
    (3 ≤ M → (∀ j k, 0 < a j k) → (∀ m ∈ Finset.Icc 1 M, 0 < u m) →
      smolReactionOligomer M c1 a u M < smolReactionTangle M c1 a u) ∧
    (∑ m ∈ Finset.Icc 1 (M - 1),
        (m : ℝ) * (smolReaction M c1 a u m - smolReactionNoTangleLoss M c1 a u m) =
      -c1 * u M * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * u m) := by
  have hM1 : 1 ≤ M := by omega
  have huM_nn : 0 ≤ u M := hu_nn M (Finset.mem_Icc.mpr ⟨hM1, le_refl M⟩)
  -- Part 1: 0th moment identity
  have h0_id :
      ∑ m ∈ Finset.Icc 1 M, smolReaction M c1 a u m =
        -(c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1), a j k * u j * u k) -
          c1 * u M * ∑ m ∈ Finset.Icc 1 (M - 1), a m M * u m := by
    rw [sum_Icc_split_one_M hM]
    have h_one : smolReaction M c1 a u 1 = -c1 * u 1 * ∑ j ∈ Finset.Icc 1 M, a 1 j * u j := by
      simp [smolReaction, smolReactionMonomer]
    have h_M : smolReaction M c1 a u M = smolReactionTangle M c1 a u := by
      have hM_ne1 : M ≠ 1 := by omega
      simp [smolReaction, hM_ne1]
    have h_mid :
        ∑ m ∈ Finset.Icc 2 (M - 1), smolReaction M c1 a u m =
          (c1 / 2) * (∑ m ∈ Finset.Icc 2 (M - 1), ∑ j ∈ Finset.Icc 1 (m - 1),
              a j (m - j) * u j * u (m - j)) -
            c1 * ∑ m ∈ Finset.Icc 2 (M - 1), u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j := by
      have hc :
          ∑ m ∈ Finset.Icc 2 (M - 1), smolReaction M c1 a u m =
            ∑ m ∈ Finset.Icc 2 (M - 1),
              ((c1 / 2) * (∑ j ∈ Finset.Icc 1 (m - 1), a j (m - j) * u j * u (m - j)) -
                c1 * (u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        simp only [Finset.mem_Icc] at hm
        have hm1 : m ≠ 1 := by omega
        have hmM : m < M := by omega
        unfold smolReaction smolReactionOligomer
        rw [if_neg hm1, if_pos hmM]
        ring
      rw [hc, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [h_one, h_mid, h_M]
    unfold smolReactionTangle
    rw [smol_gain_sum_eq M (fun j k => a j k * u j * u k)]
    have hgain_all :
        (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if j + k < M then a j k * u j * u k else 0) +
          (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M ≤ j + k then a j k * u j * u k else 0) =
        (c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1), a j k * u j * u k := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hlt : j + k < M
      · have hge : ¬ M ≤ j + k := by omega
        rw [if_pos hlt, if_neg hge, add_zero]
      · have hge : M ≤ j + k := by omega
        rw [if_neg hlt, if_pos hge, zero_add]
    have hloss_all :
        -c1 * u 1 * (∑ j ∈ Finset.Icc 1 M, a 1 j * u j) -
            c1 * ∑ m ∈ Finset.Icc 2 (M - 1), u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j =
          -c1 * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1), a j k * u j * u k) -
            c1 * u M * ∑ m ∈ Finset.Icc 1 (M - 1), a m M * u m := by
      have h2 : Finset.Icc 1 (M - 1) = insert 1 (Finset.Icc 2 (M - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1_not : 1 ∉ Finset.Icc 2 (M - 1) := by simp only [Finset.mem_Icc]; omega
      have hcomb :
          -c1 * u 1 * (∑ j ∈ Finset.Icc 1 M, a 1 j * u j) -
              c1 * ∑ m ∈ Finset.Icc 2 (M - 1), u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j =
            -c1 * ∑ m ∈ Finset.Icc 1 (M - 1), u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j := by
        rw [h2, Finset.sum_insert h1_not]; ring
      rw [hcomb]
      have hsp :
          ∑ m ∈ Finset.Icc 1 (M - 1), u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j =
            (∑ m ∈ Finset.Icc 1 (M - 1), ∑ j ∈ Finset.Icc 1 (M - 1), a m j * u m * u j) +
              u M * ∑ m ∈ Finset.Icc 1 (M - 1), a m M * u m := by
        have hcon :
            ∑ m ∈ Finset.Icc 1 (M - 1), u m * ∑ j ∈ Finset.Icc 1 M, a m j * u j =
              ∑ m ∈ Finset.Icc 1 (M - 1),
                ((∑ j ∈ Finset.Icc 1 (M - 1), a m j * u m * u j) + u M * (a m M * u m)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [sum_Icc_split_last hM1, mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by ring
          · ring
        rw [hcon, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsp]; ring
    linarith
  -- Part 3: 1st moment identity
  have h1_id := smol_truncatedMass_reaction_identity hM c1 a u ha_sym
  -- Part 7: tangle nonnegativity
  have htangle_nn : 0 ≤ smolReactionTangle M c1 a u := by
    unfold smolReactionTangle
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_)
    split_ifs
    · have hj_nn : 0 ≤ u j := hu_nn j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
        have := (Finset.mem_Icc.mp hj).2; omega⟩)
      have hk_nn : 0 ≤ u k := hu_nn k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
      have ha_jk : 0 ≤ a j k := ha_nn j k
      positivity
    · exact le_refl 0
  -- Part 8: Verbatim Erratum 1 exact algebraic difference
  have herr1_id :
      smolReactionTangle M c1 a u - smolReactionOligomer M c1 a u M =
        (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M < j + k then a j k * u j * u k else 0) +
          c1 * u M * ∑ j ∈ Finset.Icc 1 M, a M j * u j := by
    unfold smolReactionTangle smolReactionOligomer
    have heq_sum :
        ∑ j ∈ Finset.Icc 1 (M - 1), a j (M - j) * u j * u (M - j) =
          ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if j + k = M then a j k * u j * u k else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Icc] at hj
      have hmem : M - j ∈ Finset.Icc 1 (M - 1) := by
        simp only [Finset.mem_Icc]; omega
      have hrew :
          (∑ k ∈ Finset.Icc 1 (M - 1), if j + k = M then a j k * u j * u k else 0) =
            ∑ k ∈ Finset.Icc 1 (M - 1), if M - j = k then a j k * u j * u k else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hiff : j + k = M ↔ M - j = k := by omega
        simp only [hiff]
      rw [hrew, Finset.sum_ite_eq (Finset.Icc 1 (M - 1)) (M - j), if_pos hmem]
    have hsplit_ge :
        ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            (if M ≤ j + k then a j k * u j * u k else 0) =
          (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if j + k = M then a j k * u j * u k else 0) +
          (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M < j + k then a j k * u j * u k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hlt : M < j + k
      · have hle : M ≤ j + k := by omega
        have hne : j + k ≠ M := by omega
        rw [if_pos hle, if_neg hne, if_pos hlt, zero_add]
      · by_cases heq : j + k = M
        · have hle : M ≤ j + k := by omega
          rw [if_pos hle, if_pos heq, if_neg hlt, add_zero]
        · have hle : ¬ M ≤ j + k := by omega
          rw [if_neg hle, if_neg heq, if_neg hlt, add_zero]
    rw [heq_sum, hsplit_ge]
    ring
  refine ⟨h0_id, ?_, h1_id, ?_, ?_, ?_, htangle_nn, herr1_id, ?_, ?_⟩
  · rw [h0_id]
    have hs1 : 0 ≤ ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1), a j k * u j * u k := by
      refine Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_
      have hj_nn : 0 ≤ u j := hu_nn j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
        have := (Finset.mem_Icc.mp hj).2; omega⟩)
      have hk_nn : 0 ≤ u k := hu_nn k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
      have := ha_nn j k
      positivity
    have hs2 : 0 ≤ ∑ m ∈ Finset.Icc 1 (M - 1), a m M * u m := by
      refine Finset.sum_nonneg fun m hm => ?_
      have hm_nn : 0 ≤ u m := hu_nn m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
        have := (Finset.mem_Icc.mp hm).2; omega⟩)
      have := ha_nn m M
      positivity
    have ht1 : 0 ≤ (c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1), a j k * u j * u k := by
      positivity
    have ht2 : 0 ≤ c1 * u M * ∑ m ∈ Finset.Icc 1 (M - 1), a m M * u m := by positivity
    linarith
  · rw [h1_id]
    have hs1 : 0 ≤ ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
        if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * u j * u k else 0 := by
      refine Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_
      split_ifs with hge
      · have hdiff : (0 : ℝ) ≤ ((j + k : ℕ) : ℝ) - (M : ℝ) := by
          have : (M : ℝ) ≤ ((j + k : ℕ) : ℝ) := by exact_mod_cast hge
          linarith
        have hj_nn : 0 ≤ u j := hu_nn j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
          have := (Finset.mem_Icc.mp hj).2; omega⟩)
        have hk_nn : 0 ≤ u k := hu_nn k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩)
        have := ha_nn j k
        positivity
      · exact le_refl 0
    have hs2 : 0 ≤ ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * u m := by
      refine Finset.sum_nonneg fun m hm => ?_
      have hm_nn : 0 ≤ u m := hu_nn m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
        have := (Finset.mem_Icc.mp hm).2; omega⟩)
      have := ha_nn m M
      positivity
    have ht1 : 0 ≤ (c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
        if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * u j * u k else 0 := by
      positivity
    have ht2 : 0 ≤ c1 * u M * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * u m := by positivity
    linarith
  · -- Exact mass conservation of repaired tangle-mass closure
    have hsplit_all := sum_Icc_split_last hM1 (fun m => (m : ℝ) * smolReaction M c1 a u m)
    have hM_term : (M : ℝ) * smolReaction M c1 a u M =
        (c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if M ≤ j + k then (M : ℝ) * a j k * u j * u k else 0 := by
      have hM_ne1 : M ≠ 1 := by omega
      have hM_not_lt : ¬ M < M := Nat.lt_irrefl M
      unfold smolReaction smolReactionTangle
      rw [if_neg hM_ne1, if_neg hM_not_lt]
      rw [show (M : ℝ) * ((c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M ≤ j + k then a j k * u j * u k else 0) =
          (c1 / 2) * ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            (M : ℝ) * (if M ≤ j + k then a j k * u j * u k else 0) by
        rw [← mul_assoc, mul_comm (M : ℝ) (c1 / 2), mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.mul_sum]]
      congr 1; refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    have hdiff_sum :
        (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M ≤ j + k then ((j + k : ℕ) : ℝ) * a j k * u j * u k else 0) -
          (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M ≤ j + k then (M : ℝ) * a j k * u j * u k else 0) =
        (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * u j * u k else 0) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    unfold smolReactionTangleMass
    linarith
  · -- Boundary quasi-positivity
    intro m hm hum0
    simp only [Finset.mem_Icc] at hm
    unfold smolReaction
    by_cases hm1 : m = 1
    · rw [if_pos hm1]
      unfold smolReactionMonomer
      rw [← hm1, hum0]; simp
    · rw [if_neg hm1]
      by_cases hmM : m < M
      · rw [if_pos hmM]
        unfold smolReactionOligomer
        rw [hum0, zero_mul, sub_zero]
        refine mul_nonneg (le_of_lt hc1) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj => ?_))
        simp only [Finset.mem_Icc] at hj
        have hj_nn : 0 ≤ u j := hu_nn j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩)
        have hmj_nn : 0 ≤ u (m - j) := hu_nn (m - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have := ha_nn j (m - j)
        positivity
      · rw [if_neg hmM]
        exact htangle_nn
  · -- Strict Erratum 1 gap for M >= 3 and strictly positive a, u
    intro hM3 ha_pos hu_pos
    have hgt : 0 < smolReactionTangle M c1 a u - smolReactionOligomer M c1 a u M := by
      rw [herr1_id]
      have hterm1 : 0 ≤ (c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if M < j + k then a j k * u j * u k else 0) := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_)
        split_ifs
        · have hj_nn : 0 ≤ u j := hu_nn j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
            have := (Finset.mem_Icc.mp hj).2; omega⟩)
          have hk_nn : 0 ≤ u k := hu_nn k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
            have := (Finset.mem_Icc.mp hk).2; omega⟩)
          have := ha_nn j k
          positivity
        · exact le_refl 0
      have hterm2 : 0 < c1 * u M * ∑ j ∈ Finset.Icc 1 M, a M j * u j := by
        have huM_pos : 0 < u M := hu_pos M (Finset.mem_Icc.mpr ⟨by omega, le_refl M⟩)
        have hsum_pos : 0 < ∑ j ∈ Finset.Icc 1 M, a M j * u j :=
          Finset.sum_pos (fun j hj => mul_pos (ha_pos M j) (hu_pos j hj))
            ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩⟩
        positivity
      linarith
    linarith
  · -- Verbatim Erratum 2 exact tangle-consumption difference
    have hcongr :
        ∑ m ∈ Finset.Icc 1 (M - 1),
            (m : ℝ) * (smolReaction M c1 a u m - smolReactionNoTangleLoss M c1 a u m) =
          ∑ m ∈ Finset.Icc 1 (M - 1), (-c1 * u M) * ((m : ℝ) * a m M * u m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_Icc] at hm
      have hmM : m < M := by omega
      unfold smolReaction smolReactionNoTangleLoss
      by_cases hm1 : m = 1
      · rw [if_pos hm1, if_pos hm1]
        unfold smolReactionMonomer
        rw [hm1, sum_Icc_split_last hM1 (fun j => a 1 j * u j)]
        ring
      · rw [if_neg hm1, if_pos hmM, if_neg hm1, if_pos hmM]
        unfold smolReactionOligomer
        rw [sum_Icc_split_last hM1 (fun j => a m j * u j)]
        ring
    rw [hcongr, ← Finset.mul_sum]

/-! ### Theorem Suite 4: Connectome Graph Laplacian Diffusion & Normalized NDM Contrast -/

/-- **Suite 4 (`Section (c)`, `Methods`)**:
    Proves all fundamental properties of the undirected connectome graph Laplacian `Delta_Gamma`:
    zero-sum spatial mass conservation, self-adjointness, exact Dirichlet quadratic form and
    positive semi-definiteness (strict `l_2` variance decay under `-beta d_m Delta_Gamma`),
    vanishing on constants, discrete maximum/minimum principle (boundary nonnegativity
    preservation), plus the exact weighted Dirichlet form, `sqrt(d)` null mode, and failure of
    unweighted mass conservation for Raj et al.'s symmetric normalized NDM Laplacian
    `I - D^{-1/2} C D^{-1/2}` on the concrete 3-node path connectome `path3Adj`. -/
theorem solution_connectome_laplacian_diffusion :
    (∀ {N : ℕ} (C : Fin N → Fin N → ℝ), (∀ i j, C i j = C j i) → ∀ u : Fin N → ℝ,
      ∑ i : Fin N, graphLaplacian C u i = 0) ∧
    (∀ {N : ℕ} (C : Fin N → Fin N → ℝ), (∀ i j, C i j = C j i) → ∀ u v : Fin N → ℝ,
      ∑ i : Fin N, u i * graphLaplacian C v i = ∑ i : Fin N, v i * graphLaplacian C u i) ∧
    (∀ {N : ℕ} (C : Fin N → Fin N → ℝ), (∀ i j, C i j = C j i) → (∀ i j, 0 ≤ C i j) →
      ∀ u : Fin N → ℝ,
        ∑ i : Fin N, u i * graphLaplacian C u i = dirichletEnergy C u ∧
        0 ≤ dirichletEnergy C u ∧
        (∀ β dm : ℝ, 0 ≤ β → 0 ≤ dm →
          ∑ i : Fin N, u i * (-β * dm * graphLaplacian C u i) = -(β * dm) * dirichletEnergy C u ∧
          ∑ i : Fin N, u i * (-β * dm * graphLaplacian C u i) ≤ 0)) ∧
    (∀ {N : ℕ} (C : Fin N → Fin N → ℝ) (c : ℝ) (i : Fin N),
      graphLaplacian C (fun _ => c) i = 0) ∧
    (∀ {N : ℕ} (C : Fin N → Fin N → ℝ), (∀ i j, 0 ≤ C i j) → ∀ u : Fin N → ℝ, ∀ i : Fin N,
      ((∀ j, u i ≤ u j) → graphLaplacian C u i ≤ 0) ∧
      ((∀ j, u j ≤ u i) → 0 ≤ graphLaplacian C u i)) ∧
    (∀ {N : ℕ} (C : Fin N → Fin N → ℝ), (∀ i j, C i j = C j i) → (∀ i j, 0 ≤ C i j) →
      (∀ i, 0 < vertexDegree C i) → ∀ u : Fin N → ℝ,
        (∀ i, normLaplacian C (fun k => Real.sqrt (vertexDegree C k)) i = 0) ∧
        ∑ i : Fin N, Real.sqrt (vertexDegree C i) * normLaplacian C u i = 0 ∧
        ∑ i : Fin N, u i * normLaplacian C u i = normDirichletEnergy C u ∧
        0 ≤ normDirichletEnergy C u) ∧
    (∑ i : Fin 3, normLaplacian path3Adj (oneHot (0 : Fin 3)) i = 1 - 1 / Real.sqrt 2 ∧
      ∑ i : Fin 3, normLaplacian path3Adj (oneHot (0 : Fin 3)) i ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N C hsym u
    exact graphLaplacian_sum_zero C hsym u
  · intro N C hsym u v
    unfold graphLaplacian
    have hlhs :
        ∑ i : Fin N, u i * ∑ j : Fin N, C i j * (v i - v j) =
          (∑ i : Fin N, ∑ j : Fin N, C i j * u i * v i) -
            ∑ i : Fin N, ∑ j : Fin N, C i j * u i * v j := by
      have h1 :
          ∑ i : Fin N, u i * ∑ j : Fin N, C i j * (v i - v j) =
            ∑ i : Fin N, ((∑ j : Fin N, C i j * u i * v i) -
              ∑ j : Fin N, C i j * u i * v j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_sub_distrib]
    have hrhs :
        ∑ i : Fin N, v i * ∑ j : Fin N, C i j * (u i - u j) =
          (∑ i : Fin N, ∑ j : Fin N, C i j * v i * u i) -
            ∑ i : Fin N, ∑ j : Fin N, C i j * v i * u j := by
      have h1 :
          ∑ i : Fin N, v i * ∑ j : Fin N, C i j * (u i - u j) =
            ∑ i : Fin N, ((∑ j : Fin N, C i j * v i * u i) -
              ∑ j : Fin N, C i j * v i * u j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_sub_distrib]
    rw [hlhs, hrhs]
    have hdiag :
        ∑ i : Fin N, ∑ j : Fin N, C i j * u i * v i =
          ∑ i : Fin N, ∑ j : Fin N, C i j * v i * u i :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hoff :
        ∑ i : Fin N, ∑ j : Fin N, C i j * u i * v j =
          ∑ i : Fin N, ∑ j : Fin N, C i j * v i * u j := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]; ring
    rw [hdiag, hoff]
  · intro N C hsym hnn u
    have hid := graphLaplacian_inner_eq_dirichlet C hsym u
    have he_nn : 0 ≤ dirichletEnergy C u := by
      unfold dirichletEnergy
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
      have := hnn i j
      positivity
    refine ⟨hid, he_nn, ?_⟩
    intro β dm hβ hdm
    have hscale :
        ∑ i : Fin N, u i * (-β * dm * graphLaplacian C u i) =
          -(β * dm) * ∑ i : Fin N, u i * graphLaplacian C u i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hscale, hid]
    have hnn_prod : 0 ≤ β * dm * dirichletEnergy C u := by positivity
    exact ⟨rfl, by linarith⟩
  · intro N C c i
    unfold graphLaplacian
    simp
  · intro N C hnn u i
    constructor
    · intro hmin
      unfold graphLaplacian
      refine Finset.sum_nonpos fun j _ => ?_
      have hsub : u i - u j ≤ 0 := sub_nonpos.mpr (hmin j)
      exact mul_nonpos_of_nonneg_of_nonpos (hnn i j) hsub
    · intro hmax
      unfold graphLaplacian
      refine Finset.sum_nonneg fun j _ => ?_
      have hsub : 0 ≤ u i - u j := sub_nonneg.mpr (hmax j)
      exact mul_nonneg (hnn i j) hsub
  · intro N C hsym hnn hdeg u
    have hsqrt_pos : ∀ i, 0 < Real.sqrt (vertexDegree C i) := fun i => Real.sqrt_pos.mpr (hdeg i)
    have hsqrt_ne : ∀ i, Real.sqrt (vertexDegree C i) ≠ 0 := fun i => ne_of_gt (hsqrt_pos i)
    have hnull : ∀ i, normLaplacian C (fun k => Real.sqrt (vertexDegree C k)) i = 0 := by
      intro i
      unfold normLaplacian
      have hterm :
          ∑ j : Fin N, (C i j / Real.sqrt (vertexDegree C i * vertexDegree C j)) *
              Real.sqrt (vertexDegree C j) =
            (∑ j : Fin N, C i j) / Real.sqrt (vertexDegree C i) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.sqrt_mul (le_of_lt (hdeg i))]
        have hdj := hsqrt_ne j
        field_simp [hsqrt_ne i, hdj]
      rw [hterm]
      change Real.sqrt (vertexDegree C i) - vertexDegree C i / Real.sqrt (vertexDegree C i) = 0
      have hdiv_sqrt : vertexDegree C i / Real.sqrt (vertexDegree C i) = Real.sqrt (vertexDegree C i) := by
        rw [div_eq_iff (hsqrt_ne i), Real.mul_self_sqrt (le_of_lt (hdeg i))]
      rw [hdiv_sqrt, sub_self]
    have hcons : ∑ i : Fin N, Real.sqrt (vertexDegree C i) * normLaplacian C u i = 0 := by
      unfold normLaplacian
      have h1 :
          ∑ i : Fin N, Real.sqrt (vertexDegree C i) *
              (u i - ∑ j : Fin N, (C i j / Real.sqrt (vertexDegree C i * vertexDegree C j)) * u j) =
            (∑ i : Fin N, Real.sqrt (vertexDegree C i) * u i) -
              ∑ i : Fin N, ∑ j : Fin N, (C i j / Real.sqrt (vertexDegree C j)) * u j := by
        have hc :
            ∑ i : Fin N, Real.sqrt (vertexDegree C i) *
                (u i - ∑ j : Fin N, (C i j / Real.sqrt (vertexDegree C i * vertexDegree C j)) * u j) =
              ∑ i : Fin N, (Real.sqrt (vertexDegree C i) * u i -
                ∑ j : Fin N, (C i j / Real.sqrt (vertexDegree C j)) * u j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_sub, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.sqrt_mul (le_of_lt (hdeg i))]
          field_simp [hsqrt_ne i, hsqrt_ne j]
        rw [hc, Finset.sum_sub_distrib]
      rw [h1]
      have h2 :
          ∑ i : Fin N, ∑ j : Fin N, (C i j / Real.sqrt (vertexDegree C j)) * u j =
            ∑ i : Fin N, Real.sqrt (vertexDegree C i) * u i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfac :
            ∑ i : Fin N, (C i j / Real.sqrt (vertexDegree C j)) * u j =
              (∑ i : Fin N, C j i) / Real.sqrt (vertexDegree C j) * u j := by
          rw [Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsym i j]
        rw [hfac]
        change vertexDegree C j / Real.sqrt (vertexDegree C j) * u j =
          Real.sqrt (vertexDegree C j) * u j
        have hdiv_sqrt : vertexDegree C j / Real.sqrt (vertexDegree C j) = Real.sqrt (vertexDegree C j) := by
          rw [div_eq_iff (hsqrt_ne j), Real.mul_self_sqrt (le_of_lt (hdeg j))]
        rw [hdiv_sqrt]
      rw [h2, sub_self]
    have hdir : ∑ i : Fin N, u i * normLaplacian C u i = normDirichletEnergy C u := by
      unfold normLaplacian normDirichletEnergy
      have hlhs :
          ∑ i : Fin N, u i * (u i - ∑ j : Fin N, (C i j / Real.sqrt (vertexDegree C i * vertexDegree C j)) * u j) =
            (∑ i : Fin N, u i ^ 2) -
              ∑ i : Fin N, ∑ j : Fin N,
                C i j * (u i / Real.sqrt (vertexDegree C i)) * (u j / Real.sqrt (vertexDegree C j)) := by
        have hc :
            ∑ i : Fin N, u i * (u i - ∑ j : Fin N, (C i j / Real.sqrt (vertexDegree C i * vertexDegree C j)) * u j) =
              ∑ i : Fin N, (u i ^ 2 - ∑ j : Fin N,
                C i j * (u i / Real.sqrt (vertexDegree C i)) * (u j / Real.sqrt (vertexDegree C j))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_sub, Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.sqrt_mul (le_of_lt (hdeg i))]
            field_simp [hsqrt_ne i, hsqrt_ne j]
        rw [hc, Finset.sum_sub_distrib]
      have hsq_sum :
          ∑ i : Fin N, ∑ j : Fin N, C i j * (u i / Real.sqrt (vertexDegree C i)) ^ 2 =
            ∑ i : Fin N, u i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul]
        change vertexDegree C i * (u i / Real.sqrt (vertexDegree C i)) ^ 2 = u i ^ 2
        rw [div_pow, Real.sq_sqrt (le_of_lt (hdeg i))]
        field_simp [ne_of_gt (hdeg i)]
      have hsq_sum2 :
          ∑ i : Fin N, ∑ j : Fin N, C i j * (u j / Real.sqrt (vertexDegree C j)) ^ 2 =
            ∑ i : Fin N, u i ^ 2 := by
        rw [Finset.sum_comm]
        have heq :
            ∑ j : Fin N, ∑ i : Fin N, C i j * (u j / Real.sqrt (vertexDegree C j)) ^ 2 =
              ∑ j : Fin N, ∑ i : Fin N, C j i * (u j / Real.sqrt (vertexDegree C j)) ^ 2 :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hsym i j]
        rw [heq]
        exact hsq_sum
      have hexp :
          ∑ i : Fin N, ∑ j : Fin N,
              C i j * (u i / Real.sqrt (vertexDegree C i) - u j / Real.sqrt (vertexDegree C j)) ^ 2 =
            (∑ i : Fin N, ∑ j : Fin N, C i j * (u i / Real.sqrt (vertexDegree C i)) ^ 2) +
            (∑ i : Fin N, ∑ j : Fin N, C i j * (u j / Real.sqrt (vertexDegree C j)) ^ 2) -
            2 * (∑ i : Fin N, ∑ j : Fin N,
              C i j * (u i / Real.sqrt (vertexDegree C i)) * (u j / Real.sqrt (vertexDegree C j))) := by
        have hrew :
            ∑ i : Fin N, ∑ j : Fin N,
                C i j * (u i / Real.sqrt (vertexDegree C i) - u j / Real.sqrt (vertexDegree C j)) ^ 2 =
              ∑ i : Fin N, ∑ j : Fin N,
                (C i j * (u i / Real.sqrt (vertexDegree C i)) ^ 2 +
                  C i j * (u j / Real.sqrt (vertexDegree C j)) ^ 2 -
                  2 * (C i j * (u i / Real.sqrt (vertexDegree C i)) * (u j / Real.sqrt (vertexDegree C j)))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlhs, hexp, hsq_sum, hsq_sum2]
      ring
    have hdir_nn : 0 ≤ normDirichletEnergy C u := by
      unfold normDirichletEnergy
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
      have := hnn i j
      positivity
    exact ⟨hnull, hcons, hdir, hdir_nn⟩
  · -- Concrete 3-node path counterexample for unweighted mass non-conservation of normLaplacian
    have hd0 : vertexDegree path3Adj (0 : Fin 3) = 1 := by
      simp [vertexDegree, path3Adj, Fin.sum_univ_three]
    have hd1 : vertexDegree path3Adj (1 : Fin 3) = 2 := by
      simp [vertexDegree, path3Adj, Fin.sum_univ_three]; norm_num
    have hd2 : vertexDegree path3Adj (2 : Fin 3) = 1 := by
      simp [vertexDegree, path3Adj, Fin.sum_univ_three]
    have hval : ∑ i : Fin 3, normLaplacian path3Adj (oneHot (0 : Fin 3)) i = 1 - 1 / Real.sqrt 2 := by
      simp only [Fin.sum_univ_three, normLaplacian, oneHot]
      rw [hd0, hd1, hd2]
      simp [path3Adj]
      ring
    refine ⟨hval, ?_⟩
    rw [hval]
    have hsq2 : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hdiv : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (by linarith)]
      exact hsq2
    linarith

/-! ### Theorem Suite 5: Coupled AND Invariants, Tangle Irreversibility, CSF Tau & Verbatim Erratum 3 -/

/-- **Suite 5 (`Eqs. 1-4`, `Methods`, `Fig. 2`)**:
    Proves the global coupled Aggregation-Network-Diffusion (AND) invariants and **Verbatim Erratum 3**:
    (1) boundary quasi-positivity of the coupled ODE right-hand side (nonnegative concentrations
    remain nonnegative); (2) exact brain-wide truncated mass rate inequality
    `sum_i sum_{m=1}^M m (andRHS U)_m(i) <= c_2 f_tau(t)` (network diffusion cancels identically),
    showing that any trajectory starting from `U(0) = 0` obeys the global monomer budget ceiling
    `c_2 sigma_f`; (3) regional and brain-wide tangle monotonicity (`d tau_M / dt >= 0`), proving
    tangles are strictly immobile in Eq. (3) (**Erratum 3a** vs. Methods prose claiming `d_M = 0`
    was avoided) and can NEVER fall back (**Erratum 3c** vs. Fig. 2 caption); and (4) exact
    decomposition of Eq. (4) CSF tau `tau_CSF^verbatim = tau_CSF^soluble + d_M T_M >= d_M T_M > 0`,
    proving the permanent non-decreasing tangle floor whenever `d_M > 0` (**Erratum 3b**). -/
theorem solution_coupled_and_invariants_and_erratum3
    {N M : ℕ} (hM : 2 ≤ M) (C : Fin N → Fin N → ℝ)
    (hC_sym : ∀ i j, C i j = C j i) (hC_nn : ∀ i j, 0 ≤ C i j)
    (v_seed : Fin N) (β c1 c2 σ_f : ℝ)
    (hβ : 0 ≤ β) (hc1 : 0 < c1) (hc2 : 0 < c2) (hσf : 0 < σ_f)
    (a : ℕ → ℕ → ℝ) (ha_sym : ∀ j k, a j k = a k j) (ha_nn : ∀ j k, 0 ≤ a j k)
    (d : ℕ → ℝ) (hd_nn : ∀ m, 0 ≤ d m)
    (U : ℕ → Fin N → ℝ) (hU_nn : ∀ m ∈ Finset.Icc 1 M, ∀ i : Fin N, 0 ≤ U m i)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ m ∈ Finset.Icc 1 M, ∀ i : Fin N, U m i = 0 →
      0 ≤ andRHS M C v_seed β c1 c2 σ_f a d U t m i) ∧
    (∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * andRHS M C v_seed β c1 c2 σ_f a d U t m i =
      c2 * gammaKernel σ_f t -
        (c1 / 2) * (∑ i : Fin N, ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
          if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * U j i * U k i else 0) -
        c1 * ∑ i : Fin N, U M i * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * U m i) ∧
    (∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * andRHS M C v_seed β c1 c2 σ_f a d U t m i ≤
      c2 * gammaKernel σ_f t) ∧
    (∀ i : Fin N,
      andRHS M C v_seed β c1 c2 σ_f a d U t M i = smolReactionTangle M c1 a (fun k => U k i) ∧
      0 ≤ andRHS M C v_seed β c1 c2 σ_f a d U t M i) ∧
    (0 ≤ ∑ i : Fin N, andRHS M C v_seed β c1 c2 σ_f a d U t M i) ∧
    (csfTauVerbatim M d U = csfTauSolubleOnly M d U + d M * brainTotalSpecies U M) ∧
    (d M * brainTotalSpecies U M ≤ csfTauVerbatim M d U) ∧
    (0 < d M → 0 < brainTotalSpecies U M →
      csfTauSolubleOnly M d U < csfTauVerbatim M d U ∧
      ((∀ m ∈ Finset.Icc 1 (M - 1), ∀ i : Fin N, U m i = 0) →
        csfTauSolubleOnly M d U = 0 ∧ 0 < csfTauVerbatim M d U)) := by
  have hM1 : 1 ≤ M := by omega
  have hM_ne1 : M ≠ 1 := by omega
  have hM_not_lt : ¬ M < M := Nat.lt_irrefl M
  -- Coupled mass-rate exact identity
  have hmass_id :
      ∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * andRHS M C v_seed β c1 c2 σ_f a d U t m i =
        c2 * gammaKernel σ_f t -
          (c1 / 2) * (∑ i : Fin N, ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
            if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * U j i * U k i else 0) -
          c1 * ∑ i : Fin N, U M i * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * U m i := by
    have hsplit :
        ∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * andRHS M C v_seed β c1 c2 σ_f a d U t m i =
          (∑ m ∈ Finset.Icc 1 M, ∑ i : Fin N,
              (m : ℝ) * (if m < M then -β * d m * graphLaplacian C (U m) i else 0)) +
          (∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * smolReaction M c1 a (fun k => U k i) m) +
          (∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M,
              (m : ℝ) * (if m = 1 then c2 * focalSeeding v_seed σ_f t i else 0)) := by
      have h1 :
          ∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * andRHS M C v_seed β c1 c2 σ_f a d U t m i =
            (∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M,
              (m : ℝ) * (if m < M then -β * d m * graphLaplacian C (U m) i else 0)) +
            (∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * smolReaction M c1 a (fun k => U k i) m) +
            (∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M,
              (m : ℝ) * (if m = 1 then c2 * focalSeeding v_seed σ_f t i else 0)) := by
        simp only [andRHS, mul_add, Finset.sum_add_distrib]
      rw [h1]
      congr 2
      exact Finset.sum_comm
    have hdiff_zero :
        ∑ m ∈ Finset.Icc 1 M, ∑ i : Fin N,
            (m : ℝ) * (if m < M then -β * d m * graphLaplacian C (U m) i else 0) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases hmM : m < M
      · simp only [if_pos hmM]
        have hfac :
            ∑ i : Fin N, (m : ℝ) * (-β * d m * graphLaplacian C (U m) i) =
              ((m : ℝ) * (-β * d m)) * ∑ i : Fin N, graphLaplacian C (U m) i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hfac, graphLaplacian_sum_zero C hC_sym (U m), mul_zero]
      · simp [hmM]
    have hsrc :
        ∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M,
            (m : ℝ) * (if m = 1 then c2 * focalSeeding v_seed σ_f t i else 0) =
          c2 * gammaKernel σ_f t := by
      have hinner : ∀ i : Fin N,
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * (if m = 1 then c2 * focalSeeding v_seed σ_f t i else 0) =
            c2 * focalSeeding v_seed σ_f t i := by
        intro i
        have hrew :
            ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * (if m = 1 then c2 * focalSeeding v_seed σ_f t i else 0) =
              ∑ m ∈ Finset.Icc 1 M, if m = 1 then c2 * focalSeeding v_seed σ_f t i else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs with h1
          · subst h1; simp
          · simp
        rw [hrew, Finset.sum_ite_eq' (Finset.Icc 1 M) 1]
        have h1mem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_refl 1, hM1⟩
        rw [if_pos h1mem]
      simp_rw [hinner, ← Finset.mul_sum]
      unfold focalSeeding
      simp
    have hreac :
        ∑ i : Fin N, ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * smolReaction M c1 a (fun k => U k i) m =
          -(c1 / 2) * (∑ i : Fin N, ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
              if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * U j i * U k i else 0) -
            c1 * ∑ i : Fin N, U M i * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * U m i := by
      have hpt : ∀ i : Fin N,
          ∑ m ∈ Finset.Icc 1 M, (m : ℝ) * smolReaction M c1 a (fun k => U k i) m =
            -(c1 / 2) * (∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
                if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * U j i * U k i else 0) -
              c1 * (U M i * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * U m i) := by
        intro i
        have hi := smol_truncatedMass_reaction_identity hM c1 a (fun k => U k i) ha_sym
        linarith
      simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, hdiff_zero, zero_add, hreac, hsrc]
    ring
  -- Tangle monotonicity
  have htangle_eq : ∀ i : Fin N,
      andRHS M C v_seed β c1 c2 σ_f a d U t M i = smolReactionTangle M c1 a (fun k => U k i) := by
    intro i
    unfold andRHS smolReaction
    rw [if_neg hM_not_lt, if_neg hM_ne1, if_neg hM_not_lt, if_neg hM_ne1]
    ring
  have htangle_nn : ∀ i : Fin N, 0 ≤ andRHS M C v_seed β c1 c2 σ_f a d U t M i := by
    intro i
    rw [htangle_eq i]
    unfold smolReactionTangle
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_)
    split_ifs
    · have hj_nn := hU_nn j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
        have := (Finset.mem_Icc.mp hj).2; omega⟩) i
      have hk_nn := hU_nn k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩) i
      have := ha_nn j k
      positivity
    · exact le_refl 0
  -- CSF decomposition
  have hcsf_eq : csfTauVerbatim M d U = csfTauSolubleOnly M d U + d M * brainTotalSpecies U M := by
    unfold csfTauVerbatim csfTauSolubleOnly
    exact sum_Icc_split_last hM1 (fun m => d m * brainTotalSpecies U m)
  have hcsf_sol_nn : 0 ≤ csfTauSolubleOnly M d U := by
    unfold csfTauSolubleOnly brainTotalSpecies
    refine Finset.sum_nonneg fun m hm => mul_nonneg (hd_nn m) (Finset.sum_nonneg fun i _ => ?_)
    exact hU_nn m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
      have := (Finset.mem_Icc.mp hm).2; omega⟩) i
  refine ⟨?_, hmass_id, ?_, fun i => ⟨htangle_eq i, htangle_nn i⟩,
    Finset.sum_nonneg fun i _ => htangle_nn i, hcsf_eq, by linarith, ?_⟩
  · -- Boundary quasi-positivity
    intro m hm i hU0
    unfold andRHS
    have hdiff_nn : 0 ≤ (if m < M then -β * d m * graphLaplacian C (U m) i else 0) := by
      split_ifs
      · have hlap_le : graphLaplacian C (U m) i ≤ 0 := by
          unfold graphLaplacian
          refine Finset.sum_nonpos fun j _ => ?_
          have hUj := hU_nn m hm j
          have hCij := hC_nn i j
          rw [hU0]
          nlinarith
        have hd_m := hd_nn m
        have hbd : 0 ≤ β * d m := mul_nonneg hβ hd_m
        have hprod : 0 ≤ (β * d m) * (-graphLaplacian C (U m) i) := mul_nonneg hbd (by linarith)
        linarith
      · exact le_refl 0
    have hreac_nn : 0 ≤ smolReaction M c1 a (fun k => U k i) m := by
      have h3 := solution_smoluchowski_conservation_and_errata1_2 hM c1 hc1 a ha_sym ha_nn
        (fun k => U k i) (fun k hk => hU_nn k hk i)
      exact h3.2.2.2.2.2.1 m hm hU0
    have hsrc_nn : 0 ≤ (if m = 1 then c2 * focalSeeding v_seed σ_f t i else 0) := by
      split_ifs
      · unfold focalSeeding
        split_ifs
        · unfold gammaKernel
          have he := Real.exp_pos (-t / σ_f)
          positivity
        · simp
      · exact le_refl 0
    linarith
  · -- Coupled truncated mass rate <= c2 * f_tau(t)
    rw [hmass_id]
    have hs1 : 0 ≤ ∑ i : Fin N, ∑ j ∈ Finset.Icc 1 (M - 1), ∑ k ∈ Finset.Icc 1 (M - 1),
        if M ≤ j + k then (((j + k : ℕ) : ℝ) - (M : ℝ)) * a j k * U j i * U k i else 0 := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_
      split_ifs with hge
      · have hdiff : (0 : ℝ) ≤ ((j + k : ℕ) : ℝ) - (M : ℝ) := by
          have : (M : ℝ) ≤ ((j + k : ℕ) : ℝ) := by exact_mod_cast hge
          linarith
        have hj_nn := hU_nn j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
          have := (Finset.mem_Icc.mp hj).2; omega⟩) i
        have hk_nn := hU_nn k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
          have := (Finset.mem_Icc.mp hk).2; omega⟩) i
        have := ha_nn j k
        positivity
      · exact le_refl 0
    have hs2 : 0 ≤ ∑ i : Fin N, U M i * ∑ m ∈ Finset.Icc 1 (M - 1), (m : ℝ) * a m M * U m i := by
      refine Finset.sum_nonneg fun i _ => ?_
      have hUM := hU_nn M (Finset.mem_Icc.mpr ⟨hM1, le_refl M⟩) i
      refine mul_nonneg hUM (Finset.sum_nonneg fun m hm => ?_)
      have hUm := hU_nn m (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, by
        have := (Finset.mem_Icc.mp hm).2; omega⟩) i
      have := ha_nn m M
      positivity
    nlinarith
  · -- Strict CSF tangle-floor gap (Erratum 3b)
    intro hdM_pos hTM_pos
    have hprod : 0 < d M * brainTotalSpecies U M := mul_pos hdM_pos hTM_pos
    refine ⟨by linarith, ?_⟩
    intro hvanish
    have hsol0 : csfTauSolubleOnly M d U = 0 := by
      unfold csfTauSolubleOnly brainTotalSpecies
      refine Finset.sum_eq_zero fun m hm => ?_
      have hinner : ∑ i : Fin N, U m i = 0 := Finset.sum_eq_zero fun i _ => hvanish m hm i
      rw [hinner, mul_zero]
    exact ⟨hsol0, by linarith⟩

/-! ### Theorem Suite 6: Bimolecular Time Scaling, Cauchy-Schwarz Dilution & Verbatim Errata 4-5 -/

/-- **Suite 6 (`Fig. 3`, `Table 2`)**:
    Proves: (1) exact ODE solution and half-life `t_{1/2} = 1 / (k u_0)` of bimolecular
    coagulation `u' = -k u^2`, establishing strict inverse scaling of settling duration with
    monomer concentration/production rate `c_2`; (2) exact Cauchy-Schwarz spatial-dilution bounds
    `S^2 / N <= sum_i x_i^2 <= S^2` with equality at uniform spread (`beta -> infty`, slowing
    coagulation by a factor of `N = 86` and lengthening settling time) vs. focal concentration
    (`beta = 0`); (3) **Verbatim Erratum 4** (formal proof that Fig. 3C plot, Fig. 3C caption,
    and Results prose make three pairwise-contradictory monotonicity claims on `t_peak(c_2, beta)`);
    and (4) **Verbatim Erratum 5** (proving Table 2 footnote's `tangle = prodrate^alpha` without
    prefactor `K(beta)` is strictly `< 1` and strictly reverses Fig. 3B's `beta`-ordering across
    the entire Fig. 3B domain `(0, 0.1]`, alongside sub-linear concavity of `K(beta) c_2^alpha`). -/
theorem solution_fig3_scaling_cauchy_schwarz_and_errata4_5 :
    (∀ k u0 t : ℝ, 0 < k → 0 < u0 → 0 ≤ t →
      HasDerivAt (bimolecularSol k u0) (-k * (bimolecularSol k u0 t) ^ 2) t ∧
      bimolecularSol k u0 0 = u0 ∧
      bimolecularSol k u0 (bimolecularHalfLife k u0) = u0 / 2) ∧
    (∀ k u1 u2 : ℝ, 0 < k → 0 < u1 → u1 < u2 →
      bimolecularHalfLife k u2 < bimolecularHalfLife k u1) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ x : Fin N → ℝ, (∀ i, 0 ≤ x i) →
      (∑ i : Fin N, x i) ^ 2 / (N : ℝ) ≤ sumSq x ∧
      sumSq x ≤ (∑ i : Fin N, x i) ^ 2) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ S : ℝ, ∀ v_seed : Fin N,
      sumSq (fun _ : Fin N => S / (N : ℝ)) = S ^ 2 / (N : ℝ) ∧
      sumSq (fun i : Fin N => S * oneHot v_seed i) = S ^ 2) ∧
    (∀ (T : ℝ → ℝ → ℝ) (c2_lo c2_hi β_lo β_hi : ℝ),
      ¬ ((T c2_hi β_lo < T c2_lo β_lo ∧ T c2_lo β_lo < T c2_lo β_hi) ∧
         (T c2_hi β_lo < T c2_lo β_lo ∧ T c2_lo β_hi < T c2_lo β_lo)) ∧
      ¬ ((T c2_hi β_lo < T c2_lo β_lo ∧ T c2_lo β_lo < T c2_lo β_hi) ∧
         (T c2_lo β_lo < T c2_hi β_lo ∧ T c2_lo β_lo < T c2_lo β_hi)) ∧
      ¬ ((T c2_hi β_lo < T c2_lo β_lo ∧ T c2_lo β_hi < T c2_lo β_lo) ∧
         (T c2_lo β_lo < T c2_hi β_lo ∧ T c2_lo β_lo < T c2_lo β_hi))) ∧
    (∀ x α1 α2 α3 : ℝ, 0 < x → x < 1 → 0 < α1 → α1 < α2 → α2 < α3 →
      0 < powerLawVerbatim x α3 ∧
      powerLawVerbatim x α3 < powerLawVerbatim x α2 ∧
      powerLawVerbatim x α2 < powerLawVerbatim x α1 ∧
      powerLawVerbatim x α1 < 1) ∧
    (∀ c2 : ℝ, 0 < c2 → c2 ≤ (1 : ℝ) / 10 →
      powerLawVerbatim c2 witnessRaj2021Stats.alphaHigh <
        powerLawVerbatim c2 witnessRaj2021Stats.alphaMid ∧
      powerLawVerbatim c2 witnessRaj2021Stats.alphaMid <
        powerLawVerbatim c2 witnessRaj2021Stats.alphaLow ∧
      powerLawVerbatim c2 witnessRaj2021Stats.alphaLow < 1) ∧
    (∀ K c2 α lam : ℝ, 0 < K → 0 < c2 → 0 < α → α < 1 → 1 < lam →
      powerLawRepaired K (lam * c2) α < lam * powerLawRepaired K c2 α) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k u0 t hk hu0 ht
    have hden_pos : 0 < 1 + k * u0 * t := by positivity
    have hden_ne : 1 + k * u0 * t ≠ 0 := ne_of_gt hden_pos
    refine ⟨?_, ?_, ?_⟩
    · have hd : HasDerivAt (fun x : ℝ => 1 + k * u0 * x) (0 + k * u0 * 1) t :=
        (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (k * u0))
      have hdiv := (hasDerivAt_const t u0).div hd hden_ne
      refine hdiv.congr_deriv ?_
      unfold bimolecularSol
      field_simp [hden_ne]
      ring
    · unfold bimolecularSol; simp
    · unfold bimolecularSol bimolecularHalfLife
      have hku : k * u0 ≠ 0 := ne_of_gt (mul_pos hk hu0)
      field_simp [hku]
      ring
  · intro k u1 u2 hk hu1 hlt
    unfold bimolecularHalfLife
    have h1 : 0 < k * u1 := mul_pos hk hu1
    have h2 : k * u1 < k * u2 := mul_lt_mul_of_pos_left hlt hk
    exact div_lt_div_of_pos_left (by norm_num) h1 h2
  · intro N hN x hx
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · rw [div_le_iff₀ hN_pos]
      unfold sumSq
      have hcs :
          0 ≤ ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      have hexp :
          ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 =
            2 * ((N : ℝ) * ∑ i : Fin N, x i ^ 2 - (∑ i : Fin N, x i) ^ 2) := by
        have hrew :
            ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 =
              ∑ i : Fin N, ∑ j : Fin N, (x i ^ 2 + x j ^ 2 - 2 * (x i * x j)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.sum_mul]
        ring
      linarith
    · unfold sumSq
      have hsq : (∑ i : Fin N, x i) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, x i * x j := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      rw [hsq]
      refine Finset.sum_le_sum fun i _ => ?_
      have hterm : x i ^ 2 = x i * x i := sq (x i)
      rw [hterm]
      exact Finset.single_le_sum (fun j _ => mul_nonneg (hx i) (hx j)) (Finset.mem_univ i)
  · intro N hN S v_seed
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    constructor
    · unfold sumSq
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
      field_simp [hN_ne]
    · unfold sumSq oneHot
      have hrew :
          ∑ i : Fin N, (S * if i = v_seed then 1 else 0) ^ 2 =
            ∑ i : Fin N, if i = v_seed then S ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      rw [hrew]
      simp
  · intro T c2_lo c2_hi β_lo β_hi
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith
  · intro x α1 α2 α3 hx0 hx1 hα1 hα12 hα23
    unfold powerLawVerbatim
    refine ⟨Real.rpow_pos_of_pos hx0 α3,
      Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 hα23,
      Real.rpow_lt_rpow_of_exponent_gt hx0 hx1 hα12,
      Real.rpow_lt_one (le_of_lt hx0) hx1 hα1⟩
  · intro c2 hc2_pos hc2_le
    have hc2_lt1 : c2 < 1 := by linarith
    unfold powerLawVerbatim witnessRaj2021Stats
    refine ⟨Real.rpow_lt_rpow_of_exponent_gt hc2_pos hc2_lt1 (by norm_num),
      Real.rpow_lt_rpow_of_exponent_gt hc2_pos hc2_lt1 (by norm_num),
      Real.rpow_lt_one (le_of_lt hc2_pos) hc2_lt1 (by norm_num)⟩
  · intro K c2 α lam hK hc2 hα0 hα1 hlam
    unfold powerLawRepaired
    rw [Real.mul_rpow (by linarith) (le_of_lt hc2)]
    have hlt : lam ^ α < lam := by
      have h := Real.rpow_lt_rpow_of_exponent_lt hlam hα1
      simpa using h
    have hc2_pow : 0 < c2 ^ α := Real.rpow_pos_of_pos hc2 α
    have hKc2 : 0 < K * c2 ^ α := mul_pos hK hc2_pow
    nlinarith

/-! ### Theorem Suite 7: Early-Time Pearson Seed Limit (`t = 0` vs. `t -> 0+`) & AD Benchmarks -/

/-- **Suite 7 (`Table 1`, `Table 2`, `Figs. 2-6`)**:
    Proves: (1) exact positive scale invariance of Pearson `R` (explaining the late-time plateau
    of `R(t)` under growing tangle burden in Results); (2) exact `0/0` degeneracy of Pearson `R`
    at `t = 0` under zero initial pathology `tau_m(v, 0) = 0`, contrasted with the exact
    closed-form right-hand limit `R(e_seed, y) = (y_seed - y_bar) / sqrt(((N - 1)/N) sum (y_i - y_bar)^2)`
    and sign criterion `R(e_seed, y) > 0 <-> y_seed > y_bar`; and (3) complete quantitative
    verification of Table 1 nominal parameters, Table 2 RMSE reductions across all three
    transmissibility regimes, ADNI + Korea empirical cohort totals, and EC vs. putamen
    seed-specificity correlation hierarchy. -/
theorem solution_pearson_seed_limit_and_ad_witnesses :
    (∀ {N : ℕ} (c : ℝ), 0 < c → ∀ x y : Fin N → ℝ,
      pearsonCorr (fun i => c * x i) y = pearsonCorr x y) ∧
    (∀ {N : ℕ} (y : Fin N → ℝ),
      sampleCov (fun _ : Fin N => (0 : ℝ)) (fun _ : Fin N => (0 : ℝ)) = 0 ∧
      sampleCov (fun _ : Fin N => (0 : ℝ)) y = 0) ∧
    (∀ {N : ℕ}, 2 ≤ N → ∀ (v_seed : Fin N) (y : Fin N → ℝ),
      sampleMean (oneHot v_seed) = 1 / (N : ℝ) ∧
      sampleCov (oneHot v_seed) (oneHot v_seed) = ((N : ℝ) - 1) / (N : ℝ) ∧
      sampleCov (oneHot v_seed) y = y v_seed - sampleMean y ∧
      pearsonCorr (oneHot v_seed) y =
        (y v_seed - sampleMean y) / Real.sqrt ((((N : ℝ) - 1) / (N : ℝ)) * sampleCov y y) ∧
      (0 < sampleCov y y →
        (0 < pearsonCorr (oneHot v_seed) y ↔ sampleMean y < y v_seed))) ∧
    (witnessRaj2021Stats.nKoreaAD + witnessRaj2021Stats.nKoreaAMCI + witnessRaj2021Stats.nKoreaNAMCI =
        witnessRaj2021Stats.nKoreaTotalPatients ∧
      witnessRaj2021Stats.nAdniAD + witnessRaj2021Stats.nAdniLMCI + witnessRaj2021Stats.nAdniEMCI = 421) ∧
    (witnessRaj2021Stats.powRmseLow < witnessRaj2021Stats.linRmseLow ∧
      witnessRaj2021Stats.powRmseMid < witnessRaj2021Stats.linRmseMid ∧
      witnessRaj2021Stats.powRmseHigh < witnessRaj2021Stats.linRmseHigh ∧
      (witnessRaj2021Stats.linRmseLow - witnessRaj2021Stats.powRmseLow) /
        witnessRaj2021Stats.linRmseLow > (4 : ℝ) / 5 ∧
      (witnessRaj2021Stats.linRmseMid - witnessRaj2021Stats.powRmseMid) /
        witnessRaj2021Stats.linRmseMid > (3 : ℝ) / 5 ∧
      (witnessRaj2021Stats.linRmseHigh - witnessRaj2021Stats.powRmseHigh) /
        witnessRaj2021Stats.linRmseHigh > (59 : ℝ) / 100) ∧
    (witnessRaj2021Stats.rPeakADPutamen < witnessRaj2021Stats.rStartAD ∧
      witnessRaj2021Stats.rStartAD < witnessRaj2021Stats.rCSF ∧
      witnessRaj2021Stats.rCSF < witnessRaj2021Stats.rStartAMCI ∧
      witnessRaj2021Stats.rStartAMCI < witnessRaj2021Stats.rPeakADEC ∧
      witnessRaj2021Stats.rPeakADEC < witnessRaj2021Stats.rPeakLMCIaMCI) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N c hc x y
    unfold pearsonCorr
    have hmean : sampleMean (fun i => c * x i) = c * sampleMean x := by
      unfold sampleMean
      rw [← Finset.mul_sum]
      ring
    have hcov_xy : sampleCov (fun i => c * x i) y = c * sampleCov x y := by
      unfold sampleCov
      rw [hmean, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hcov_xx : sampleCov (fun i => c * x i) (fun i => c * x i) = c ^ 2 * sampleCov x x := by
      unfold sampleCov
      rw [hmean, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hcov_xy, hcov_xx]
    have hsq_mul : c ^ 2 * sampleCov x x * sampleCov y y = c ^ 2 * (sampleCov x x * sampleCov y y) := by
      ring
    rw [hsq_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]
    have hc_ne : c ≠ 0 := ne_of_gt hc
    exact mul_div_mul_left (sampleCov x y) (Real.sqrt (sampleCov x x * sampleCov y y)) hc_ne
  · intro N y
    constructor <;> simp [sampleCov, sampleMean]
  · intro N hN v_seed y
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hmean : sampleMean (oneHot v_seed) = 1 / (N : ℝ) := by
      unfold sampleMean oneHot
      simp [one_div]
    have hcov_ee : sampleCov (oneHot v_seed) (oneHot v_seed) = ((N : ℝ) - 1) / (N : ℝ) := by
      unfold sampleCov
      rw [hmean]
      have hrew :
          ∑ i : Fin N, (oneHot v_seed i - 1 / (N : ℝ)) * (oneHot v_seed i - 1 / (N : ℝ)) =
            (∑ i : Fin N, oneHot v_seed i * oneHot v_seed i) -
              (2 / (N : ℝ)) * (∑ i : Fin N, oneHot v_seed i) +
              ∑ _i : Fin N, (1 / (N : ℝ)) ^ 2 := by
        have h1 :
            ∑ i : Fin N, (oneHot v_seed i - 1 / (N : ℝ)) * (oneHot v_seed i - 1 / (N : ℝ)) =
              ∑ i : Fin N, (oneHot v_seed i * oneHot v_seed i -
                (2 / (N : ℝ)) * oneHot v_seed i + (1 / (N : ℝ)) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hrew]
      have hs1 : ∑ i : Fin N, oneHot v_seed i = 1 := by simp [oneHot]
      have hs2 : ∑ i : Fin N, oneHot v_seed i * oneHot v_seed i = 1 := by
        have hc : ∑ i : Fin N, oneHot v_seed i * oneHot v_seed i =
            ∑ i : Fin N, if i = v_seed then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i _ => by unfold oneHot; split_ifs <;> ring
        rw [hc]; simp
      rw [hs1, hs2]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_ne]
      ring
    have hcov_ey : sampleCov (oneHot v_seed) y = y v_seed - sampleMean y := by
      unfold sampleCov
      rw [hmean]
      have h1 :
          ∑ i : Fin N, (oneHot v_seed i - 1 / (N : ℝ)) * (y i - sampleMean y) =
            (∑ i : Fin N, oneHot v_seed i * (y i - sampleMean y)) -
              (1 / (N : ℝ)) * ∑ i : Fin N, (y i - sampleMean y) := by
        have hc :
            ∑ i : Fin N, (oneHot v_seed i - 1 / (N : ℝ)) * (y i - sampleMean y) =
              ∑ i : Fin N, (oneHot v_seed i * (y i - sampleMean y) -
                (1 / (N : ℝ)) * (y i - sampleMean y)) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hc, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hzero : ∑ i : Fin N, (y i - sampleMean y) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        unfold sampleMean
        field_simp [hN_ne]
        ring
      have hhot : ∑ i : Fin N, oneHot v_seed i * (y i - sampleMean y) = y v_seed - sampleMean y := by
        have hc :
            ∑ i : Fin N, oneHot v_seed i * (y i - sampleMean y) =
              ∑ i : Fin N, if i = v_seed then (y i - sampleMean y) else 0 := by
          refine Finset.sum_congr rfl fun i _ => by unfold oneHot; split_ifs <;> ring
        rw [hc]; simp
      rw [h1, hhot, hzero, mul_zero, sub_zero]
    have hcorr : pearsonCorr (oneHot v_seed) y =
        (y v_seed - sampleMean y) / Real.sqrt ((((N : ℝ) - 1) / (N : ℝ)) * sampleCov y y) := by
      unfold pearsonCorr
      rw [hcov_ey, hcov_ee]
    refine ⟨hmean, hcov_ee, hcov_ey, hcorr, ?_⟩
    intro hvar_pos
    rw [hcorr]
    have hden_pos : 0 < Real.sqrt ((((N : ℝ) - 1) / (N : ℝ)) * sampleCov y y) := by
      refine Real.sqrt_pos.mpr ?_
      have hfrac : 0 < ((N : ℝ) - 1) / (N : ℝ) := div_pos (by linarith) hN_pos
      exact mul_pos hfrac hvar_pos
    rw [div_pos_iff_of_pos_right hden_pos]
    exact sub_pos
  · unfold witnessRaj2021Stats; norm_num
  · unfold witnessRaj2021Stats; norm_num
  · unfold witnessRaj2021Stats; norm_num

end

end BioProblems.AlzheimerTauAggregationDiffusion
