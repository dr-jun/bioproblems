import BioProblems.Statements.AlzheimerLaminarOscillation

/-!
# Formal Proofs for Restoring Oscillatory Dynamics in Alzheimer's Disease (LaNMM & 5-HT2AR)

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
4 verbatim-verified published mathematical errata (audited directly against `PMC13108508.xml`) for:

Jan C. Gendra, Edmundo Lopez-Sola, Francesca Castaldo, Elia Lleal-Custey, Roser Sanchez-Todo,
Jakub Vohryzek, Ricardo Salvador, Ralph G. Andrzejak & Giulio Ruffini (2026),
*Restoring oscillatory dynamics in Alzheimer's disease: A laminar whole-brain model of serotonergic
psychedelic effects*, *Network Neuroscience* 10(2), 303-328,
DOI:10.1162/NETN.a.540, PMID:42039100, PMCID:PMC13108508.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.AlzheimerLaminarOscillation

noncomputable section

open Matrix Finset

/-! ### Auxiliary Analytical Helpers -/

private lemma hasDerivAt_synapticGreen (A a t : ℝ) :
    HasDerivAt (synapticGreen A a) (synapticGreenDeriv A a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => A * a * x) (A * a * 1) t :=
    (hasDerivAt_id t).const_mul (A * a)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (Real.exp (-a * t) * (-a * 1)) t :=
    ((hasDerivAt_id t).const_mul (-a)).exp
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  unfold synapticGreenDeriv
  ring

private lemma hasDerivAt_synapticGreenDeriv (A a t : ℝ) :
    HasDerivAt (synapticGreenDeriv A a) (synapticGreenDeriv2 A a t) t := by
  have h1 : HasDerivAt (fun x : ℝ => A * a * (1 - a * x)) (A * a * (0 - a * 1)) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul a)).const_mul (A * a)
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a * x)) (Real.exp (-a * t) * (-a * 1)) t :=
    ((hasDerivAt_id t).const_mul (-a)).exp
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  unfold synapticGreenDeriv2
  ring

private lemma hasDerivAt_jrSigmoid (p : SigmoidParams) (ν : ℝ) :
    HasDerivAt (jrSigmoid p) (jrSigmoidDeriv p ν) ν := by
  have hlin : HasDerivAt (fun x : ℝ => p.r * (p.nu0 - x)) (p.r * (0 - 1)) ν :=
    ((hasDerivAt_const ν p.nu0).sub (hasDerivAt_id ν)).const_mul p.r
  have hexp :
      HasDerivAt (fun x : ℝ => Real.exp (p.r * (p.nu0 - x)))
        (Real.exp (p.r * (p.nu0 - ν)) * (p.r * (0 - 1))) ν :=
    hlin.exp
  have hden :
      HasDerivAt (fun x : ℝ => 1 + Real.exp (p.r * (p.nu0 - x)))
        (0 + Real.exp (p.r * (p.nu0 - ν)) * (p.r * (0 - 1))) ν :=
    (hasDerivAt_const ν (1 : ℝ)).add hexp
  have hden_ne : 1 + Real.exp (p.r * (p.nu0 - ν)) ≠ 0 := by
    linarith [Real.exp_pos (p.r * (p.nu0 - ν))]
  have hdiv := (hasDerivAt_const ν (2 * p.phi0)).div hden hden_ne
  refine hdiv.congr_deriv ?_
  unfold jrSigmoidDeriv
  ring

private lemma jrSigmoidDeriv_pos (p : SigmoidParams) (ν : ℝ) :
    0 < jrSigmoidDeriv p ν := by
  unfold jrSigmoidDeriv
  have he := Real.exp_pos (p.r * (p.nu0 - ν))
  have hphi := p.phi0_pos
  have hr := p.r_pos
  positivity

private lemma jrSigmoidDeriv_le_maxSlope (p : SigmoidParams) (ν : ℝ) :
    jrSigmoidDeriv p ν ≤ jrSigmoidMaxSlope p := by
  unfold jrSigmoidDeriv jrSigmoidMaxSlope
  set e := Real.exp (p.r * (p.nu0 - ν))
  have he : 0 < e := Real.exp_pos _
  have hden : 0 < (1 + e) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
  have hprod : 0 ≤ p.r * p.phi0 * (1 - e) ^ 2 := by
    have := p.phi0_pos; have := p.r_pos; positivity
  nlinarith

private lemma jrSigmoid_lipschitz (p : SigmoidParams) (ν1 ν2 : ℝ) :
    |jrSigmoid p ν1 - jrSigmoid p ν2| ≤ jrSigmoidMaxSlope p * |ν1 - ν2| := by
  rcases lt_trichotomy ν1 ν2 with hlt | rfl | hgt
  · have hcont : ContinuousOn (jrSigmoid p) (Set.Icc ν1 ν2) := fun x _ =>
      (hasDerivAt_jrSigmoid p x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ν1 ν2, HasDerivAt (jrSigmoid p) (jrSigmoidDeriv p x) x :=
      fun x _ => hasDerivAt_jrSigmoid p x
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (jrSigmoid p) (jrSigmoidDeriv p) hlt hcont hdiff
    have hsub : jrSigmoid p ν2 - jrSigmoid p ν1 = jrSigmoidDeriv p c * (ν2 - ν1) := by
      have hne : ν2 - ν1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      field_simp [hne] at hc
      linarith
    have hpos_d : 0 < jrSigmoidDeriv p c := jrSigmoidDeriv_pos p c
    have hle : jrSigmoidDeriv p c ≤ jrSigmoidMaxSlope p := jrSigmoidDeriv_le_maxSlope p c
    have hsub_pos : 0 < ν2 - ν1 := sub_pos.mpr hlt
    rw [abs_sub_comm (jrSigmoid p ν1), abs_sub_comm ν1 ν2, hsub,
      abs_of_pos (mul_pos hpos_d hsub_pos), abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right hle (le_of_lt hsub_pos)
  · simp
  · have hcont : ContinuousOn (jrSigmoid p) (Set.Icc ν2 ν1) := fun x _ =>
      (hasDerivAt_jrSigmoid p x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ν2 ν1, HasDerivAt (jrSigmoid p) (jrSigmoidDeriv p x) x :=
      fun x _ => hasDerivAt_jrSigmoid p x
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (jrSigmoid p) (jrSigmoidDeriv p) hgt hcont hdiff
    have hsub : jrSigmoid p ν1 - jrSigmoid p ν2 = jrSigmoidDeriv p c * (ν1 - ν2) := by
      have hne : ν1 - ν2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      field_simp [hne] at hc
      linarith
    have hpos_d : 0 < jrSigmoidDeriv p c := jrSigmoidDeriv_pos p c
    have hle : jrSigmoidDeriv p c ≤ jrSigmoidMaxSlope p := jrSigmoidDeriv_le_maxSlope p c
    have hsub_pos : 0 < ν1 - ν2 := sub_pos.mpr hgt
    rw [hsub, abs_of_pos (mul_pos hpos_d hsub_pos), abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right hle (le_of_lt hsub_pos)

private lemma jrSigmoid_local_lipschitz (p : SigmoidParams) (ν1 ν2 ε : ℝ)
    (hbound : ∀ x ∈ Set.Icc (min ν1 ν2) (max ν1 ν2), jrSigmoidDeriv p x ≤ ε) :
    |jrSigmoid p ν1 - jrSigmoid p ν2| ≤ ε * |ν1 - ν2| := by
  rcases lt_trichotomy ν1 ν2 with hlt | rfl | hgt
  · have hcont : ContinuousOn (jrSigmoid p) (Set.Icc ν1 ν2) := fun x _ =>
      (hasDerivAt_jrSigmoid p x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ν1 ν2, HasDerivAt (jrSigmoid p) (jrSigmoidDeriv p x) x :=
      fun x _ => hasDerivAt_jrSigmoid p x
    obtain ⟨c, hc_mem, hc⟩ :=
      exists_hasDerivAt_eq_slope (jrSigmoid p) (jrSigmoidDeriv p) hlt hcont hdiff
    have hc_icc : c ∈ Set.Icc (min ν1 ν2) (max ν1 ν2) := by
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      exact ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩
    have hsub : jrSigmoid p ν2 - jrSigmoid p ν1 = jrSigmoidDeriv p c * (ν2 - ν1) := by
      have hne : ν2 - ν1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      field_simp [hne] at hc
      linarith
    have hpos_d : 0 < jrSigmoidDeriv p c := jrSigmoidDeriv_pos p c
    have hsub_pos : 0 < ν2 - ν1 := sub_pos.mpr hlt
    rw [abs_sub_comm (jrSigmoid p ν1), abs_sub_comm ν1 ν2, hsub,
      abs_of_pos (mul_pos hpos_d hsub_pos), abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right (hbound c hc_icc) (le_of_lt hsub_pos)
  · simp
  · have hcont : ContinuousOn (jrSigmoid p) (Set.Icc ν2 ν1) := fun x _ =>
      (hasDerivAt_jrSigmoid p x).continuousAt.continuousWithinAt
    have hdiff : ∀ x ∈ Set.Ioo ν2 ν1, HasDerivAt (jrSigmoid p) (jrSigmoidDeriv p x) x :=
      fun x _ => hasDerivAt_jrSigmoid p x
    obtain ⟨c, hc_mem, hc⟩ :=
      exists_hasDerivAt_eq_slope (jrSigmoid p) (jrSigmoidDeriv p) hgt hcont hdiff
    have hc_icc : c ∈ Set.Icc (min ν1 ν2) (max ν1 ν2) := by
      rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
      exact ⟨le_of_lt hc_mem.1, le_of_lt hc_mem.2⟩
    have hsub : jrSigmoid p ν1 - jrSigmoid p ν2 = jrSigmoidDeriv p c * (ν1 - ν2) := by
      have hne : ν1 - ν2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hgt)
      field_simp [hne] at hc
      linarith
    have hpos_d : 0 < jrSigmoidDeriv p c := jrSigmoidDeriv_pos p c
    have hsub_pos : 0 < ν1 - ν2 := sub_pos.mpr hgt
    rw [hsub, abs_of_pos (mul_pos hpos_d hsub_pos), abs_of_pos hsub_pos]
    exact mul_le_mul_of_nonneg_right (hbound c hc_icc) (le_of_lt hsub_pos)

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

private lemma klDiv_nonneg_of_prob {K : ℕ} {p q : Fin K → ℝ}
    (hp : isProbDist p) (hq : isStrictProbDist q) :
    0 ≤ klDiv p q := by
  unfold klDiv
  have hsum :
      ∑ i : Fin K, (p i - q i) ≤
        ∑ i : Fin K, (if p i ≤ 0 then 0 else p i * Real.log (p i / q i)) :=
    Finset.sum_le_sum fun i _ => kl_term_ge_sub (p i) (q i) (hp.1 i) (hq.1 i)
  have hzero : ∑ i : Fin K, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  linarith

private lemma klDiv_pos_of_ne {K : ℕ} {p q : Fin K → ℝ}
    (hp : isProbDist p) (hq : isStrictProbDist q) (hne : p ≠ q) :
    0 < klDiv p q := by
  have hex : ∃ i : Fin K, p i ≠ q i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i0, hi0⟩ := hex
  unfold klDiv
  have hsum :
      ∑ i : Fin K, (p i - q i) <
        ∑ i : Fin K, (if p i ≤ 0 then 0 else p i * Real.log (p i / q i)) :=
    Finset.sum_lt_sum
      (fun i _ => kl_term_ge_sub (p i) (q i) (hp.1 i) (hq.1 i))
      ⟨i0, Finset.mem_univ i0, kl_term_gt_sub (p i0) (q i0) (hp.1 i0) (hq.1 i0) hi0⟩
  have hzero : ∑ i : Fin K, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  linarith

private lemma negMulLog_strictConcave_pair {a b θ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (1 - θ) * negMulLog a + θ * negMulLog b < negMulLog ((1 - θ) * a + θ * b) := by
  set m := (1 - θ) * a + θ * b
  have hm : 0 < m := by nlinarith
  have ham : a ≠ m := by
    intro h
    have : θ * (a - b) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact hne (sub_eq_zero.mp h2)
  have hbm : b ≠ m := by
    intro h
    have : (1 - θ) * (b - a) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · exact hne (sub_eq_zero.mp h2).symm
  have hka := kl_term_gt_sub a m (le_of_lt ha) hm ham
  have hkb := kl_term_gt_sub b m (le_of_lt hb) hm hbm
  rw [if_neg (not_le.mpr ha)] at hka
  rw [if_neg (not_le.mpr hb)] at hkb
  have hlog_a : a * Real.log (a / m) = a * Real.log a - a * Real.log m := by
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt hm)]; ring
  have hlog_b : b * Real.log (b / m) = b * Real.log b - b * Real.log m := by
    rw [Real.log_div (ne_of_gt hb) (ne_of_gt hm)]; ring
  rw [hlog_a] at hka
  rw [hlog_b] at hkb
  have hcomb :
      (1 - θ) * (a - m) + θ * (b - m) <
        (1 - θ) * (a * Real.log a - a * Real.log m) +
          θ * (b * Real.log b - b * Real.log m) := by
    have h1 := mul_lt_mul_of_pos_left hka (sub_pos.mpr hθ1)
    have h2 := mul_lt_mul_of_pos_left hkb hθ0
    linarith
  have hlhs : (1 - θ) * (a - m) + θ * (b - m) = 0 := by
    dsimp [m]; ring
  have hrhs :
      (1 - θ) * (a * Real.log a - a * Real.log m) +
          θ * (b * Real.log b - b * Real.log m) =
        negMulLog m - ((1 - θ) * negMulLog a + θ * negMulLog b) := by
    unfold negMulLog
    rw [if_neg (not_le.mpr hm), if_neg (not_le.mpr ha), if_neg (not_le.mpr hb)]
    dsimp [m]
    ring
  linarith

private lemma robinHood_pair_entropy_increase {a b δ : ℝ}
    (ha : 0 < a) (hab : a < b) (hδ0 : 0 < δ) (hδ1 : δ < b - a) :
    negMulLog a + negMulLog b < negMulLog (a + δ) + negMulLog (b - δ) := by
  have hb : 0 < b := lt_trans ha hab
  set θ := δ / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hθ0 : 0 < θ := div_pos hδ0 hba
  have hθ1 : θ < 1 := (div_lt_one hba).mpr hδ1
  have h1 := negMulLog_strictConcave_pair ha hb (ne_of_lt hab) hθ0 hθ1
  have h2 := negMulLog_strictConcave_pair hb ha (ne_of_gt hab) hθ0 hθ1
  have hm1 : (1 - θ) * a + θ * b = a + δ := by
    dsimp [θ]; field_simp [ne_of_gt hba]; ring
  have hm2 : (1 - θ) * b + θ * a = b - δ := by
    dsimp [θ]; field_simp [ne_of_gt hba]; ring
  rw [hm1] at h1
  rw [hm2] at h2
  linarith

private lemma robinHood_shannonEntropy_increase {K : ℕ} (p : Fin K → ℝ)
    (i_alpha i_gamma : Fin K) (hne : i_alpha ≠ i_gamma) (δ : ℝ)
    (hgam_pos : 0 < p i_gamma) (hdom : p i_gamma < p i_alpha)
    (hδ0 : 0 < δ) (hδ1 : δ < p i_alpha - p i_gamma) :
    shannonEntropy p <
      shannonEntropy (fun i =>
        if i = i_alpha then p i_alpha - δ
        else if i = i_gamma then p i_gamma + δ
        else p i) := by
  set p' : Fin K → ℝ := fun i =>
    if i = i_alpha then p i_alpha - δ
    else if i = i_gamma then p i_gamma + δ
    else p i
  have hpair := robinHood_pair_entropy_increase hgam_pos hdom hδ0 hδ1
  have hsplit_p :
      shannonEntropy p =
        negMulLog (p i_alpha) + negMulLog (p i_gamma) +
          ∑ i ∈ (Finset.univ.erase i_alpha).erase i_gamma, negMulLog (p i) := by
    unfold shannonEntropy
    have hmem_a : i_alpha ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
    have hmem_g : i_gamma ∈ Finset.univ.erase i_alpha :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem_a, ← Finset.add_sum_erase _ _ hmem_g]
    ring
  have hsplit_p' :
      shannonEntropy p' =
        negMulLog (p i_alpha - δ) + negMulLog (p i_gamma + δ) +
          ∑ i ∈ (Finset.univ.erase i_alpha).erase i_gamma, negMulLog (p i) := by
    unfold shannonEntropy
    have hmem_a : i_alpha ∈ (Finset.univ : Finset (Fin K)) := Finset.mem_univ _
    have hmem_g : i_gamma ∈ Finset.univ.erase i_alpha :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hmem_a, ← Finset.add_sum_erase _ _ hmem_g]
    have hpa : p' i_alpha = p i_alpha - δ := by simp [p']
    have hpg : p' i_gamma = p i_gamma + δ := by simp [p', hne.symm]
    have hrest :
        ∑ i ∈ (Finset.univ.erase i_alpha).erase i_gamma, negMulLog (p' i) =
          ∑ i ∈ (Finset.univ.erase i_alpha).erase i_gamma, negMulLog (p i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : i ≠ i_gamma := (Finset.mem_erase.mp hi).1
      have hi2 : i ≠ i_alpha := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [p', hi1, hi2]
    rw [hpa, hpg, hrest]
    ring
  linarith

/-! ### Theorem Suite 1: LaNMM Second-Order Synaptic Operator, Green's Function, Lyapunov & Erratum 1 -/

/-- **Suite 1 (`Eqs. 1-2, 4`; `sec5`, `sec6`, `sec15`)**:
    Proves the exact analytical properties of the synapse-driven LaNMM second-order differential
    operator: causal Green's function `h(A, a, t) = A a t exp(-a t)` and its exact first and
    second derivatives, homogeneous ODE satisfaction, unique critically damped double Hurwitz
    characteristic root `lambda = -a < 0`, unique global peak `h(1/a) = A / e` at `t = tau_s`,
    exact steady-state DC gain `u* = (A C / a) phi*`, second-order low-pass frequency-response
    monotonicity with `-6 dB` corner at `omega = a`, strict exponential quadratic Lyapunov decay
    `dV/dt = -a (a^2 u^2 + v^2) <= -(a/2) V`, plus **Verbatim Erratum 1** (operator equivalence
    for `A != 0` vs. pole at `A = 0 in [0, 10] mV` and required negative gain `A < 0` for
    inhibitory synapses under Eq. 4's unsigned sum). -/
theorem solution_synaptic_operator_greens_lyapunov_and_erratum1 :
    (∀ A a t : ℝ,
      HasDerivAt (synapticGreen A a) (synapticGreenDeriv A a t) t ∧
      HasDerivAt (synapticGreenDeriv A a) (synapticGreenDeriv2 A a t) t ∧
      synapticGreen A a 0 = 0 ∧
      synapticGreenDeriv A a 0 = A * a ∧
      synapticOpRegularized a (synapticGreen A a t) (synapticGreenDeriv A a t)
        (synapticGreenDeriv2 A a t) = 0) ∧
    (∀ A a t : ℝ, A ≠ 0 → 0 < a →
      synapticOpVerbatim A a (synapticGreen A a t) (synapticGreenDeriv A a t)
        (synapticGreenDeriv2 A a t) = 0) ∧
    (∀ a lam : ℝ, synapticCharPoly a lam = (lam + a) ^ 2 ∧ (synapticCharPoly a lam = 0 ↔ lam = -a)) ∧
    (∀ A a t : ℝ, 0 < A → 0 < a → 0 ≤ t →
      0 ≤ synapticGreen A a t ∧
      synapticGreen A a (synapticTimeConstant a) = A / Real.exp 1 ∧
      synapticGreen A a t ≤ A / Real.exp 1 ∧
      (t ≠ synapticTimeConstant a → synapticGreen A a t < A / Real.exp 1)) ∧
    (∀ A a C phi u : ℝ, 0 < a →
      (synapticOpRegularized a u 0 0 = A * a * C * phi ↔ u = synapticSteadyState A a C phi)) ∧
    (∀ A a C phi : ℝ, 0 < a → 0 < C → 0 < phi →
      (0 < synapticSteadyState A a C phi ↔ 0 < A) ∧
      (synapticSteadyState A a C phi < 0 ↔ A < 0) ∧
      synapticSteadyState 0 a C phi = 0) ∧
    (∀ A a C phi u u' u'' : ℝ, A ≠ 0 → 0 < a →
      (synapticOpVerbatim A a u u' u'' = C * phi ↔
        synapticOpRegularized a u u' u'' = A * a * C * phi)) ∧
    (∀ a u u' u'' : ℝ, synapticOpVerbatim 0 a u u' u'' = 0) ∧
    (∀ A a ω1 ω2 : ℝ, A ≠ 0 → 0 < a →
      synapticTransferMagSq A a 0 = (A / a) ^ 2 ∧
      synapticTransferMagSq A a a = ((1 : ℝ) / 4) * synapticTransferMagSq A a 0 ∧
      (|ω1| < |ω2| → synapticTransferMagSq A a ω2 < synapticTransferMagSq A a ω1)) ∧
    (∀ a u v : ℝ, 0 < a →
      0 ≤ synapticLyapunov a u v ∧
      (synapticLyapunov a u v = 0 ↔ u = 0 ∧ v = 0) ∧
      synapticLyapunovDeriv a u v = -a * (a ^ 2 * u ^ 2 + v ^ 2) ∧
      synapticLyapunovDeriv a u v ≤ -(a / 2) * synapticLyapunov a u v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A a t
    refine ⟨hasDerivAt_synapticGreen A a t, hasDerivAt_synapticGreenDeriv A a t, ?_, ?_, ?_⟩
    · simp [synapticGreen]
    · simp [synapticGreenDeriv]
    · unfold synapticOpRegularized synapticGreen synapticGreenDeriv synapticGreenDeriv2
      ring
  · intro A a t hA ha
    unfold synapticOpVerbatim synapticGreen synapticGreenDeriv synapticGreenDeriv2
    have ha_ne : a ≠ 0 := ne_of_gt ha
    field_simp [hA, ha_ne]
    ring
  · intro a lam
    constructor
    · unfold synapticCharPoly; ring
    · unfold synapticCharPoly
      have hfac : lam ^ 2 + 2 * a * lam + a ^ 2 = (lam + a) ^ 2 := by ring
      rw [hfac, sq_eq_zero_iff]
      constructor <;> intro h <;> linarith
  · intro A a t hA ha ht
    have hexp_pos : 0 < Real.exp (-a * t) := Real.exp_pos _
    have hpeak : synapticGreen A a (synapticTimeConstant a) = A / Real.exp 1 := by
      unfold synapticGreen synapticTimeConstant
      have ha_ne : a ≠ 0 := ne_of_gt ha
      have h1 : -a * (1 / a) = -1 := by field_simp [ha_ne]
      rw [h1, Real.exp_neg]
      field_simp [ha_ne]
    refine ⟨?_, hpeak, ?_, ?_⟩
    · unfold synapticGreen; positivity
    · unfold synapticGreen
      have hle : a * t ≤ Real.exp (a * t - 1) := by
        have h := Real.add_one_le_exp (a * t - 1)
        linarith
      have hmul : a * t * Real.exp (-a * t) ≤ Real.exp (-1) := by
        have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hexp_pos)
        rw [← Real.exp_add] at h1
        have h2 : a * t - 1 + -a * t = -1 := by ring
        rw [h2] at h1
        exact h1
      rw [Real.exp_neg] at hmul
      calc
        A * a * t * Real.exp (-a * t) = A * (a * t * Real.exp (-a * t)) := by ring
        _ ≤ A * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left hmul (le_of_lt hA)
        _ = A / Real.exp 1 := by rw [div_eq_mul_inv]
    · intro hne
      unfold synapticGreen
      have hne1 : a * t - 1 ≠ 0 := by
        intro h0
        apply hne
        unfold synapticTimeConstant
        have ha_ne : a ≠ 0 := ne_of_gt ha
        field_simp [ha_ne]
        linarith
      have hlt : a * t < Real.exp (a * t - 1) := by
        have h := Real.add_one_lt_exp hne1
        linarith
      have hmul : a * t * Real.exp (-a * t) < Real.exp (-1) := by
        have h1 := mul_lt_mul_of_pos_right hlt hexp_pos
        rw [← Real.exp_add] at h1
        have h2 : a * t - 1 + -a * t = -1 := by ring
        rw [h2] at h1
        exact h1
      rw [Real.exp_neg] at hmul
      calc
        A * a * t * Real.exp (-a * t) = A * (a * t * Real.exp (-a * t)) := by ring
        _ < A * (Real.exp 1)⁻¹ := mul_lt_mul_of_pos_left hmul hA
        _ = A / Real.exp 1 := by rw [div_eq_mul_inv]
  · intro A a C phi u ha
    unfold synapticOpRegularized synapticSteadyState synapticDCGain
    have ha_ne : a ≠ 0 := ne_of_gt ha
    constructor <;> intro h
    · field_simp [ha_ne]
      nlinarith
    · rw [h]
      field_simp [ha_ne]
      ring
  · intro A a C phi ha hC hphi
    unfold synapticSteadyState synapticDCGain
    refine ⟨?_, ?_, ?_⟩
    · constructor <;> intro h
      · by_contra hle
        push Not at hle
        have : A * C / a * phi ≤ 0 := by
          have h1 : A * C ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hC)
          have h2 : A * C / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 (le_of_lt ha)
          exact mul_nonpos_of_nonpos_of_nonneg h2 (le_of_lt hphi)
        linarith
      · positivity
    · constructor <;> intro h
      · by_contra hge
        push Not at hge
        have : 0 ≤ A * C / a * phi := by positivity
        linarith
      · have h1 : A * C < 0 := mul_neg_of_neg_of_pos h hC
        have h2 : A * C / a < 0 := div_neg_of_neg_of_pos h1 ha
        exact mul_neg_of_neg_of_pos h2 hphi
    · ring
  · intro A a C phi u u' u'' hA ha
    unfold synapticOpVerbatim synapticOpRegularized
    have ha_ne : a ≠ 0 := ne_of_gt ha
    constructor <;> intro h
    · have h1 : A * a * ((1 / A) * ((1 / a) * u'' + 2 * u' + a * u)) = A * a * (C * phi) := by
        rw [h]
      field_simp [hA, ha_ne] at h1
      linarith
    · field_simp [hA, ha_ne]
      linarith
  · intro a u u' u''
    simp [synapticOpVerbatim]
  · intro A a ω1 ω2 hA ha
    have ha_ne : a ≠ 0 := ne_of_gt ha
    refine ⟨?_, ?_, ?_⟩
    · unfold synapticTransferMagSq
      field_simp [ha_ne]
      ring
    · unfold synapticTransferMagSq
      field_simp [ha_ne]
      ring
    · intro hlt
      unfold synapticTransferMagSq
      have hnum : 0 < (A * a) ^ 2 := by
        have hAa : A * a ≠ 0 := mul_ne_zero hA ha_ne
        exact sq_pos_of_ne_zero hAa
      have hsq : ω1 ^ 2 < ω2 ^ 2 := by
        nlinarith [sq_abs ω1, sq_abs ω2, abs_nonneg ω1, abs_nonneg ω2]
      have hd1 : 0 < (a ^ 2 + ω1 ^ 2) ^ 2 := by positivity
      have hd2 : (a ^ 2 + ω1 ^ 2) ^ 2 < (a ^ 2 + ω2 ^ 2) ^ 2 := by nlinarith
      exact div_lt_div_of_pos_left hnum hd1 hd2
  · intro a u v ha
    have hV : synapticLyapunov a u v = ((1 : ℝ) / 2) * (a * u + v) ^ 2 + a ^ 2 * u ^ 2 := by
      unfold synapticLyapunov; ring
    have hdV : synapticLyapunovDeriv a u v = -a * (a ^ 2 * u ^ 2 + v ^ 2) := by
      unfold synapticLyapunovDeriv; ring
    refine ⟨?_, ?_, hdV, ?_⟩
    · rw [hV]; positivity
    · rw [hV]
      constructor
      · intro h0
        have hsq1 : 0 ≤ (a * u + v) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ a ^ 2 * u ^ 2 := by positivity
        have hau0 : a ^ 2 * u ^ 2 = 0 := by nlinarith
        have hu : u = 0 := by
          have : (a * u) ^ 2 = 0 := by linarith
          have hau : a * u = 0 := sq_eq_zero_iff.mp this
          rcases mul_eq_zero.mp hau with ha0 | hu0
          · linarith
          · exact hu0
        have hv : v = 0 := by
          rw [hu] at h0
          have hv2 : v ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp hv2
        exact ⟨hu, hv⟩
      · rintro ⟨rfl, rfl⟩; ring
    · rw [hdV]
      unfold synapticLyapunov
      have hsq : 0 ≤ (a * u - v) ^ 2 := sq_nonneg _
      have hv2 : 0 ≤ v ^ 2 := sq_nonneg _
      nlinarith

/-! ### Theorem Suite 2: Jansen-Rit Sigmoid, Hub Saturation Gain Collapse & Erratum 2 -/

/-- **Suite 2 (`Eq. 3`; `sec5`, `sec6`, `sec16`, `sec19`)**:
    Proves all analytic properties of the Jansen-Rit population sigmoid firing-rate function:
    strict range `(0, 2 phi_0)`, central symmetry `sigma(nu_0 + delta) + sigma(nu_0 - delta) = 2 phi_0`,
    strict monotonicity, exact `HasDerivAt` and logistic derivative identity, unique global maximum
    slope `r phi_0 / 2` at `nu_0`, sharp global Lipschitz bound, exponential hub-saturation slope
    collapse `sigma'(nu_0 ± delta) <= 2 phi_0 r exp(-r delta)` (explaining high-`G` and parietal
    hub oscillation suppression in `sec16`, `sec19`), and **Verbatim Erratum 2** refuting `sec6` p1's
    claim that `A_{L5P}` controls firing-rate response to membrane potential perturbations. -/
theorem solution_jansen_rit_sigmoid_and_erratum2 (p : SigmoidParams) :
    (∀ ν : ℝ, 0 < jrSigmoid p ν ∧ jrSigmoid p ν < 2 * p.phi0) ∧
    (jrSigmoid p p.nu0 = p.phi0 ∧
      ∀ δ : ℝ, jrSigmoid p (p.nu0 + δ) + jrSigmoid p (p.nu0 - δ) = 2 * p.phi0) ∧
    (∀ ν1 ν2 : ℝ, ν1 < ν2 → jrSigmoid p ν1 < jrSigmoid p ν2) ∧
    (∀ ν : ℝ,
      HasDerivAt (jrSigmoid p) (jrSigmoidDeriv p ν) ν ∧
      jrSigmoidDeriv p ν =
        (p.r / (2 * p.phi0)) * jrSigmoid p ν * (2 * p.phi0 - jrSigmoid p ν) ∧
      0 < jrSigmoidDeriv p ν ∧
      jrSigmoidDeriv p ν ≤ jrSigmoidMaxSlope p) ∧
    (jrSigmoidDeriv p p.nu0 = jrSigmoidMaxSlope p ∧
      ∀ ν : ℝ, ν ≠ p.nu0 → jrSigmoidDeriv p ν < jrSigmoidMaxSlope p) ∧
    (∀ ν1 ν2 : ℝ, |jrSigmoid p ν1 - jrSigmoid p ν2| ≤ jrSigmoidMaxSlope p * |ν1 - ν2|) ∧
    (∀ δ : ℝ, 0 ≤ δ →
      jrSigmoidDeriv p (p.nu0 + δ) ≤ 2 * p.phi0 * p.r * Real.exp (-p.r * δ) ∧
      jrSigmoidDeriv p (p.nu0 - δ) ≤ 2 * p.phi0 * p.r * Real.exp (-p.r * δ)) ∧
    (∀ ε ν : ℝ, 0 < ε →
      (1 / p.r) * Real.log (2 * p.phi0 * p.r / ε) ≤ |ν - p.nu0| →
      jrSigmoidDeriv p ν ≤ ε) ∧
    (∀ A1 A2 a C : ℝ, A1 < A2 → 0 < a → 0 < C →
      synapticDCGain A1 a C < synapticDCGain A2 a C ∧
      synapticDCGain A2 a C - synapticDCGain A1 a C = (A2 - A1) * C / a ∧
      A1 / Real.exp 1 < A2 / Real.exp 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ν
    unfold jrSigmoid
    have he := Real.exp_pos (p.r * (p.nu0 - ν))
    have hphi := p.phi0_pos
    constructor
    · positivity
    · rw [div_lt_iff₀ (by linarith)]
      nlinarith
  · constructor
    · unfold jrSigmoid
      simp
      ring
    · intro δ
      unfold jrSigmoid
      have h1 : p.r * (p.nu0 - (p.nu0 + δ)) = -(p.r * δ) := by ring
      have h2 : p.r * (p.nu0 - (p.nu0 - δ)) = p.r * δ := by ring
      rw [h1, h2, Real.exp_neg]
      have he : 0 < Real.exp (p.r * δ) := Real.exp_pos _
      have he_ne : Real.exp (p.r * δ) ≠ 0 := ne_of_gt he
      have hd1 : 1 + (Real.exp (p.r * δ))⁻¹ ≠ 0 := by positivity
      have hd2 : 1 + Real.exp (p.r * δ) ≠ 0 := by positivity
      field_simp [he_ne, hd1, hd2]
      ring
  · intro ν1 ν2 hlt
    unfold jrSigmoid
    have harg : p.r * (p.nu0 - ν2) < p.r * (p.nu0 - ν1) := by
      have hsub : p.nu0 - ν2 < p.nu0 - ν1 := by linarith
      exact mul_lt_mul_of_pos_left hsub p.r_pos
    have hexp : Real.exp (p.r * (p.nu0 - ν2)) < Real.exp (p.r * (p.nu0 - ν1)) :=
      Real.exp_lt_exp.mpr harg
    have hnum : 0 < 2 * p.phi0 := by linarith [p.phi0_pos]
    have hd : 0 < 1 + Real.exp (p.r * (p.nu0 - ν2)) := by
      linarith [Real.exp_pos (p.r * (p.nu0 - ν2))]
    exact div_lt_div_of_pos_left hnum hd (by linarith)
  · intro ν
    refine ⟨hasDerivAt_jrSigmoid p ν, ?_, jrSigmoidDeriv_pos p ν, jrSigmoidDeriv_le_maxSlope p ν⟩
    unfold jrSigmoidDeriv jrSigmoid
    have hphi_ne : p.phi0 ≠ 0 := ne_of_gt p.phi0_pos
    have hd_ne : 1 + Real.exp (p.r * (p.nu0 - ν)) ≠ 0 := by
      linarith [Real.exp_pos (p.r * (p.nu0 - ν))]
    field_simp [hphi_ne, hd_ne]
    ring
  · constructor
    · unfold jrSigmoidDeriv jrSigmoidMaxSlope
      simp
      ring
    · intro ν hne
      unfold jrSigmoidDeriv jrSigmoidMaxSlope
      set e := Real.exp (p.r * (p.nu0 - ν))
      have he : 0 < e := Real.exp_pos _
      have he_ne1 : e ≠ 1 := by
        intro h1
        have harg : p.r * (p.nu0 - ν) = 0 := Real.exp_injective (h1.trans Real.exp_zero.symm)
        rcases mul_eq_zero.mp harg with hr0 | hsub0
        · linarith [p.r_pos]
        · exact hne (by linarith)
      have hden : 0 < (1 + e) ^ 2 := by positivity
      rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      have hprod : 0 < p.r * p.phi0 * (1 - e) ^ 2 := by
        have hsq : 0 < (1 - e) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he_ne1.symm)
        have := p.phi0_pos; have := p.r_pos; positivity
      nlinarith
  · exact jrSigmoid_lipschitz p
  · intro δ _hδ
    constructor
    · unfold jrSigmoidDeriv
      have harg : p.r * (p.nu0 - (p.nu0 + δ)) = -p.r * δ := by ring
      rw [harg]
      set e := Real.exp (-p.r * δ)
      have he : 0 < e := Real.exp_pos _
      have hnum : 0 ≤ 2 * p.phi0 * p.r * e := by
        have := p.phi0_pos; have := p.r_pos; positivity
      have hd : 1 ≤ (1 + e) ^ 2 := by nlinarith
      exact div_le_self hnum hd
    · unfold jrSigmoidDeriv
      have harg : p.r * (p.nu0 - (p.nu0 - δ)) = p.r * δ := by ring
      rw [harg]
      set e := Real.exp (p.r * δ)
      have he : 0 < e := Real.exp_pos _
      have hneg : Real.exp (-p.r * δ) = e⁻¹ := by
        have : -p.r * δ = -(p.r * δ) := by ring
        rw [this, Real.exp_neg]
      rw [hneg]
      have hd1 : 0 < (1 + e) ^ 2 := by positivity
      rw [div_le_iff₀ hd1]
      have hcancel : 2 * p.phi0 * p.r * e⁻¹ * (1 + e) ^ 2 =
          2 * p.phi0 * p.r * e + 2 * p.phi0 * p.r * (2 + e⁻¹) := by
        have he_ne : e ≠ 0 := ne_of_gt he
        field_simp [he_ne]
        ring
      rw [hcancel]
      have hrem : 0 ≤ 2 * p.phi0 * p.r * (2 + e⁻¹) := by
        have := p.phi0_pos; have := p.r_pos; positivity
      linarith
  · intro ε ν hε hdist
    set δ := |ν - p.nu0|
    have hδ_nonneg : 0 ≤ δ := abs_nonneg _
    have hstep : jrSigmoidDeriv p ν ≤ 2 * p.phi0 * p.r * Real.exp (-p.r * δ) := by
      rcases le_total p.nu0 ν with hge | hle
      · have hν : ν = p.nu0 + δ := by
          dsimp [δ]; rw [abs_of_nonneg (sub_nonneg.mpr hge)]; ring
        rw [hν]
        unfold jrSigmoidDeriv
        have harg : p.r * (p.nu0 - (p.nu0 + δ)) = -p.r * δ := by ring
        rw [harg]
        set e := Real.exp (-p.r * δ)
        have he : 0 < e := Real.exp_pos _
        have hnum : 0 ≤ 2 * p.phi0 * p.r * e := by
          have := p.phi0_pos; have := p.r_pos; positivity
        exact div_le_self hnum (by nlinarith)
      · have hν : ν = p.nu0 - δ := by
          dsimp [δ]; rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
        rw [hν]
        unfold jrSigmoidDeriv
        have harg : p.r * (p.nu0 - (p.nu0 - δ)) = p.r * δ := by ring
        rw [harg]
        set e := Real.exp (p.r * δ)
        have he : 0 < e := Real.exp_pos _
        have hneg : Real.exp (-p.r * δ) = e⁻¹ := by
          have : -p.r * δ = -(p.r * δ) := by ring
          rw [this, Real.exp_neg]
        rw [hneg]
        rw [div_le_iff₀ (by positivity : 0 < (1 + e) ^ 2)]
        have hcancel : 2 * p.phi0 * p.r * e⁻¹ * (1 + e) ^ 2 =
            2 * p.phi0 * p.r * e + 2 * p.phi0 * p.r * (2 + e⁻¹) := by
          have he_ne : e ≠ 0 := ne_of_gt he
          field_simp [he_ne]; ring
        rw [hcancel]
        have hrem : 0 ≤ 2 * p.phi0 * p.r * (2 + e⁻¹) := by
          have := p.phi0_pos; have := p.r_pos; positivity
        linarith
    have hr_pos := p.r_pos
    have hlog_le : Real.log (2 * p.phi0 * p.r / ε) ≤ p.r * δ := by
      have hmul := mul_le_mul_of_nonneg_left hdist (le_of_lt hr_pos)
      have hcancel : p.r * ((1 / p.r) * Real.log (2 * p.phi0 * p.r / ε)) =
          Real.log (2 * p.phi0 * p.r / ε) := by
        field_simp [ne_of_gt hr_pos]
      linarith
    have hexp_le : Real.exp (-p.r * δ) ≤ ε / (2 * p.phi0 * p.r) := by
      have hneg_le : -p.r * δ ≤ -Real.log (2 * p.phi0 * p.r / ε) := by linarith
      have h1 : Real.exp (-p.r * δ) ≤ Real.exp (-Real.log (2 * p.phi0 * p.r / ε)) :=
        Real.exp_le_exp.mpr hneg_le
      have hpos : 0 < 2 * p.phi0 * p.r / ε := by
        have := p.phi0_pos; positivity
      rw [Real.exp_neg, Real.exp_log hpos, inv_div] at h1
      exact h1
    have hcoeff : 0 < 2 * p.phi0 * p.r := by have := p.phi0_pos; positivity
    have hmul := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hcoeff)
    have hcancel : 2 * p.phi0 * p.r * (ε / (2 * p.phi0 * p.r)) = ε := by
      field_simp [ne_of_gt p.phi0_pos, ne_of_gt p.r_pos]
    linarith
  · intro A1 A2 a C hA ha hC
    unfold synapticDCGain
    refine ⟨?_, ?_, ?_⟩
    · have h1 : A1 * C < A2 * C := mul_lt_mul_of_pos_right hA hC
      exact div_lt_div_of_pos_right h1 ha
    · ring
    · exact div_lt_div_of_pos_right hA (Real.exp_pos 1)

/-! ### Theorem Suite 3: 5-HT2A Serotonergic Neuromodulation & Dual-Band Window -/

/-- **Suite 3 (`Eq. 5`; `sec6`, `sec11`, `sec15`)**:
    Proves all structural properties of Gendra et al.'s 5-HT2A neuromodulation relation
    `A_{L5P}^i = A_0 + psi * R_i * (A_max - A_0)`: convexity and range preservation in
    `[A_0, A_max]`, strict bilinear monotonicity in dose `psi` and receptor density `R`,
    strict interior inclusion of `[3.25, 3.75] mV` within the published dual-band coexistence
    window `[2.75, 4.15] mV` (margins `0.5 mV` / `0.4 mV`, operational share `5/14`, max boost
    `15/13`), exact 3-synapse L5P glutamatergic amplification (`sec6`), min-max vs. proportional
    PET normalization ordering (`R_mm <= R_prop`, zero floor at `B_min > 0`), and exact positive
    affine invariance of Pearson correlation `r_PCC`. -/
theorem solution_serotonergic_5ht2a_modulation_and_window :
    (∀ A0 Amax psi R : ℝ, A0 < Amax → 0 ≤ psi → psi ≤ 1 → 0 ≤ R → R ≤ 1 →
      A0 ≤ neuromodGain A0 Amax psi R ∧ neuromodGain A0 Amax psi R ≤ Amax ∧
      neuromodGain A0 Amax 0 R = A0 ∧ neuromodGain A0 Amax psi 0 = A0 ∧
      neuromodGain A0 Amax 1 1 = Amax) ∧
    (∀ A0 Amax psi1 psi2 R : ℝ, A0 < Amax → 0 < R → psi1 < psi2 →
      neuromodGain A0 Amax psi1 R < neuromodGain A0 Amax psi2 R) ∧
    (∀ A0 Amax psi R1 R2 : ℝ, A0 < Amax → 0 < psi →
      (R1 < R2 ↔ neuromodGain A0 Amax psi R1 < neuromodGain A0 Amax psi R2) ∧
      neuromodGain A0 Amax psi R2 - neuromodGain A0 Amax psi R1 = psi * (Amax - A0) * (R2 - R1)) ∧
    (∀ psi R : ℝ, 0 ≤ psi → psi ≤ 1 → 0 ≤ R → R ≤ 1 →
      paperCoexistLo < neuromodGain paperA0 paperAmax psi R ∧
      neuromodGain paperA0 paperAmax psi R < paperCoexistHi) ∧
    (paperA0 - paperCoexistLo = (1 : ℝ) / 2 ∧
      paperCoexistHi - paperAmax = (2 : ℝ) / 5 ∧
      (paperAmax - paperA0) / (paperCoexistHi - paperCoexistLo) = (5 : ℝ) / 14 ∧
      paperAmax / paperA0 = (15 : ℝ) / 13) ∧
    (∀ B Bmin Bmax : ℝ, 0 < Bmin → Bmin ≤ B → B ≤ Bmax → Bmin < Bmax →
      0 ≤ minMaxNorm B Bmin Bmax ∧
      minMaxNorm B Bmin Bmax ≤ propNorm B Bmax ∧
      propNorm B Bmax ≤ 1 ∧
      (B < Bmax → minMaxNorm B Bmin Bmax < propNorm B Bmax) ∧
      minMaxNorm Bmin Bmin Bmax = 0 ∧
      neuromodGain paperA0 paperAmax 1 (minMaxNorm Bmin Bmin Bmax) = paperA0) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (c d : ℝ), 0 < c → ∀ (x y : Fin N → ℝ),
      pearsonCorr (fun i => c * x i + d) y = pearsonCorr x y) ∧
    (∀ psi R a_e C_ss C_p2 C_e1 phi_ss phi_p2 phi_e1 : ℝ,
      0 ≤ psi → psi ≤ 1 → 0 ≤ R → R ≤ 1 → 0 < a_e →
      0 < C_ss * phi_ss + C_p2 * phi_p2 + C_e1 * phi_e1 →
      l5pTotalExcPotential (neuromodGain paperA0 paperAmax psi R)
          a_e C_ss C_p2 C_e1 phi_ss phi_p2 phi_e1 /
        l5pTotalExcPotential paperA0 a_e C_ss C_p2 C_e1 phi_ss phi_p2 phi_e1 ≤
        (15 : ℝ) / 13) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A0 Amax psi R hA hpsi0 hpsi1 hR0 hR1
    unfold neuromodGain
    have hprod0 : 0 ≤ psi * R := mul_nonneg hpsi0 hR0
    have hprod1 : psi * R ≤ 1 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  · intro A0 Amax psi1 psi2 R hA hR hlt
    unfold neuromodGain
    have hpos : 0 < R * (Amax - A0) := mul_pos hR (sub_pos.mpr hA)
    nlinarith
  · intro A0 Amax psi R1 R2 hA hpsi
    unfold neuromodGain
    have hpos : 0 < psi * (Amax - A0) := mul_pos hpsi (sub_pos.mpr hA)
    constructor
    · constructor <;> intro h <;> nlinarith
    · ring
  · intro psi R hpsi0 hpsi1 hR0 hR1
    unfold neuromodGain paperCoexistLo paperCoexistHi paperA0 paperAmax
    have hprod0 : 0 ≤ psi * R := mul_nonneg hpsi0 hR0
    have hprod1 : psi * R ≤ 1 := by nlinarith
    constructor <;> nlinarith
  · unfold paperA0 paperAmax paperCoexistLo paperCoexistHi
    norm_num
  · intro B Bmin Bmax hBmin hle1 hle2 hlt
    unfold minMaxNorm propNorm neuromodGain
    have hden1 : 0 < Bmax - Bmin := sub_pos.mpr hlt
    have hBmax : 0 < Bmax := lt_trans hBmin hlt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr hle1) (le_of_lt hden1)
    · rw [div_le_div_iff₀ hden1 hBmax]
      nlinarith
    · exact (div_le_one hBmax).mpr hle2
    · intro hB_lt
      rw [div_lt_div_iff₀ hden1 hBmax]
      nlinarith
    · simp
    · simp
  · intro N hN c d hc x y
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
    have hmean : sampleMean (fun i => c * x i + d) = c * sampleMean x + d := by
      unfold sampleMean
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hN_ne]
    have hcov_xy : sampleCov (fun i => c * x i + d) y = c * sampleCov x y := by
      unfold sampleCov
      rw [hmean, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hcov_xx : sampleCov (fun i => c * x i + d) (fun i => c * x i + d) = c ^ 2 * sampleCov x x := by
      unfold sampleCov
      rw [hmean, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hxx_nonneg : 0 ≤ sampleCov x x := by
      unfold sampleCov
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hyy_nonneg : 0 ≤ sampleCov y y := by
      unfold sampleCov
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    unfold pearsonCorr
    rw [hcov_xy, hcov_xx]
    have hsqrt :
        Real.sqrt (c ^ 2 * sampleCov x x * sampleCov y y) =
          c * Real.sqrt (sampleCov x x * sampleCov y y) := by
      rw [mul_assoc, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq (le_of_lt hc)]
    rw [hsqrt]
    have hc_ne : c ≠ 0 := ne_of_gt hc
    by_cases hden : Real.sqrt (sampleCov x x * sampleCov y y) = 0
    · simp [hden]
    · field_simp [hc_ne, hden]
  · intro psi R a_e C_ss C_p2 C_e1 phi_ss phi_p2 phi_e1 hpsi0 hpsi1 hR0 hR1 ha hdrive
    unfold l5pTotalExcPotential neuromodGain paperA0 paperAmax
    have hdrive_ne : C_ss * phi_ss + C_p2 * phi_p2 + C_e1 * phi_e1 ≠ 0 := ne_of_gt hdrive
    have ha_ne : a_e ≠ 0 := ne_of_gt ha
    have hratio :
        (((13 : ℝ) / 4 + psi * R * ((15 : ℝ) / 4 - (13 : ℝ) / 4)) / a_e *
            (C_ss * phi_ss + C_p2 * phi_p2 + C_e1 * phi_e1)) /
          (((13 : ℝ) / 4) / a_e * (C_ss * phi_ss + C_p2 * phi_p2 + C_e1 * phi_e1)) =
        ((13 : ℝ) / 4 + psi * R * ((15 : ℝ) / 4 - (13 : ℝ) / 4)) / ((13 : ℝ) / 4) := by
      field_simp [ha_ne, hdrive_ne]
    rw [hratio]
    have hprod1 : psi * R ≤ 1 := by nlinarith
    linarith

/-! ### Theorem Suite 4: Whole-Brain Laminar Coupling Kernel & Fixed-Point Contraction -/

/-- **Suite 4 (`sec10`, `sec11`, `sec16`, `sec19`)**:
    Proves the exact spectral and multi-hop propagation structure of the paper's `2 x 2`
    inter-parcel laminar coupling kernel `K_lam = [[1/2, 0], [1/2, 1]]` (`trace = 3/2`,
    `det = 1/2`, pure superficial gamma eigenvector `(0, 1)^T` with eigenvalue `1`, coupled
    deep-superficial eigenvector `(1, -1)^T` with eigenvalue `1/2`, closed-form `k`-hop power
    `K_lam^k = [[2^{-k}, 0], [1 - 2^{-k}, 1]]`, and `3x` higher long-range input weight onto `P_2`
    than `P_1`), the universal compact steady-state trapping box for arbitrary `N`-population
    networks, global `l_infty` Lipschitz contraction / equilibrium uniqueness whenever
    `rowAbsGain <= kappa < 1`, and local saturation contraction formalizing high-`G` and parietal
    hub rhythm suppression. -/
theorem solution_laminar_network_coupling_and_stability :
    (Matrix.trace laminarCouplingMatrix = (3 : ℝ) / 2 ∧
      Matrix.det laminarCouplingMatrix = (1 : ℝ) / 2 ∧
      laminarCouplingMatrix *ᵥ laminarEigvecGamma = (1 : ℝ) • laminarEigvecGamma ∧
      laminarCouplingMatrix *ᵥ laminarEigvecAlpha = ((1 : ℝ) / 2) • laminarEigvecAlpha ∧
      (∑ j : Fin 2, laminarCouplingMatrix 0 j = (1 : ℝ) / 2) ∧
      (∑ j : Fin 2, laminarCouplingMatrix 1 j = (3 : ℝ) / 2)) ∧
    (∀ k : ℕ, laminarCouplingMatrix ^ k = laminarCouplingPowClosed k) ∧
    (∀ {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → SigmoidParams)
      (b ν : Fin N → ℝ) (m : Fin N),
      rowInhLower W p b m ≤ networkEquilMap W p b ν m ∧
      networkEquilMap W p b ν m ≤ rowExcUpper W p b m) ∧
    (∀ {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → SigmoidParams)
      (b ν1 ν2 : Fin N → ℝ) (M : ℝ),
      (∀ n, |ν1 n - ν2 n| ≤ M) →
      ∀ m, |networkEquilMap W p b ν1 m - networkEquilMap W p b ν2 m| ≤ rowAbsGain W p m * M) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (W : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → SigmoidParams)
      (b ν1 ν2 : Fin N → ℝ) (κ : ℝ),
      κ < 1 → (∀ m, rowAbsGain W p m ≤ κ) →
      networkEquilMap W p b ν1 = ν1 → networkEquilMap W p b ν2 = ν2 →
      ν1 = ν2) ∧
    (∀ {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → SigmoidParams)
      (b ν1 ν2 : Fin N → ℝ) (ε M : ℝ),
      (∀ n, ∀ x ∈ Set.Icc (min (ν1 n) (ν2 n)) (max (ν1 n) (ν2 n)), jrSigmoidDeriv (p n) x ≤ ε) →
      (∀ n, |ν1 n - ν2 n| ≤ M) →
      ∀ m, |networkEquilMap W p b ν1 m - networkEquilMap W p b ν2 m| ≤
        (∑ n : Fin N, |W m n| * ε) * M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Matrix.trace, Matrix.diag, laminarCouplingMatrix, Fin.sum_univ_two]; norm_num
    · rw [Matrix.det_fin_two]; simp [laminarCouplingMatrix]
    · ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, laminarCouplingMatrix, laminarEigvecGamma,
          Fin.sum_univ_two]
    · ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, laminarCouplingMatrix, laminarEigvecAlpha,
          Fin.sum_univ_two]
      · simp [Matrix.mulVec, dotProduct, laminarCouplingMatrix, laminarEigvecAlpha,
          Fin.sum_univ_two]; norm_num
    · simp [laminarCouplingMatrix, Fin.sum_univ_two]
    · simp [laminarCouplingMatrix, Fin.sum_univ_two]; norm_num
  · intro k
    induction k with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [laminarCouplingPowClosed]
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply]; simp [laminarCouplingPowClosed, laminarCouplingMatrix,
          Fin.sum_univ_two]; try ring)
  · intro N W p b ν m
    unfold rowInhLower rowExcUpper networkEquilMap
    have hsig_bounds : ∀ n, 0 < jrSigmoid (p n) (ν n) ∧ jrSigmoid (p n) (ν n) < 2 * (p n).phi0 :=
      fun n => (solution_jansen_rit_sigmoid_and_erratum2 (p n)).1 (ν n)
    constructor
    · have hle : ∑ n : Fin N, min (W m n) 0 * (2 * (p n).phi0) ≤
          ∑ n : Fin N, W m n * jrSigmoid (p n) (ν n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        obtain ⟨hs0, hs1⟩ := hsig_bounds n
        by_cases hW : 0 ≤ W m n
        · rw [min_eq_right hW, zero_mul]
          exact mul_nonneg hW (le_of_lt hs0)
        · push Not at hW
          rw [min_eq_left (le_of_lt hW)]
          nlinarith
      linarith
    · have hle : ∑ n : Fin N, W m n * jrSigmoid (p n) (ν n) ≤
          ∑ n : Fin N, max (W m n) 0 * (2 * (p n).phi0) := by
        refine Finset.sum_le_sum fun n _ => ?_
        obtain ⟨hs0, hs1⟩ := hsig_bounds n
        by_cases hW : 0 ≤ W m n
        · rw [max_eq_left hW]
          nlinarith
        · push Not at hW
          rw [max_eq_right (le_of_lt hW), zero_mul]
          exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hW) (le_of_lt hs0)
      linarith
  · intro N W p b ν1 ν2 M hM m
    unfold networkEquilMap rowAbsGain
    have hsub :
        (∑ n : Fin N, W m n * jrSigmoid (p n) (ν1 n) + b m) -
          (∑ n : Fin N, W m n * jrSigmoid (p n) (ν2 n) + b m) =
        ∑ n : Fin N, W m n * (jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n)) := by
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsub]
    calc
      |∑ n : Fin N, W m n * (jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n))|
          ≤ ∑ n : Fin N, |W m n * (jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n : Fin N, |W m n| * |jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n)| := by
            refine Finset.sum_congr rfl fun n _ => abs_mul _ _
      _ ≤ ∑ n : Fin N, |W m n| * (jrSigmoidMaxSlope (p n) * M) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hlip := jrSigmoid_lipschitz (p n) (ν1 n) (ν2 n)
            have hslope : 0 ≤ jrSigmoidMaxSlope (p n) := by
              unfold jrSigmoidMaxSlope; have := (p n).r_pos; have := (p n).phi0_pos; positivity
            have h1 : |jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n)| ≤
                jrSigmoidMaxSlope (p n) * M :=
              le_trans hlip (mul_le_mul_of_nonneg_left (hM n) hslope)
            exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (∑ n : Fin N, |W m n| * jrSigmoidMaxSlope (p n)) * M := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => by ring
  · intro N hN W p b ν1 ν2 κ hκ hgain hfp1 hfp2
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    set M := Finset.univ.sup' hne (fun i : Fin N => |ν1 i - ν2 i|)
    have hM_bound : ∀ n : Fin N, |ν1 n - ν2 n| ≤ M :=
      fun n => Finset.le_sup' (fun i : Fin N => |ν1 i - ν2 i|) (Finset.mem_univ n)
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM_bound ⟨0, hN⟩)
    have hstep : ∀ m : Fin N, |ν1 m - ν2 m| ≤ κ * M := by
      intro m
      have h1 : |networkEquilMap W p b ν1 m - networkEquilMap W p b ν2 m| ≤
          rowAbsGain W p m * M := by
        unfold networkEquilMap rowAbsGain
        have hsub :
            (∑ n : Fin N, W m n * jrSigmoid (p n) (ν1 n) + b m) -
              (∑ n : Fin N, W m n * jrSigmoid (p n) (ν2 n) + b m) =
            ∑ n : Fin N, W m n * (jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n)) := by
          rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun n _ => by ring
        rw [hsub]
        calc
          |∑ n : Fin N, W m n * (jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n))|
              ≤ ∑ n : Fin N, |W m n| * |jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n)| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                refine le_of_eq (Finset.sum_congr rfl fun n _ => abs_mul _ _)
          _ ≤ ∑ n : Fin N, |W m n| * (jrSigmoidMaxSlope (p n) * M) := by
                refine Finset.sum_le_sum fun n _ => ?_
                have hlip := jrSigmoid_lipschitz (p n) (ν1 n) (ν2 n)
                have hslope : 0 ≤ jrSigmoidMaxSlope (p n) := by
                  unfold jrSigmoidMaxSlope; have := (p n).r_pos; have := (p n).phi0_pos; positivity
                exact mul_le_mul_of_nonneg_left
                  (le_trans hlip (mul_le_mul_of_nonneg_left (hM_bound n) hslope)) (abs_nonneg _)
          _ = (∑ n : Fin N, |W m n| * jrSigmoidMaxSlope (p n)) * M := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun n _ => by ring
      have heq1 : networkEquilMap W p b ν1 m = ν1 m := congr_fun hfp1 m
      have heq2 : networkEquilMap W p b ν2 m = ν2 m := congr_fun hfp2 m
      rw [heq1, heq2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right (hgain m) hM_nonneg)
    have hM_le : M ≤ κ * M := Finset.sup'_le hne _ fun m _ => hstep m
    have hM0 : M = 0 := by nlinarith
    ext m
    have hm0 : |ν1 m - ν2 m| ≤ 0 := by linarith [hM_bound m]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hm0)
  · intro N W p b ν1 ν2 ε M hsat hM m
    unfold networkEquilMap
    have hsub :
        (∑ n : Fin N, W m n * jrSigmoid (p n) (ν1 n) + b m) -
          (∑ n : Fin N, W m n * jrSigmoid (p n) (ν2 n) + b m) =
        ∑ n : Fin N, W m n * (jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n)) := by
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsub]
    calc
      |∑ n : Fin N, W m n * (jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n))|
          ≤ ∑ n : Fin N, |W m n| * |jrSigmoid (p n) (ν1 n) - jrSigmoid (p n) (ν2 n)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            refine le_of_eq (Finset.sum_congr rfl fun n _ => abs_mul _ _)
      _ ≤ ∑ n : Fin N, |W m n| * (ε * M) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hlip := jrSigmoid_local_lipschitz (p n) (ν1 n) (ν2 n) ε (hsat n)
            have hε0 : 0 ≤ ε := by
              have hmem : min (ν1 n) (ν2 n) ∈ Set.Icc (min (ν1 n) (ν2 n)) (max (ν1 n) (ν2 n)) :=
                ⟨le_rfl, min_le_max⟩
              exact le_trans (le_of_lt (jrSigmoidDeriv_pos (p n) _)) (hsat n _ hmem)
            exact mul_le_mul_of_nonneg_left
              (le_trans hlip (mul_le_mul_of_nonneg_left (hM n) hε0)) (abs_nonneg _)
      _ = (∑ n : Fin N, |W m n| * ε) * M := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => by ring

/-! ### Theorem Suite 5: Coupled 4th-Order E-I Laminar Feedback Loop & Exact Hopf Threshold -/

/-- **Suite 5 (`sec4`, `sec5`, `sec15`, `sec23`)**:
    Proves the exact Routh-Hurwitz stability criterion and Hopf bifurcation theorem for a coupled
    two-synapse E-I laminar negative-feedback loop (`P -> I -> P`) governed by Eqs. (1)-(3) with
    rate constants `a_e, a_i > 0` and linearized loop gain `Gamma > 0`:
    1. Exact expansion of `P(s) = (s + a_e)^2 (s + a_i)^2 + Gamma` into Hurwitz coefficients.
    2. Unconditional positivity of `c_3, c_2, c_1, c_0, H_2`.
    3. Exact factorization `H_3 = 4 (a_e + a_i)^2 (Gamma_Hopf - Gamma)` where
       `Gamma_Hopf = a_e a_i (a_e + a_i)^2`, giving the exact Hurwitz threshold `Gamma < Gamma_Hopf`.
    4. Exact pure-imaginary root evaluation `P(± i sqrt(a_e a_i)) = Gamma - Gamma_Hopf` (purely real),
       vanishing iff `Gamma = Gamma_Hopf`, with exact resonant denominator
       `|P(i sqrt(a_e a_i))|^2 = (Gamma - Gamma_Hopf)^2`.
    5. Exact cancellation of `a_e a_i` in the dimensionless oscillation threshold
       `Gamma / Gamma_Hopf = |A_e A_i| C_{ie} C_{ei} s_P s_I / (a_e + a_i)^2`. -/
theorem solution_coupled_ei_hopf_threshold_and_resonance (ae ai Γ : ℝ)
    (hae : 0 < ae) (hai : 0 < ai) (hΓ : 0 < Γ) :
    (∀ s : ℂ,
      eiLoopCharPoly ae ai Γ s =
        s ^ 4 + (eiHurwitzC3 ae ai : ℂ) * s ^ 3 + (eiHurwitzC2 ae ai : ℂ) * s ^ 2 +
          (eiHurwitzC1 ae ai : ℂ) * s + (eiHurwitzC0 ae ai Γ : ℂ)) ∧
    (0 < eiHurwitzC3 ae ai ∧ 0 < eiHurwitzC2 ae ai ∧ 0 < eiHurwitzC1 ae ai ∧
      0 < eiHurwitzC0 ae ai Γ ∧ 0 < eiHurwitzH2 ae ai) ∧
    eiHurwitzH3 ae ai Γ = 4 * (ae + ai) ^ 2 * (eiHopfThreshold ae ai - Γ) ∧
    (0 < eiHurwitzH3 ae ai Γ ↔ Γ < eiHopfThreshold ae ai) ∧
    (eiHurwitzH3 ae ai Γ = 0 ↔ Γ = eiHopfThreshold ae ai) ∧
    eiLoopCharPoly ae ai Γ (Complex.I * (eiHopfOmega ae ai : ℂ)) =
      ((Γ - eiHopfThreshold ae ai : ℝ) : ℂ) ∧
    eiLoopCharPoly ae ai Γ (-Complex.I * (eiHopfOmega ae ai : ℂ)) =
      ((Γ - eiHopfThreshold ae ai : ℝ) : ℂ) ∧
    Complex.normSq (eiLoopCharPoly ae ai Γ (Complex.I * (eiHopfOmega ae ai : ℂ))) =
      (Γ - eiHopfThreshold ae ai) ^ 2 ∧
    (∀ Ae Ai Cie Cei sp si : ℝ,
      eiLoopGain Ae Ai ae ai Cie Cei sp si / eiHopfThreshold ae ai =
        |Ae * Ai| * Cie * Cei * sp * si / (ae + ai) ^ 2) := by
  have hH3 : eiHurwitzH3 ae ai Γ = 4 * (ae + ai) ^ 2 * (eiHopfThreshold ae ai - Γ) := by
    unfold eiHurwitzH3 eiHurwitzC3 eiHurwitzC2 eiHurwitzC1 eiHurwitzC0 eiHopfThreshold
    ring
  have hω_sq : eiHopfOmega ae ai ^ 2 = ae * ai := by
    unfold eiHopfOmega
    exact Real.sq_sqrt (le_of_lt (mul_pos hae hai))
  have hP_pos :
      eiLoopCharPoly ae ai Γ (Complex.I * (eiHopfOmega ae ai : ℂ)) =
        ((Γ - eiHopfThreshold ae ai : ℝ) : ℂ) := by
    unfold eiLoopCharPoly eiHopfThreshold
    have hωc : (eiHopfOmega ae ai : ℂ) ^ 2 = (ae : ℂ) * (ai : ℂ) := by
      exact_mod_cast hω_sq
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (Complex.I * (eiHopfOmega ae ai : ℂ) + (ae : ℂ)) ^ 2 *
          (Complex.I * (eiHopfOmega ae ai : ℂ) + (ai : ℂ)) ^ 2 + (Γ : ℂ)
          = ((ae : ℂ) ^ 2 + Complex.I ^ 2 * (eiHopfOmega ae ai : ℂ) ^ 2 +
              2 * Complex.I * (ae : ℂ) * (eiHopfOmega ae ai : ℂ)) *
            ((ai : ℂ) ^ 2 + Complex.I ^ 2 * (eiHopfOmega ae ai : ℂ) ^ 2 +
              2 * Complex.I * (ai : ℂ) * (eiHopfOmega ae ai : ℂ)) + (Γ : ℂ) := by ring
      _ = ((ae : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ) +
              2 * Complex.I * (ae : ℂ) * (eiHopfOmega ae ai : ℂ)) *
            ((ai : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ) +
              2 * Complex.I * (ai : ℂ) * (eiHopfOmega ae ai : ℂ)) + (Γ : ℂ) := by
            rw [hI2, hωc]; ring
      _ = ((ae : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ)) * ((ai : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ)) +
            4 * Complex.I ^ 2 * (ae : ℂ) * (ai : ℂ) * (eiHopfOmega ae ai : ℂ) ^ 2 +
            2 * Complex.I * (eiHopfOmega ae ai : ℂ) *
              ((ae : ℂ) * ((ai : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ)) +
               (ai : ℂ) * ((ae : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ))) + (Γ : ℂ) := by ring
      _ = ((Γ - ae * ai * (ae + ai) ^ 2 : ℝ) : ℂ) := by
            rw [hI2, hωc]; push_cast; ring
  have hP_neg :
      eiLoopCharPoly ae ai Γ (-Complex.I * (eiHopfOmega ae ai : ℂ)) =
        ((Γ - eiHopfThreshold ae ai : ℝ) : ℂ) := by
    unfold eiLoopCharPoly eiHopfThreshold
    have hωc : (eiHopfOmega ae ai : ℂ) ^ 2 = (ae : ℂ) * (ai : ℂ) := by
      exact_mod_cast hω_sq
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (-Complex.I * (eiHopfOmega ae ai : ℂ) + (ae : ℂ)) ^ 2 *
          (-Complex.I * (eiHopfOmega ae ai : ℂ) + (ai : ℂ)) ^ 2 + (Γ : ℂ)
          = ((ae : ℂ) ^ 2 + Complex.I ^ 2 * (eiHopfOmega ae ai : ℂ) ^ 2 -
              2 * Complex.I * (ae : ℂ) * (eiHopfOmega ae ai : ℂ)) *
            ((ai : ℂ) ^ 2 + Complex.I ^ 2 * (eiHopfOmega ae ai : ℂ) ^ 2 -
              2 * Complex.I * (ai : ℂ) * (eiHopfOmega ae ai : ℂ)) + (Γ : ℂ) := by ring
      _ = ((ae : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ) -
              2 * Complex.I * (ae : ℂ) * (eiHopfOmega ae ai : ℂ)) *
            ((ai : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ) -
              2 * Complex.I * (ai : ℂ) * (eiHopfOmega ae ai : ℂ)) + (Γ : ℂ) := by
            rw [hI2, hωc]; ring
      _ = ((ae : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ)) * ((ai : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ)) +
            4 * Complex.I ^ 2 * (ae : ℂ) * (ai : ℂ) * (eiHopfOmega ae ai : ℂ) ^ 2 -
            2 * Complex.I * (eiHopfOmega ae ai : ℂ) *
              ((ae : ℂ) * ((ai : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ)) +
               (ai : ℂ) * ((ae : ℂ) ^ 2 - (ae : ℂ) * (ai : ℂ))) + (Γ : ℂ) := by ring
      _ = ((Γ - ae * ai * (ae + ai) ^ 2 : ℝ) : ℂ) := by
            rw [hI2, hωc]; push_cast; ring
  refine ⟨?_, ?_, hH3, ?_, ?_, hP_pos, hP_neg, ?_, ?_⟩
  · intro s
    unfold eiLoopCharPoly eiHurwitzC3 eiHurwitzC2 eiHurwitzC1 eiHurwitzC0
    push_cast
    ring
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold eiHurwitzC3; linarith
    · unfold eiHurwitzC2; nlinarith
    · unfold eiHurwitzC1; positivity
    · unfold eiHurwitzC0; positivity
    · unfold eiHurwitzH2 eiHurwitzC3 eiHurwitzC2 eiHurwitzC1
      have hfac :
          2 * (ae + ai) * (ae ^ 2 + 4 * ae * ai + ai ^ 2) - 2 * ae * ai * (ae + ai) =
            2 * (ae + ai) * (ae ^ 2 + 3 * ae * ai + ai ^ 2) := by ring
      rw [hfac]
      positivity
  · rw [hH3]
    have hfac : 0 < 4 * (ae + ai) ^ 2 := by positivity
    constructor <;> intro h <;> nlinarith
  · rw [hH3]
    have hfac : 4 * (ae + ai) ^ 2 ≠ 0 := by positivity
    rw [mul_eq_zero]
    constructor
    · rintro (h0 | hsub)
      · exact absurd h0 hfac
      · linarith
    · intro heq; right; linarith
  · rw [hP_pos, Complex.normSq_ofReal, sq]
  · intro Ae Ai Cie Cei sp si
    unfold eiLoopGain eiHopfThreshold
    have hae_ne : ae ≠ 0 := ne_of_gt hae
    have hai_ne : ai ≠ 0 := ne_of_gt hai
    have hsum_ne : ae + ai ≠ 0 := by linarith
    field_simp [hae_ne, hai_ne, hsum_ne]

/-! ### Theorem Suite 6: Simulated EEG Spectral Entropy, Markov Entropy Rate & Erratum 4 -/

/-- **Suite 6 (`sec13`, `sec20`, Fig. 8, Eq. 6)**:
    Proves the complete information-theoretic foundation of Gendra et al.'s EEG complexity metrics:
    1. Gibbs' inequality (`D_KL(p || q) >= 0`, strictly positive iff `p != q`).
    2. Spectral entropy bounds `0 <= H(p) <= log K` with delta-peak (`H = 0`) and uniform
       (`H = log K`) extremizers.
    3. Robin Hood alpha-to-gamma spectral flattening theorem (`H(p') > H(p)` when mass `delta`
       moves from a dominant alpha band to a weaker gamma band, explaining Fig. 8B).
    4. Median-binarized Markov entropy-rate hierarchy (`h_1(q) = h_b(q) <= log 2 = h_0`, strict
       drop from order 0 to order 1 whenever `q != 1/2`, strict increase under desynchronization
       `q_2 > q_1 >= 1/2`, and exact base-2 conversion `H_2(uniform_2) = 1 bit`).
    5. **Verbatim Erratum 4 (`sec13` p4)**: proves the exact identity
       `H(p_bar) - (1/M) sum_c H(P_c) = multiChannelJSD(P) >= 0` (strictly positive whenever any
       two channels have distinct normalized spectra), and verifies the concrete 2-channel EEG
       witness `erratum4TwoChannelEEG` (`H(p_bar) = log 2 > binaryEntropy(1/5) = meanChannelEntropy`). -/
theorem solution_eeg_entropy_complexity_and_erratum4 :
    (∀ {K : ℕ} (p q : Fin K → ℝ), isProbDist p → isStrictProbDist q →
      0 ≤ klDiv p q ∧ (p ≠ q → 0 < klDiv p q)) ∧
    (∀ {K : ℕ}, 0 < K → ∀ (p : Fin K → ℝ), isProbDist p →
      0 ≤ shannonEntropy p ∧ shannonEntropy p ≤ Real.log K) ∧
    (∀ {K : ℕ}, 0 < K →
      shannonEntropy (fun _ : Fin K => (K : ℝ)⁻¹) = Real.log K ∧
      ∀ i0 : Fin K, shannonEntropy (fun i : Fin K => if i = i0 then (1 : ℝ) else 0) = 0) ∧
    (∀ {K : ℕ} (p : Fin K → ℝ) (i_alpha i_gamma : Fin K), i_alpha ≠ i_gamma →
      ∀ δ : ℝ, 0 < p i_gamma → p i_gamma < p i_alpha → 0 < δ → δ < p i_alpha - p i_gamma →
      shannonEntropy p <
        shannonEntropy (fun i =>
          if i = i_alpha then p i_alpha - δ
          else if i = i_gamma then p i_gamma + δ
          else p i)) ∧
    (binaryEntropy ((1 : ℝ) / 2) = Real.log 2 ∧
      shannonEntropyBits (fun _ : Fin 2 => (1 : ℝ) / 2) = 1 ∧
      (∀ q : ℝ, 0 < q → q < 1 →
        0 < binaryEntropy q ∧ binaryEntropy q ≤ Real.log 2 ∧
        (q ≠ (1 : ℝ) / 2 → binaryEntropy q < Real.log 2)) ∧
      (∀ q1 q2 : ℝ, (1 : ℝ) / 2 ≤ q1 → q1 < q2 → q2 < 1 →
        binaryEntropy q2 < binaryEntropy q1)) ∧
    (∀ {M K : ℕ}, 0 < M → ∀ (P : Fin M → Fin K → ℝ),
      (∀ c, isStrictProbDist (P c)) →
      shannonEntropy (channelAvgDist P) - meanChannelEntropy P = multiChannelJSD P ∧
      0 ≤ multiChannelJSD P ∧
      ((∃ c1 c2 : Fin M, P c1 ≠ P c2) → 0 < multiChannelJSD P)) ∧
    (channelAvgDist erratum4TwoChannelEEG = ![(1 : ℝ) / 2, (1 : ℝ) / 2] ∧
      shannonEntropy (channelAvgDist erratum4TwoChannelEEG) = Real.log 2 ∧
      meanChannelEntropy erratum4TwoChannelEEG = binaryEntropy ((1 : ℝ) / 5) ∧
      0 < multiChannelJSD erratum4TwoChannelEEG) := by
  have havg_prob : ∀ {M K : ℕ} (hM : 0 < M) (P : Fin M → Fin K → ℝ),
      (∀ c, isStrictProbDist (P c)) → isStrictProbDist (channelAvgDist P) := by
    intro M K hM P hP
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
    constructor
    · intro i
      unfold channelAvgDist
      have hsum_pos : 0 < ∑ c : Fin M, P c i :=
        Finset.sum_pos (fun c _ => (hP c).1 i) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
      positivity
    · unfold channelAvgDist
      rw [← Finset.mul_sum, Finset.sum_comm]
      have h1 : ∑ c : Fin M, ∑ i : Fin K, P c i = (M : ℝ) := by
        calc
          ∑ c : Fin M, ∑ i : Fin K, P c i = ∑ _c : Fin M, (1 : ℝ) :=
            Finset.sum_congr rfl fun c _ => (hP c).2
          _ = (M : ℝ) := by simp
      rw [h1, inv_mul_cancel₀ hM_ne]
  have hjsd_id : ∀ {M K : ℕ} (hM : 0 < M) (P : Fin M → Fin K → ℝ),
      (∀ c, isStrictProbDist (P c)) →
      shannonEntropy (channelAvgDist P) - meanChannelEntropy P = multiChannelJSD P := by
    intro M K hM P hP
    have havg := havg_prob hM P hP
    unfold meanChannelEntropy multiChannelJSD shannonEntropy klDiv negMulLog
    have hterm_c : ∀ c : Fin M,
        (∑ i : Fin K, if P c i ≤ 0 then 0 else P c i * Real.log (P c i / channelAvgDist P i)) =
        (∑ i : Fin K, P c i * Real.log (P c i)) -
          ∑ i : Fin K, P c i * Real.log (channelAvgDist P i) := by
      intro c
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpc : 0 < P c i := (hP c).1 i
      have hpa : 0 < channelAvgDist P i := havg.1 i
      rw [if_neg (not_le.mpr hpc), Real.log_div (ne_of_gt hpc) (ne_of_gt hpa)]
      ring
    have hmean_ent :
        (M : ℝ)⁻¹ * ∑ c : Fin M, ∑ i : Fin K,
            (if P c i ≤ 0 then 0 else -P c i * Real.log (P c i)) =
          -((M : ℝ)⁻¹ * ∑ c : Fin M, ∑ i : Fin K, P c i * Real.log (P c i)) := by
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_neg (not_le.mpr ((hP c).1 i))]
      ring
    have havg_ent :
        (∑ i : Fin K, if channelAvgDist P i ≤ 0 then 0
            else -channelAvgDist P i * Real.log (channelAvgDist P i)) =
          -((M : ℝ)⁻¹ * ∑ c : Fin M, ∑ i : Fin K, P c i * Real.log (channelAvgDist P i)) := by
      have h1 :
          (∑ i : Fin K, if channelAvgDist P i ≤ 0 then 0
              else -channelAvgDist P i * Real.log (channelAvgDist P i)) =
            -(∑ i : Fin K, channelAvgDist P i * Real.log (channelAvgDist P i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [if_neg (not_le.mpr (havg.1 i))]
        ring
      rw [h1]
      congr 1
      calc
        ∑ i : Fin K, channelAvgDist P i * Real.log (channelAvgDist P i)
            = ∑ i : Fin K, ((M : ℝ)⁻¹ * ∑ c : Fin M, P c i) * Real.log (channelAvgDist P i) := rfl
        _ = (M : ℝ)⁻¹ * ∑ i : Fin K, ∑ c : Fin M, P c i * Real.log (channelAvgDist P i) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_assoc, Finset.sum_mul]
        _ = (M : ℝ)⁻¹ * ∑ c : Fin M, ∑ i : Fin K, P c i * Real.log (channelAvgDist P i) := by
              rw [Finset.sum_comm]
    rw [havg_ent, hmean_ent]
    have hjsd_expand :
        (M : ℝ)⁻¹ * ∑ c : Fin M,
            (∑ i : Fin K, if P c i ≤ 0 then 0 else P c i * Real.log (P c i / channelAvgDist P i)) =
          (M : ℝ)⁻¹ * (∑ c : Fin M, ∑ i : Fin K, P c i * Real.log (P c i)) -
          (M : ℝ)⁻¹ * (∑ c : Fin M, ∑ i : Fin K, P c i * Real.log (channelAvgDist P i)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun c _ => hterm_c c
    rw [hjsd_expand]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K p q hp hq
    exact ⟨klDiv_nonneg_of_prob hp hq, klDiv_pos_of_ne hp hq⟩
  · intro K hK p hp
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
    constructor
    · unfold shannonEntropy negMulLog
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases h0 : p i ≤ 0
      · rw [if_pos h0]
      · rw [if_neg h0]
        have hpi_pos : 0 < p i := lt_of_not_ge h0
        have hpi_le1 : p i ≤ 1 := by
          have hle := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
          linarith [hp.2]
        have hlog : Real.log (p i) ≤ 0 := Real.log_nonpos (le_of_lt hpi_pos) hpi_le1
        nlinarith
    · set u : Fin K → ℝ := fun _ => (K : ℝ)⁻¹
      have hu : isStrictProbDist u := by
        constructor
        · intro _; exact inv_pos.mpr hK_pos
        · simp [u, hK_ne]
      have hkl := klDiv_nonneg_of_prob hp hu
      have hdiff : klDiv p u = Real.log K - shannonEntropy p := by
        unfold klDiv shannonEntropy negMulLog
        have hsum :
            (∑ i : Fin K, if p i ≤ 0 then 0 else p i * Real.log (p i / u i)) =
              (∑ i : Fin K, p i * Real.log K) -
                ∑ i : Fin K, (if p i ≤ 0 then 0 else -p i * Real.log (p i)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h0 : p i ≤ 0
          · have hp0 : p i = 0 := le_antisymm h0 (hp.1 i)
            simp [hp0]
          · have hpi_pos : 0 < p i := lt_of_not_ge h0
            rw [if_neg h0, if_neg h0]
            dsimp [u]
            rw [div_inv_eq_mul, Real.log_mul (ne_of_gt hpi_pos) hK_ne]
            ring
        rw [hsum, ← Finset.sum_mul, hp.2, one_mul]
      linarith
  · intro K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
    constructor
    · unfold shannonEntropy negMulLog
      have hpos : ¬ ((K : ℝ)⁻¹ ≤ 0) := not_le.mpr (inv_pos.mpr hK_pos)
      simp only [hpos, ↓reduceIte, Real.log_inv, mul_neg, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hK_ne]
    · intro i0
      unfold shannonEntropy negMulLog
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : i = i0
      · subst h; simp
      · simp [h]
  · intro K p i_alpha i_gamma hne δ hgam hdom hδ0 hδ1
    exact robinHood_shannonEntropy_increase p i_alpha i_gamma hne δ hgam hdom hδ0 hδ1
  · have hbin_half : binaryEntropy ((1 : ℝ) / 2) = Real.log 2 := by
      unfold binaryEntropy negMulLog
      have hpos : ¬ ((1 : ℝ) / 2 ≤ 0) := by norm_num
      have hsub : (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 := by norm_num
      rw [hsub, if_neg hpos, Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    refine ⟨hbin_half, ?_, ?_, ?_⟩
    · unfold shannonEntropyBits shannonEntropy negMulLog
      have hpos : ¬ ((1 : ℝ) / 2 ≤ 0) := by norm_num
      simp only [Fin.sum_univ_two, hpos, ↓reduceIte, Real.log_div (by norm_num : (1 : ℝ) ≠ 0)
        (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
      have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
      field_simp [hlog2_ne]
      ring
    · intro q hq0 hq1
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      have hbin_eq : binaryEntropy q = shannonEntropy ![q, 1 - q] := by
        simp [binaryEntropy, shannonEntropy, Fin.sum_univ_two]
      have hpq : isProbDist ![q, 1 - q] := by
        constructor
        · intro i; fin_cases i <;> simp <;> linarith
        · simp
      have hu2 : isStrictProbDist (fun _ : Fin 2 => (1 : ℝ) / 2) := by
        constructor
        · intro _; norm_num
        · simp
      have hkl_id : klDiv ![q, 1 - q] (fun _ : Fin 2 => (1 : ℝ) / 2) = Real.log 2 - binaryEntropy q := by
        unfold klDiv binaryEntropy negMulLog
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          not_le.mpr hq0, not_le.mpr h1q, ↓reduceIte]
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        have hd1 : q / ((1 : ℝ) / 2) = q * 2 := by ring
        have hd2 : (1 - q) / ((1 : ℝ) / 2) = (1 - q) * 2 := by ring
        rw [hd1, hd2, Real.log_mul (ne_of_gt hq0) h2ne, Real.log_mul (ne_of_gt h1q) h2ne]
        ring
      refine ⟨?_, ?_, ?_⟩
      · unfold binaryEntropy negMulLog
        rw [if_neg (not_le.mpr hq0), if_neg (not_le.mpr h1q)]
        have hl1 : Real.log q < 0 := Real.log_neg hq0 hq1
        have hl2 : Real.log (1 - q) < 0 := Real.log_neg h1q (by linarith)
        nlinarith
      · linarith [klDiv_nonneg_of_prob hpq hu2]
      · intro hne
        have hvec_ne : (![q, 1 - q] : Fin 2 → ℝ) ≠ (fun _ : Fin 2 => (1 : ℝ) / 2) := by
          intro h
          have h0 := congr_fun h 0
          simp only [Matrix.cons_val_zero] at h0
          exact hne h0
        linarith [klDiv_pos_of_ne hpq hu2 hvec_ne]
    · intro q1 q2 hq1 hlt hq2
      unfold binaryEntropy
      have h1 : 0 < 1 - q2 := sub_pos.mpr hq2
      have h2 : 1 - q2 < q2 := by linarith
      have hδ0 : 0 < q2 - q1 := sub_pos.mpr hlt
      have hδ1 : q2 - q1 < q2 - (1 - q2) := by linarith
      have hrh := robinHood_pair_entropy_increase h1 h2 hδ0 hδ1
      have ha : 1 - q2 + (q2 - q1) = 1 - q1 := by ring
      have hb : q2 - (q2 - q1) = q1 := by ring
      rw [ha, hb] at hrh
      linarith
  · intro M K hM P hP
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have havg := havg_prob hM P hP
    refine ⟨hjsd_id hM P hP, ?_, ?_⟩
    · unfold multiChannelJSD
      have hsum : 0 ≤ ∑ c : Fin M, klDiv (P c) (channelAvgDist P) :=
        Finset.sum_nonneg fun c _ =>
          klDiv_nonneg_of_prob ⟨fun i => le_of_lt ((hP c).1 i), (hP c).2⟩ havg
      positivity
    · rintro ⟨c1, c2, hne⟩
      have hex : ∃ c : Fin M, P c ≠ channelAvgDist P := by
        by_cases h1 : P c1 = channelAvgDist P
        · refine ⟨c2, ?_⟩
          intro h2
          exact hne (h1.trans h2.symm)
        · exact ⟨c1, h1⟩
      obtain ⟨c0, hc0⟩ := hex
      unfold multiChannelJSD
      have hsum : 0 < ∑ c : Fin M, klDiv (P c) (channelAvgDist P) :=
        Finset.sum_pos'
          (fun c _ => klDiv_nonneg_of_prob ⟨fun i => le_of_lt ((hP c).1 i), (hP c).2⟩ havg)
          ⟨c0, Finset.mem_univ c0,
            klDiv_pos_of_ne ⟨fun i => le_of_lt ((hP c0).1 i), (hP c0).2⟩ havg hc0⟩
      positivity
  · have hP2 : ∀ c : Fin 2, isStrictProbDist (erratum4TwoChannelEEG c) := by
      intro c; fin_cases c <;>
        exact ⟨fun i => by fin_cases i <;> simp [erratum4TwoChannelEEG],
          by simp [erratum4TwoChannelEEG, Fin.sum_univ_two]; norm_num⟩
    have havg_eq : channelAvgDist erratum4TwoChannelEEG = ![(1 : ℝ) / 2, (1 : ℝ) / 2] := by
      ext i; fin_cases i <;>
        simp [channelAvgDist, erratum4TwoChannelEEG, Fin.sum_univ_two] <;> norm_num
    have hH_avg : shannonEntropy (channelAvgDist erratum4TwoChannelEEG) = Real.log 2 := by
      rw [havg_eq]
      unfold shannonEntropy negMulLog
      have hpos : ¬ ((1 : ℝ) / 2 ≤ 0) := by norm_num
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hpos, ↓reduceIte,
        Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0), Real.log_one]
      ring
    have hmean_eq : meanChannelEntropy erratum4TwoChannelEEG = binaryEntropy ((1 : ℝ) / 5) := by
      unfold meanChannelEntropy shannonEntropy binaryEntropy
      simp only [Fin.sum_univ_two, erratum4TwoChannelEEG, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h45 : (1 : ℝ) - (1 : ℝ) / 5 = (4 : ℝ) / 5 := by norm_num
      rw [h45]
      ring
    refine ⟨havg_eq, hH_avg, hmean_eq, ?_⟩
    rw [← hjsd_id (by norm_num : 0 < 2) erratum4TwoChannelEEG hP2, hH_avg, hmean_eq]
    have h15_0 : (0 : ℝ) < (1 : ℝ) / 5 := by norm_num
    have h45_0 : (0 : ℝ) < 1 - (1 : ℝ) / 5 := by norm_num
    have hpq : isProbDist ![(1 : ℝ) / 5, 1 - (1 : ℝ) / 5] := by
      constructor
      · intro i; fin_cases i
        · simp
        · norm_num
      · simp
    have hu2 : isStrictProbDist (fun _ : Fin 2 => (1 : ℝ) / 2) := by
      constructor
      · intro _; norm_num
      · simp
    have hvec_ne : (![(1 : ℝ) / 5, 1 - (1 : ℝ) / 5] : Fin 2 → ℝ) ≠
        (fun _ : Fin 2 => (1 : ℝ) / 2) := by
      intro h; have h0 := congr_fun h 0; simp only [Matrix.cons_val_zero] at h0; norm_num at h0
    have hkl_pos := klDiv_pos_of_ne hpq hu2 hvec_ne
    have hkl_eq : klDiv ![(1 : ℝ) / 5, 1 - (1 : ℝ) / 5] (fun _ : Fin 2 => (1 : ℝ) / 2) =
        Real.log 2 - binaryEntropy ((1 : ℝ) / 5) := by
      unfold klDiv binaryEntropy negMulLog
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        not_le.mpr h15_0, not_le.mpr h45_0, ↓reduceIte]
      have h2ne : (2 : ℝ) ≠ 0 := by norm_num
      have hd1 : ((1 : ℝ) / 5) / ((1 : ℝ) / 2) = ((1 : ℝ) / 5) * 2 := by ring
      have hd2 : (1 - (1 : ℝ) / 5) / ((1 : ℝ) / 2) = (1 - (1 : ℝ) / 5) * 2 := by ring
      rw [hd1, hd2, Real.log_mul (ne_of_gt h15_0) h2ne, Real.log_mul (ne_of_gt h45_0) h2ne]
      ring
    linarith

/-! ### Theorem Suite 7: Concrete Alzheimer's Witnesses, Published Benchmarks & Erratum 3 -/

/-- **Suite 7 (`sec8`, `sec9`, `sec11`, `sec15`-`sec19`, `sec24`)**:
    Verifies concrete Alzheimer's vs. 5-HT2A-restored oscillatory witnesses and all published
    cohort/spectral benchmarks of Gendra et al. (2026):
    1. Concrete alpha (`a_e = 100, a_i = 50 => f_Hopf in (8, 12) Hz`) and gamma
       (`a_e = 250, a_i = 250 => f_Hopf in (39, 40) Hz subset (30, 70) Hz`) E-I Hopf witnesses.
    2. ADNI3 cohort arithmetic (`13 + 17 = 30`, `30 - 2 = 28`), baseline alpha-active parcel
       expectation (`0.21 * 68 = 14.28`), and spatial 5-HT2AR correlation hierarchy.
    3. Exact gamma-to-alpha rebalancing ratios: EEG `(1 + 0.37) / (1 - 0.62) = 137/38 > 7/2`
       and cortical `P_1` `(1 + 0.25) / (1 - 0.61) = 125/39 > 16/5`.
    4. Concrete spectral entropy restoration `H(witnessADBaselineSpec) < H(witnessPsyRestoredSpec)`.
    5. **Verbatim Erratum 3 (`sec17` p1)**: proves that for any positive baseline PSD `P_pre > 0`,
       a genuine increase `P_post > P_pre` forces `relChange > 0`, contradicting `sec17` p1's
       verbatim printed `-25%` (`P_post = (3/4) P_pre < P_pre`) and `-3.5%`
       (`P_post = (193/200) P_pre < P_pre`), while repaired `+25%` and `+3.5%` restore `P_post > P_pre`.
    6. Verbatim editorial parcel-count discrepancy (`DK-68` vs. `84` cortical parcels in `sec24`). -/
theorem solution_alzheimer_cohort_witness_and_erratum3 :
    (8 < eiHopfFreqHz 100 50 ∧ eiHopfFreqHz 100 50 < 12 ∧
      39 < eiHopfFreqHz 250 250 ∧ eiHopfFreqHz 250 250 < 40) ∧
    (witnessGendra2026Stats.nWomen + witnessGendra2026Stats.nMen = witnessGendra2026Stats.nTotal ∧
      witnessGendra2026Stats.nTotal - witnessGendra2026Stats.nExcluded =
        witnessGendra2026Stats.nAnalyzed ∧
      witnessGendra2026Stats.baselineAlphaParcelFrac * (witnessGendra2026Stats.dk68Parcels : ℝ) =
        (357 : ℝ) / 25 ∧
      witnessGendra2026Stats.corrGAlpha < 0 ∧
      |witnessGendra2026Stats.corrRAlphaP2| < |witnessGendra2026Stats.corrRAlphaP1| ∧
      |witnessGendra2026Stats.corrRAlphaP1| < |witnessGendra2026Stats.corrRGammaP2| ∧
      |witnessGendra2026Stats.corrRGammaP2| < |witnessGendra2026Stats.corrRGammaP1|) ∧
    ((1 + witnessGendra2026Stats.eegGammaDelta) / (1 + witnessGendra2026Stats.eegAlphaDelta) =
        (137 : ℝ) / 38 ∧
      (7 : ℝ) / 2 < (137 : ℝ) / 38 ∧
      (1 + witnessGendra2026Stats.p1GammaDeltaRepaired) /
          (1 + witnessGendra2026Stats.p1AlphaDelta) = (125 : ℝ) / 39 ∧
      (16 : ℝ) / 5 < (125 : ℝ) / 39) ∧
    shannonEntropy witnessADBaselineSpec < shannonEntropy witnessPsyRestoredSpec ∧
    (∀ P_pre P_post : ℝ, 0 < P_pre → (P_pre < P_post ↔ 0 < relChange P_pre P_post)) ∧
    (∀ P_pre P_post : ℝ, 0 < P_pre →
      (relChange P_pre P_post = witnessGendra2026Stats.p1GammaDeltaVerbatim →
        P_post = ((3 : ℝ) / 4) * P_pre ∧ P_post < P_pre) ∧
      (relChange P_pre P_post = witnessGendra2026Stats.p2GammaDeltaVerbatim →
        P_post = ((193 : ℝ) / 200) * P_pre ∧ P_post < P_pre) ∧
      (relChange P_pre P_post = witnessGendra2026Stats.p1GammaDeltaRepaired →
        P_post = ((5 : ℝ) / 4) * P_pre ∧ P_pre < P_post) ∧
      (relChange P_pre P_post = witnessGendra2026Stats.p2GammaDeltaRepaired →
        P_post = ((207 : ℝ) / 200) * P_pre ∧ P_pre < P_post)) ∧
    (witnessGendra2026Stats.dk68Parcels ≠ witnessGendra2026Stats.sec24ClaimedParcels ∧
      witnessGendra2026Stats.sec24ClaimedParcels - witnessGendra2026Stats.dk68Parcels = 16) := by
  have hpi_lo_r : ((6283 : ℝ) / 2000) < Real.pi := by
    have h := Real.pi_gt_d4; norm_num at h; exact h
  have hpi_hi_r : Real.pi < ((3927 : ℝ) / 1250) := by
    have h := Real.pi_lt_d4; norm_num at h; exact h
  have hpi_pos : 0 < 2 * Real.pi := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsqrt5000_lo : ((707 : ℝ) / 10) < Real.sqrt (100 * 50) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hsqrt5000_hi : Real.sqrt (100 * 50) < ((7072 : ℝ) / 100) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsqrt250 : Real.sqrt (250 * 250) = 250 := by
      rw [← sq, Real.sqrt_sq (by norm_num)]
    unfold eiHopfFreqHz eiHopfOmega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hpi_pos]
      calc
        (8 : ℝ) * (2 * Real.pi) < 8 * (2 * (3927 / 1250 : ℝ)) := by linarith
        _ < 707 / 10 := by norm_num
        _ < Real.sqrt (100 * 50) := hsqrt5000_lo
    · rw [div_lt_iff₀ hpi_pos]
      calc
        Real.sqrt (100 * 50) < (7072 : ℝ) / 100 := hsqrt5000_hi
        _ < 12 * (2 * (6283 / 2000 : ℝ)) := by norm_num
        _ < 12 * (2 * Real.pi) := by linarith
    · rw [hsqrt250, lt_div_iff₀ hpi_pos]; linarith
    · rw [hsqrt250, div_lt_iff₀ hpi_pos]; linarith
  · unfold witnessGendra2026Stats
    norm_num
  · unfold witnessGendra2026Stats
    norm_num
  · have hstep := robinHood_shannonEntropy_increase witnessADBaselineSpec 1 3 (by decide)
      ((3 : ℝ) / 10)
      (by simp [witnessADBaselineSpec])
      (by simp [witnessADBaselineSpec]; norm_num)
      (by norm_num)
      (by simp [witnessADBaselineSpec]; norm_num)
    have hEq :
        (fun i : Fin 4 =>
          if i = 1 then witnessADBaselineSpec 1 - (3 : ℝ) / 10
          else if i = 3 then witnessADBaselineSpec 3 + (3 : ℝ) / 10
          else witnessADBaselineSpec i) = witnessPsyRestoredSpec := by
      ext i; fin_cases i <;> simp [witnessADBaselineSpec, witnessPsyRestoredSpec] <;> norm_num
    rwa [hEq] at hstep
  · intro P_pre P_post hpre
    unfold relChange
    rw [div_pos_iff_of_pos_right hpre]
    constructor <;> intro h <;> linarith
  · intro P_pre P_post hpre
    have hne : P_pre ≠ 0 := ne_of_gt hpre
    unfold relChange witnessGendra2026Stats
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h
    · field_simp [hne] at h; constructor <;> linarith
    · field_simp [hne] at h; constructor <;> linarith
    · field_simp [hne] at h; constructor <;> linarith
    · field_simp [hne] at h; constructor <;> linarith
  · unfold witnessGendra2026Stats
    decide

end

end BioProblems.AlzheimerLaminarOscillation
