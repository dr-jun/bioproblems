import BioProblems.Statements.ExponentialIFAdaptation

/-!
# Formal Proofs for Exponential Integrate-and-Fire Model with Slow Adaptation Currents

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites and all
4 verbatim-verified published mathematical errata for:

Victor J. Barranca, Daniel C. Johnson, Jennifer L. Moyher, Joshua P. Sauppe,
Maxim S. Shkarayev, Gregor Kovacic & David Cai (2014),
*Dynamics of the exponential integrate-and-fire model with slow currents and adaptation*,
*Journal of Computational Neuroscience* 37(1), 161-180,
DOI:10.1007/s10827-013-0494-0, PMID:24443127, PMCID:PMC4082791.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.ExponentialIFAdaptation

noncomputable section

open Matrix Filter Topology MeasureTheory Set

/-! ### Auxiliary Analytical & Exponential-Bound Helpers -/

private lemma exp_ge_quad {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_ge_quartic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx
  have h2 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  have h3 : (Real.exp (-x))⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ h1 h2
  rwa [Real.exp_neg, inv_inv] at h3

private lemma exp_four_ninths_le : Real.exp ((4 : ℝ) / 9) ≤ (157 : ℝ) / 100 := by
  have h := Real.exp_bound (x := (4 : ℝ) / 9) (by norm_num) (n := 4) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 4, ((4 : ℝ) / 9) ^ m / (m.factorial : ℝ) =
      1 + (4 : ℝ) / 9 + ((4 : ℝ) / 9) ^ 2 / 2 + ((4 : ℝ) / 9) ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  have habs := (abs_le.mp h).2
  norm_num at habs ⊢
  linarith

private lemma exp_forty_ninths_bounds :
    (700 : ℝ) / 9 < Real.exp ((40 : ℝ) / 9) ∧ Real.exp ((40 : ℝ) / 9) < 100 := by
  constructor
  · have h59 : (7604 : ℝ) / 4374 ≤ Real.exp ((5 : ℝ) / 9) := by
      have h := exp_ge_cubic (x := (5 : ℝ) / 9) (by norm_num)
      linarith
    have hpow : ((7604 : ℝ) / 4374) ^ 8 ≤ (Real.exp ((5 : ℝ) / 9)) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) h59 8
    have heq : (Real.exp ((5 : ℝ) / 9)) ^ 8 = Real.exp ((40 : ℝ) / 9) := by
      rw [← Real.exp_nat_mul]
      congr 1; norm_num
    rw [heq] at hpow
    have hnum : (700 : ℝ) / 9 < ((7604 : ℝ) / 4374) ^ 8 := by norm_num
    linarith
  · have h49 : Real.exp ((4 : ℝ) / 9) ≤ (157 : ℝ) / 100 := exp_four_ninths_le
    have hpow : (Real.exp ((4 : ℝ) / 9)) ^ 10 ≤ ((157 : ℝ) / 100) ^ 10 :=
      pow_le_pow_left₀ (Real.exp_pos _).le h49 10
    have heq : (Real.exp ((4 : ℝ) / 9)) ^ 10 = Real.exp ((40 : ℝ) / 9) := by
      rw [← Real.exp_nat_mul]
      congr 1; norm_num
    rw [heq] at hpow
    have hnum : ((157 : ℝ) / 100) ^ 10 < 100 := by norm_num
    linarith

private lemma exp_one_ge : (65 : ℝ) / 24 ≤ Real.exp 1 := by
  have h := exp_ge_quartic (x := (1 : ℝ)) (by norm_num)
  linarith

private lemma exp_eq_one_imp_zero {x : ℝ} (h : Real.exp x = 1) : x = 0 :=
  Real.exp_injective (by simpa [Real.exp_zero] using h)

private lemma hasDerivAt_exp_shift_div (c d x : ℝ) :
    HasDerivAt (fun t => Real.exp ((t - c) / d)) ((1 / d) * Real.exp ((x - c) / d)) x := by
  have h1 : HasDerivAt (fun t => (t - c) / d) (1 / d) x :=
    ((hasDerivAt_id x).sub_const c).div_const d
  exact h1.exp.congr_deriv (by ring)

private lemma exp_sub_one_ge_gt {x : ℝ} (hx : 0 < x) :
    2 * (Real.exp x - 1) < x * (Real.exp x + 1) := by
  let g : ℝ → ℝ := fun t => (t - 1) * Real.exp t + 1
  have hg_deriv : ∀ t, HasDerivAt g (t * Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    exact ((h1.mul h2).add_const 1).congr_deriv (by ring)
  have hg_mono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    exact mul_pos (mem_Ioi.mp ht) (Real.exp_pos t)
  have hg_pos : ∀ t ∈ Ioi 0, 0 < g t := by
    intro t ht
    have h0 : g 0 = 0 := by simp [g]
    rw [← h0]
    exact hg_mono (mem_Ici.mpr le_rfl) (le_of_lt (mem_Ioi.mp ht)) (mem_Ioi.mp ht)
  let f : ℝ → ℝ := fun t => (t - 2) * Real.exp t + t + 2
  have hf_deriv : ∀ t, HasDerivAt f (g t) t := by
    intro t
    have h1 : HasDerivAt (fun s => s - 2) 1 t := (hasDerivAt_id t).sub_const 2
    have h2 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    exact (((h1.mul h2).add (hasDerivAt_id t)).add_const 2).congr_deriv (by dsimp [g]; ring)
  have hf_mono : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t => (hf_deriv t).continuousAt).continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hf_deriv t).deriv]
    exact hg_pos t ht
  have hf0 : f 0 = 0 := by simp [f]
  have hfx : 0 < f x := by
    rw [← hf0]
    exact hf_mono (mem_Ici.mpr le_rfl) (le_of_lt hx) hx
  dsimp [f] at hfx
  linarith

private lemma hasDerivAt_eifRHS (p : EIFParams) (I V : ℝ) :
    HasDerivAt (eifRHS p I) ((p.gL / p.C) * (Real.exp ((V - p.VT) / p.ΔT) - 1)) V := by
  have h1 : HasDerivAt (fun v => p.VL - v) (-1) V := (hasDerivAt_id V).const_sub p.VL
  have h2 : HasDerivAt (fun v => p.ΔT * Real.exp ((v - p.VT) / p.ΔT))
      (Real.exp ((V - p.VT) / p.ΔT)) V :=
    ((hasDerivAt_exp_shift_div p.VT p.ΔT V).const_mul p.ΔT).congr_deriv (by
      field_simp [p.hΔT.ne'])
  have h3 := (((h1.add h2).const_mul p.gL).add_const I).div_const p.C
  exact h3.congr_deriv (by ring)

private lemma hasDerivAt_eifRHS_deriv (p : EIFParams) (V : ℝ) :
    HasDerivAt (fun v => (p.gL / p.C) * (Real.exp ((v - p.VT) / p.ΔT) - 1))
      ((p.gL / (p.C * p.ΔT)) * Real.exp ((V - p.VT) / p.ΔT)) V :=
  (((hasDerivAt_exp_shift_div p.VT p.ΔT V).sub_const 1).const_mul (p.gL / p.C)).congr_deriv (by
    field_simp [p.hC.ne', p.hΔT.ne'])

private lemma hasDerivAt_nInfM (V : ℝ) :
    HasDerivAt nInfM ((1 / 9 : ℝ) * nInfM V * (1 - nInfM V)) V := by
  have hlin : HasDerivAt (fun v => -(v + 30) / 9) (-1 / 9 : ℝ) V :=
    ((((hasDerivAt_id V).add_const (30 : ℝ)).neg).div_const (9 : ℝ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun v => 1 + Real.exp (-(v + 30) / 9))
      ((-1 / 9 : ℝ) * Real.exp (-(V + 30) / 9)) V :=
    (hlin.exp.const_add 1).congr_deriv (by ring)
  have hne : 1 + Real.exp (-(V + 30) / 9) ≠ 0 := by positivity
  have hinv : HasDerivAt (fun v => 1 / (1 + Real.exp (-(v + 30) / 9)))
      ((0 * (1 + Real.exp (-(V + 30) / 9)) -
        1 * ((-1 / 9 : ℝ) * Real.exp (-(V + 30) / 9))) / (1 + Real.exp (-(V + 30) / 9)) ^ 2) V :=
    (hasDerivAt_const V (1 : ℝ)).div hden hne
  exact hinv.congr_deriv (by
    unfold nInfM
    set E := Real.exp (-(V + 30) / 9)
    have hE : 1 + E ≠ 0 := hne
    field_simp [hE]
    ring)

private lemma nInfM_bounds (V : ℝ) : 0 < nInfM V ∧ nInfM V < 1 := by
  have he : 0 < Real.exp (-(V + 30) / 9) := Real.exp_pos _
  constructor
  · unfold nInfM; positivity
  · unfold nInfM
    rw [div_lt_one (by linarith)]
    linarith

private lemma alphaM_pos_and_betaM_pos (V : ℝ) :
    0 < alphaM V ∧ 0 < betaM V ∧ alphaM V = Real.exp ((V + 30) / 9) * betaM V := by
  by_cases hV : V = -30
  · subst hV
    norm_num [alphaM, betaM]
  · have hu : V + 30 ≠ 0 := fun h => hV (by linarith)
    set x := (V + 30) / 9 with hx_def
    have hx : x ≠ 0 := div_ne_zero hu (by norm_num)
    have hneg_ne : 1 - Real.exp (-x) ≠ 0 := by
      intro h
      have h0 : -x = 0 := exp_eq_one_imp_zero (by linarith)
      exact hx (by linarith)
    have hpos_ne : 1 - Real.exp x ≠ 0 := by
      intro h
      exact hx (exp_eq_one_imp_zero (by linarith))
    have halpha : 0 < alphaM V := by
      simp only [alphaM, hV, ↓reduceIte]
      have harg : -(V + 30) / 9 = -x := by rw [hx_def]; ring
      rw [harg]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hnum : (1 : ℝ) / 10000 * (V + 30) < 0 := by
          have : V + 30 < 0 := by linarith [hx_def]
          linarith
        have hden : 1 - Real.exp (-x) < 0 := by
          have : 1 < Real.exp (-x) := Real.one_lt_exp_iff.mpr (by linarith)
          linarith
        exact div_pos_of_neg_of_neg hnum hden
      · have hnum : 0 < (1 : ℝ) / 10000 * (V + 30) := by
          have : 0 < V + 30 := by linarith [hx_def]
          linarith
        have hden : 0 < 1 - Real.exp (-x) := by
          have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          linarith
        exact div_pos hnum hden
    have hbeta : 0 < betaM V := by
      simp only [betaM, hV, ↓reduceIte]
      rw [← hx_def]
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hnum : 0 < -(1 : ℝ) / 10000 * (V + 30) := by
          have : V + 30 < 0 := by linarith [hx_def]
          linarith
        have hden : 0 < 1 - Real.exp x := by
          have : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hlt
          linarith
        exact div_pos hnum hden
      · have hnum : -(1 : ℝ) / 10000 * (V + 30) < 0 := by
          have : 0 < V + 30 := by linarith [hx_def]
          linarith
        have hden : 1 - Real.exp x < 0 := by
          have : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hgt
          linarith
        exact div_pos_of_neg_of_neg hnum hden
    have hratio : alphaM V = Real.exp x * betaM V := by
      simp only [alphaM, betaM, hV, ↓reduceIte]
      have harg : -(V + 30) / 9 = -x := by rw [hx_def]; ring
      rw [harg, ← hx_def]
      have hexp_mul : Real.exp x * (1 - Real.exp (-x)) = -(1 - Real.exp x) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        ring
      field_simp [hneg_ne, hpos_ne]
      nlinarith [hexp_mul]
    exact ⟨halpha, hbeta, hratio⟩

private lemma tauMRepaired_pos (V : ℝ) : 0 < tauMRepaired V := by
  have ⟨ha, hb, _⟩ := alphaM_pos_and_betaM_pos V
  unfold tauMRepaired
  positivity

private lemma continuous_alphaM_add_betaM : Continuous (fun V => alphaM V + betaM V) := by
  rw [continuous_iff_continuousAt]
  intro V0
  by_cases hV0 : V0 = -30
  · subst hV0
    have hval : alphaM (-30) + betaM (-30) = (18 : ℝ) / 10000 := by
      norm_num [alphaM, betaM]
    rw [continuousAt_iff_punctured_nhds, hval]
    have hslope : Tendsto (fun x : ℝ => (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
      simpa [Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using hd
    have hlin : Tendsto (fun V : ℝ => (V + 30) / 9) (𝓝[≠] (-30 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun V : ℝ => (V + 30) / 9) := by fun_prop
        have h0 : ((-30 : ℝ) + 30) / 9 = 0 := by norm_num
        rw [← h0]
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with V hV
        have hVne : V ≠ -30 := mem_compl_singleton_iff.mp hV
        rw [mem_compl_singleton_iff]
        intro hzero
        exact hVne (by linarith)
    have hnum : Tendsto (fun x : ℝ => (9 : ℝ) / 10000 * (Real.exp x + 1)) (𝓝[≠] 0)
        (𝓝 ((18 : ℝ) / 10000)) := by
      have hc : Continuous (fun x : ℝ => (9 : ℝ) / 10000 * (Real.exp x + 1)) := by fun_prop
      have h0 : (9 : ℝ) / 10000 * (Real.exp 0 + 1) = (18 : ℝ) / 10000 := by
        simp; norm_num
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hquot : Tendsto (fun x : ℝ => ((9 : ℝ) / 10000 * (Real.exp x + 1)) / ((Real.exp x - 1) / x))
        (𝓝[≠] 0) (𝓝 ((18 : ℝ) / 10000)) := by
      have h := hnum.div hslope one_ne_zero
      rw [div_one] at h
      exact h
    have hcomp := hquot.comp hlin
    have heq_ev : (fun V : ℝ => alphaM V + betaM V) =ᶠ[𝓝[≠] (-30 : ℝ)]
        (fun V : ℝ => ((9 : ℝ) / 10000 * (Real.exp ((V + 30) / 9) + 1)) /
          ((Real.exp ((V + 30) / 9) - 1) / ((V + 30) / 9))) := by
      filter_upwards [self_mem_nhdsWithin] with V hV
      have hVne : V ≠ -30 := mem_compl_singleton_iff.mp hV
      have hu : V + 30 ≠ 0 := fun h => hVne (by linarith)
      set x := (V + 30) / 9 with hx_def
      have hx : x ≠ 0 := div_ne_zero hu (by norm_num)
      have hpos_ne : Real.exp x - 1 ≠ 0 := fun h => hx (exp_eq_one_imp_zero (by linarith))
      have hneg_ne : 1 - Real.exp (-x) ≠ 0 := by
        intro h
        have h0 : -x = 0 := exp_eq_one_imp_zero (by linarith)
        exact hx (by linarith)
      have h1m : 1 - Real.exp x ≠ 0 := fun h => hpos_ne (by linarith)
      simp only [alphaM, betaM, hVne, ↓reduceIte]
      have harg : -(V + 30) / 9 = -x := by rw [hx_def]; ring
      rw [harg, ← hx_def]
      have hV30 : V + 30 = 9 * x := by rw [hx_def]; ring
      rw [hV30]
      have hEpos : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      rw [Real.exp_neg] at hneg_ne ⊢
      field_simp [hx, hpos_ne, hneg_ne, h1m, hEpos]
      ring
    exact hcomp.congr' heq_ev.symm
  · have hopen : IsOpen ({(-30 : ℝ)}ᶜ) := isOpen_compl_singleton
    have hmem : V0 ∈ ({(-30 : ℝ)}ᶜ) := mem_compl_singleton_iff.mpr hV0
    have hnhds : ({(-30 : ℝ)}ᶜ) ∈ 𝓝 V0 := hopen.mem_nhds hmem
    have hcont_fn : ContinuousAt (fun V : ℝ =>
        ((1 : ℝ) / 10000 * (V + 30)) / (1 - Real.exp (-(V + 30) / 9)) +
        (-(1 : ℝ) / 10000 * (V + 30)) / (1 - Real.exp ((V + 30) / 9))) V0 := by
      have hu : V0 + 30 ≠ 0 := fun h => hV0 (by linarith)
      have h1 : 1 - Real.exp (-(V0 + 30) / 9) ≠ 0 := by
        intro h
        have h0 : -(V0 + 30) / 9 = 0 := exp_eq_one_imp_zero (by linarith)
        exact hu (by linarith)
      have h2 : 1 - Real.exp ((V0 + 30) / 9) ≠ 0 := by
        intro h
        have h0 : (V0 + 30) / 9 = 0 := exp_eq_one_imp_zero (by linarith)
        exact hu (by linarith)
      fun_prop (disch := assumption)
    refine hcont_fn.congr ?_
    filter_upwards [hnhds] with V hV
    have hV' : V ≠ -30 := mem_compl_singleton_iff.mp hV
    simp [alphaM, betaM, hV']

private lemma continuous_tauMRepaired : Continuous tauMRepaired := by
  unfold tauMRepaired
  refine continuous_const.div continuous_alphaM_add_betaM ?_
  intro V
  have ⟨ha, hb, _⟩ := alphaM_pos_and_betaM_pos V
  linarith

/-! ### Suite 1: Pure EIF Convexity, Rheobase Saddle-Node, Parameter Recovery & Verbatim Erratum 2 -/

/-- **Suite 1 (`Eq. 6`, `Eq. 11`, `IEq5`, `Eq. 12`, `P24`)**:
    1. Strict convexity of the pure EIF vector field `eifRHS p I` on `R`.
    2. Unique global minimum at `V = V_T` and exact rheobase `I_rh = g_L (V_T - V_L - Delta_T)`,
       yielding supercritical firing (`I > I_rh`), unique saddle-node (`I = I_rh`), and exactly
       two equilibria `V_- < V_T < V_+` (`I < I_rh`).
    3. Exact `P24` parameter-recovery bijection `(alpha, beta, gamma, delta) -> (g_L, V_L, Delta_T, V_T)`.
    4. **Verbatim Erratum 2**: `eifIonicVerbatim p V = -p.C * eifIonicRepaired p V`, reversing
       convexity into strict concavity and scaling by `-C = -0.29` at Barranca et al. Tables 1-2. -/
theorem solution_eif_convexity_rheobase_and_iv_fitting_erratum2 :
    (∀ (p : EIFParams) (I : ℝ), StrictConvexOn ℝ Set.univ (eifRHS p I)) ∧
    (∀ (p : EIFParams) (I V : ℝ),
      (I - eifRheobase p) / p.C ≤ eifRHS p I V ∧
      (V ≠ p.VT → (I - eifRheobase p) / p.C < eifRHS p I V)) ∧
    (∀ (p : EIFParams) (I : ℝ),
      (eifRheobase p < I → ∀ V, 0 < eifRHS p I V) ∧
      (I = eifRheobase p → eifRHS p I p.VT = 0 ∧ ∀ V, V ≠ p.VT → 0 < eifRHS p I V) ∧
      (I < eifRheobase p →
        ∃ Vm Vp : ℝ, Vm < p.VT ∧ p.VT < Vp ∧
          eifRHS p I Vm = 0 ∧ eifRHS p I Vp = 0 ∧
          (∀ V, eifRHS p I V = 0 → V = Vm ∨ V = Vp))) ∧
    (∀ (p : EIFParams),
      let c := eifFitCoeffs p
      (∀ V, eifFRepaired p V = c.1 + c.2.1 * V + c.2.2.1 * Real.exp (c.2.2.2 * V)) ∧
      eifRecoverParams p.C c.1 c.2.1 c.2.2.1 c.2.2.2 = (p.gL, p.VL, p.ΔT, p.VT)) ∧
    (∀ (p : EIFParams) (I : ℝ),
      (∀ V, eifIonicRepaired p V = eifNullclineCurrent p V) ∧
      (∀ V, eifIonicVerbatim p V = -p.C * eifIonicRepaired p V) ∧
      StrictConcaveOn ℝ Set.univ (fun V => (-eifIonicVerbatim p V + I) / p.C)) ∧
    (eifRheobase witnessEIFTable12 = (7395 : ℝ) / 12500 ∧
      eifIonicRepaired witnessEIFTable12 (-46) = (7395 : ℝ) / 12500 ∧
      eifIonicVerbatim witnessEIFTable12 (-46) = -(214455 : ℝ) / 1250000) := by
  have hmin : ∀ (p : EIFParams) (I V : ℝ),
      (I - eifRheobase p) / p.C ≤ eifRHS p I V ∧
      (V ≠ p.VT → (I - eifRheobase p) / p.C < eifRHS p I V) := by
    intro p I V
    set u := (V - p.VT) / p.ΔT with hu_def
    have hdiff : eifRHS p I V - (I - eifRheobase p) / p.C =
        (p.gL * p.ΔT / p.C) * (Real.exp u - (u + 1)) := by
      unfold eifRHS eifRheobase
      rw [← hu_def]
      have hV : V = p.VT + p.ΔT * u := by
        have : V - p.VT = p.ΔT * u := by rw [hu_def]; field_simp [p.hΔT.ne']
        linarith
      rw [hV]
      field_simp [p.hC.ne']
      ring
    have hcoef : 0 < p.gL * p.ΔT / p.C := by
      have := p.hC; have := p.hgL; have := p.hΔT; positivity
    constructor
    · have hexp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
      have : 0 ≤ eifRHS p I V - (I - eifRheobase p) / p.C := by
        rw [hdiff]; exact mul_nonneg hcoef.le (by linarith)
      linarith
    · intro hne
      have hu0 : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) p.hΔT.ne'
      have hexp : u + 1 < Real.exp u := Real.add_one_lt_exp hu0
      have : 0 < eifRHS p I V - (I - eifRheobase p) / p.C := by
        rw [hdiff]; exact mul_pos hcoef (by linarith)
      linarith
  refine ⟨?_, hmin, ?_, ?_, ?_, ?_⟩
  · -- 1. Strict convexity via positive second derivative
    intro p I
    refine strictConvexOn_of_deriv2_pos convex_univ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun V => (hasDerivAt_eifRHS p I V).continuousAt).continuousOn
    · intro V _
      have hd1 : deriv (eifRHS p I) = fun v => (p.gL / p.C) * (Real.exp ((v - p.VT) / p.ΔT) - 1) := by
        funext v; exact (hasDerivAt_eifRHS p I v).deriv
      change 0 < deriv (deriv (eifRHS p I)) V
      rw [hd1, (hasDerivAt_eifRHS_deriv p V).deriv]
      have := p.hC; have := p.hgL; have := p.hΔT; positivity
  · -- 3. Bifurcation trichotomy
    intro p I
    refine ⟨?_, ?_, ?_⟩
    · intro hgt V
      have hle := (hmin p I V).1
      have hpos : 0 < (I - eifRheobase p) / p.C := div_pos (by linarith) p.hC
      linarith
    · intro heq
      subst heq
      refine ⟨?_, ?_⟩
      · unfold eifRHS eifRheobase
        simp only [sub_self, zero_div, Real.exp_zero, mul_one]
        ring
      · intro V hne
        have hlt := (hmin p (eifRheobase p) V).2 hne
        simp only [sub_self, zero_div] at hlt
        exact hlt
    · intro hlt
      have hVT_neg : eifRHS p I p.VT < 0 := by
        have hv : eifRHS p I p.VT = (I - eifRheobase p) / p.C := by
          unfold eifRHS eifRheobase
          simp only [sub_self, zero_div, Real.exp_zero, mul_one]
          ring
        rw [hv]
        exact div_neg_of_neg_of_pos (by linarith) p.hC
      have hcont : Continuous (eifRHS p I) :=
        continuous_iff_continuousAt.mpr fun V => (hasDerivAt_eifRHS p I V).continuousAt
      have hanti : StrictAntiOn (eifRHS p I) (Iic p.VT) := by
        refine strictAntiOn_of_deriv_neg (convex_Iic p.VT) hcont.continuousOn ?_
        intro V hV
        rw [interior_Iic] at hV
        have hVlt : V < p.VT := mem_Iio.mp hV
        rw [(hasDerivAt_eifRHS p I V).deriv]
        have hexp : Real.exp ((V - p.VT) / p.ΔT) < 1 :=
          Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) p.hΔT)
        exact mul_neg_of_pos_of_neg (div_pos p.hgL p.hC) (by linarith)
      have hmono : StrictMonoOn (eifRHS p I) (Ici p.VT) := by
        refine strictMonoOn_of_deriv_pos (convex_Ici p.VT) hcont.continuousOn ?_
        intro V hV
        rw [interior_Ici] at hV
        have hVgt : p.VT < V := mem_Ioi.mp hV
        rw [(hasDerivAt_eifRHS p I V).deriv]
        have hexp : 1 < Real.exp ((V - p.VT) / p.ΔT) :=
          Real.one_lt_exp_iff.mpr (div_pos (by linarith) p.hΔT)
        exact mul_pos (div_pos p.hgL p.hC) (by linarith)
      set δ := (eifRheobase p - I) / p.gL + 1 with hδ_def
      set Vlo := p.VT - p.ΔT - δ with hVlo_def
      have hδ_pos : 0 < δ := by
        have : 0 < (eifRheobase p - I) / p.gL := div_pos (by linarith) p.hgL
        linarith
      have hVlo_lt : Vlo < p.VT := by linarith [p.hΔT]
      have hVlo_pos : 0 < eifRHS p I Vlo := by
        unfold eifRHS
        have hexp : 0 < p.gL * p.ΔT * Real.exp ((Vlo - p.VT) / p.ΔT) := by
          have := p.hgL; have := p.hΔT; positivity
        have h1 : p.gL * δ = eifRheobase p - I + p.gL := by
          rw [hδ_def]; field_simp [p.hgL.ne']
        have h2 : p.gL * (p.VL - Vlo) + I = p.gL * δ - eifRheobase p + I := by
          unfold eifRheobase; rw [hVlo_def]; ring
        refine div_pos ?_ p.hC
        nlinarith [p.hgL]
      set K := max 1 ((2 * (eifRheobase p - I) / (p.gL * p.ΔT)) + 1) with hK_def
      have hK_ge1 : 1 ≤ K := le_max_left _ _
      have hK_pos : 0 < K := by linarith
      set Vhi := p.VT + p.ΔT * K with hVhi_def
      have hVhi_gt : p.VT < Vhi := by nlinarith [p.hΔT]
      have hVhi_pos : 0 < eifRHS p I Vhi := by
        have harg : (Vhi - p.VT) / p.ΔT = K := by
          rw [hVhi_def]; field_simp [p.hΔT.ne']; ring
        have hdiff : eifRHS p I Vhi - (I - eifRheobase p) / p.C =
            (p.gL * p.ΔT / p.C) * (Real.exp K - (K + 1)) := by
          unfold eifRHS eifRheobase
          rw [harg, hVhi_def]
          field_simp [p.hC.ne']
          ring
        have hq : K ^ 2 / 2 ≤ Real.exp K - (K + 1) := by
          have := exp_ge_quad hK_pos.le; linarith
        have hKsq : K ≤ K ^ 2 := by nlinarith
        have hK_gt : 2 * (eifRheobase p - I) / (p.gL * p.ΔT) < K := by
          have := le_max_right (1 : ℝ) ((2 * (eifRheobase p - I) / (p.gL * p.ΔT)) + 1)
          linarith
        have hgd : 0 < p.gL * p.ΔT := mul_pos p.hgL p.hΔT
        have h1 : 2 * (eifRheobase p - I) < K * (p.gL * p.ΔT) :=
          (div_lt_iff₀ hgd).mp hK_gt
        have h2 : eifRheobase p - I < p.gL * p.ΔT * (K ^ 2 / 2) := by nlinarith
        have h3 : (eifRheobase p - I) / p.C < (p.gL * p.ΔT / p.C) * (K ^ 2 / 2) := by
          have := div_lt_div_of_pos_right h2 p.hC
          have hrhs : p.gL * p.ΔT * (K ^ 2 / 2) / p.C = (p.gL * p.ΔT / p.C) * (K ^ 2 / 2) := by ring
          linarith
        have h4 : (p.gL * p.ΔT / p.C) * (K ^ 2 / 2) ≤ (p.gL * p.ΔT / p.C) * (Real.exp K - (K + 1)) :=
          mul_le_mul_of_nonneg_left hq (by have := p.hgL; have := p.hΔT; have := p.hC; positivity)
        have hneg_eq : (I - eifRheobase p) / p.C = -((eifRheobase p - I) / p.C) := by ring
        linarith
      have hleft_mem : (0 : ℝ) ∈ Icc (eifRHS p I p.VT) (eifRHS p I Vlo) := ⟨hVT_neg.le, hVlo_pos.le⟩
      have hivt1 := intermediate_value_Icc' hVlo_lt.le hcont.continuousOn hleft_mem
      rcases hivt1 with ⟨Vm, ⟨_, hVm_le⟩, hVm_eq⟩
      have hVm_lt : Vm < p.VT := lt_of_le_of_ne hVm_le (fun h => by rw [h] at hVm_eq; linarith)
      have hright_mem : (0 : ℝ) ∈ Icc (eifRHS p I p.VT) (eifRHS p I Vhi) := ⟨hVT_neg.le, hVhi_pos.le⟩
      have hivt2 := intermediate_value_Icc hVhi_gt.le hcont.continuousOn hright_mem
      rcases hivt2 with ⟨Vp, ⟨hVp_ge, _⟩, hVp_eq⟩
      have hVp_gt : p.VT < Vp := lt_of_le_of_ne hVp_ge (fun h => by rw [← h] at hVp_eq; linarith)
      refine ⟨Vm, Vp, hVm_lt, hVp_gt, hVm_eq, hVp_eq, ?_⟩
      intro V hV
      rcases le_total V p.VT with hle | hge
      · left
        exact hanti.injOn hle hVm_le (by rw [hV, hVm_eq])
      · right
        exact hmono.injOn hge hVp_ge (by rw [hV, hVp_eq])
  · -- 4. Exact P24 regression bijection
    intro p
    dsimp only [eifFitCoeffs]
    constructor
    · intro V
      unfold eifFRepaired
      have hexp : Real.exp ((V - p.VT) / p.ΔT) =
          Real.exp (-p.VT / p.ΔT) * Real.exp ((1 / p.ΔT) * V) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [p.hΔT.ne']
        ring
      rw [hexp]
      ring
    · unfold eifRecoverParams
      have hCne : p.C ≠ 0 := p.hC.ne'
      have hgne : p.gL ≠ 0 := p.hgL.ne'
      have hΔne : p.ΔT ≠ 0 := p.hΔT.ne'
      have h1 : -p.C * (-p.gL / p.C) = p.gL := by field_simp [hCne]
      have h2 : -(p.gL * p.VL / p.C) / (-p.gL / p.C) = p.VL := by field_simp [hCne, hgne]
      have h3 : 1 / (1 / p.ΔT) = p.ΔT := by field_simp [hΔne]
      have harg : -(p.gL * p.ΔT / p.C * Real.exp (-p.VT / p.ΔT)) * (1 / p.ΔT) / (-p.gL / p.C) =
          Real.exp (-p.VT / p.ΔT) := by
        field_simp [hCne, hgne, hΔne]
      have h4 : -(1 / (1 / p.ΔT)) *
          Real.log (-(p.gL * p.ΔT / p.C * Real.exp (-p.VT / p.ΔT)) * (1 / p.ΔT) / (-p.gL / p.C)) =
          p.VT := by
        rw [harg, Real.log_exp]
        field_simp [hΔne]
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  · -- 5. Verbatim Erratum 2
    intro p I
    have hrep : ∀ V, eifIonicRepaired p V = eifNullclineCurrent p V := by
      intro V
      unfold eifIonicRepaired eifFRepaired eifNullclineCurrent
      field_simp [p.hC.ne']
      ring
    have herr : ∀ V, eifIonicVerbatim p V = -p.C * eifIonicRepaired p V := by
      intro V
      unfold eifIonicVerbatim eifFVerbatim eifIonicRepaired eifFRepaired
      field_simp [p.hC.ne']
    refine ⟨hrep, herr, ?_⟩
    have hd1 : ∀ V, HasDerivAt (fun v => (-eifIonicVerbatim p v + I) / p.C)
        (p.gL * (1 - Real.exp ((V - p.VT) / p.ΔT))) V := by
      intro V
      have hEq : (fun v => (-eifIonicVerbatim p v + I) / p.C) =
          fun v => -(p.gL * (p.VL - v + p.ΔT * Real.exp ((v - p.VT) / p.ΔT))) + I / p.C := by
        funext v
        unfold eifIonicVerbatim eifFVerbatim
        field_simp [p.hC.ne']
      rw [hEq]
      have h1 : HasDerivAt (fun v => p.VL - v) (-1) V := (hasDerivAt_id V).const_sub p.VL
      have h2 : HasDerivAt (fun v => p.ΔT * Real.exp ((v - p.VT) / p.ΔT))
          (Real.exp ((V - p.VT) / p.ΔT)) V :=
        ((hasDerivAt_exp_shift_div p.VT p.ΔT V).const_mul p.ΔT).congr_deriv (by
          field_simp [p.hΔT.ne'])
      exact ((((h1.add h2).const_mul p.gL).neg).add_const (I / p.C)).congr_deriv (by ring)
    have hd2 : ∀ V, HasDerivAt (fun v => p.gL * (1 - Real.exp ((v - p.VT) / p.ΔT)))
        (-(p.gL / p.ΔT) * Real.exp ((V - p.VT) / p.ΔT)) V := by
      intro V
      exact (((hasDerivAt_exp_shift_div p.VT p.ΔT V).const_sub 1).const_mul p.gL).congr_deriv (by
        ring)
    refine strictConcaveOn_of_deriv2_neg convex_univ
      (continuous_iff_continuousAt.mpr fun V => (hd1 V).continuousAt).continuousOn ?_
    intro V _
    have hfun : deriv (fun v => (-eifIonicVerbatim p v + I) / p.C) =
        fun v => p.gL * (1 - Real.exp ((v - p.VT) / p.ΔT)) := by
      funext v; exact (hd1 v).deriv
    change deriv (deriv (fun v => (-eifIonicVerbatim p v + I) / p.C)) V < 0
    rw [hfun, (hd2 V).deriv]
    have hpos : 0 < (p.gL / p.ΔT) * Real.exp ((V - p.VT) / p.ΔT) := by
      have := p.hgL; have := p.hΔT; positivity
    linarith
  · -- 6. Concrete Tables 1-2 numerical witness
    refine ⟨?_, ?_, ?_⟩
    · simp [eifRheobase, witnessEIFTable12]; norm_num
    · simp [eifIonicRepaired, eifFRepaired, witnessEIFTable12]; norm_num
    · simp [eifIonicVerbatim, eifFVerbatim, witnessEIFTable12]; norm_num

/-! ### Suite 2: Finite-Time Spike Blow-Up (Eqs. 9-10), `P21` Audit, AMPA Kernel & Van Rossum Metric -/

/-- **Suite 2 (`Eq. 5`, `Eqs. 9-10`, `P21`, `Equb`-`Equc`)**:
    1. Eq. (10) solves Eq. (9) identically on `(-inf, t_spike)`, is strictly increasing, and blows up
       to `+inf` at `t_spike = t_0 + (C/g_L) exp(-(V_0 - V_T)/Delta_T) > t_0`.
    2. Quantitative `P21` audit: at `V_switch = -30 mV`, the exponential-to-leak ratio equals
       `(9/100) * exp(40/9) in (7, 9)`.
    3. AMPA alpha kernel Eq. (5) is nonnegative, attains its global peak `(e tau)^{-1}` at `t = tau`,
       and has exact unit total integral `1`.
    4. Exact closed-form van Rossum squared distance integral (`Equb`-`Equc`) equals
       `1 - exp(-|t1 - t2| / t_c) in [0, 1)`, vanishing iff `t1 = t2`. -/
theorem solution_eif_analytic_blowup_ampa_and_van_rossum :
    (∀ (p : EIFParams) (t0 V0 : ℝ),
      t0 < eifBlowupTime p t0 V0 ∧
      eifBlowupSol p t0 V0 t0 = V0 ∧
      (∀ t < eifBlowupTime p t0 V0,
        0 < eifBlowupArg p t0 V0 t ∧
        HasDerivAt (eifBlowupSol p t0 V0)
          ((p.gL * p.ΔT / p.C) * Real.exp ((eifBlowupSol p t0 V0 t - p.VT) / p.ΔT)) t) ∧
      StrictMonoOn (eifBlowupSol p t0 V0) (Iio (eifBlowupTime p t0 V0)) ∧
      Tendsto (eifBlowupSol p t0 V0) (𝓝[<] (eifBlowupTime p t0 V0)) atTop) ∧
    (eifExpLeakRatio witnessEIFTable12 (-30) = ((9 : ℝ) / 100) * Real.exp ((40 : ℝ) / 9) ∧
      (7 : ℝ) < eifExpLeakRatio witnessEIFTable12 (-30) ∧
      eifExpLeakRatio witnessEIFTable12 (-30) < 9) ∧
    (∀ (τ : ℝ), 0 < τ →
      (∀ t, 0 ≤ ampaKernel τ t) ∧
      ampaKernel τ τ = (Real.exp 1 * τ)⁻¹ ∧
      (∀ t, ampaKernel τ t ≤ ampaKernel τ τ) ∧
      (∫ t in Ioi (0 : ℝ), ampaKernel τ t) = 1) ∧
    (∀ (tc t1 t2 : ℝ), 0 < tc → 0 ≤ t1 → 0 ≤ t2 →
      (1 / tc) * (∫ t in Ioi (0 : ℝ), (smearedSpike tc t1 t - smearedSpike tc t2 t) ^ 2) =
        vanRossumPairClosed tc t1 t2 ∧
      0 ≤ vanRossumPairClosed tc t1 t2 ∧
      vanRossumPairClosed tc t1 t2 < 1 ∧
      (vanRossumPairClosed tc t1 t2 = 0 ↔ t1 = t2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Exact Eq. (9)-(10) blow-up solution
    intro p t0 V0
    have hgt : t0 < eifBlowupTime p t0 V0 := by
      unfold eifBlowupTime
      have := p.hC; have := p.hgL
      have hpos : 0 < (p.C / p.gL) * Real.exp (-(V0 - p.VT) / p.ΔT) := by positivity
      linarith
    have hinit : eifBlowupSol p t0 V0 t0 = V0 := by
      unfold eifBlowupSol eifBlowupArg
      simp [sub_self, Real.log_exp]
      field_simp [p.hΔT.ne']
      ring
    have harg_pos : ∀ t < eifBlowupTime p t0 V0, 0 < eifBlowupArg p t0 V0 t := by
      intro t ht
      unfold eifBlowupArg
      unfold eifBlowupTime at ht
      have h1 : t - t0 < (p.C / p.gL) * Real.exp (-(V0 - p.VT) / p.ΔT) := by linarith
      have h2 : (p.gL / p.C) * (t - t0) < Real.exp (-(V0 - p.VT) / p.ΔT) := by
        have hpos : 0 < p.gL / p.C := div_pos p.hgL p.hC
        have hm := mul_lt_mul_of_pos_left h1 hpos
        have hcancel : (p.gL / p.C) * ((p.C / p.gL) * Real.exp (-(V0 - p.VT) / p.ΔT)) =
            Real.exp (-(V0 - p.VT) / p.ΔT) := by
          field_simp [p.hC.ne', p.hgL.ne']
        linarith
      linarith
    have hderiv : ∀ t < eifBlowupTime p t0 V0,
        HasDerivAt (eifBlowupSol p t0 V0)
          ((p.gL * p.ΔT / p.C) * Real.exp ((eifBlowupSol p t0 V0 t - p.VT) / p.ΔT)) t := by
      intro t ht
      have hpos := harg_pos t ht
      have harg_d : HasDerivAt (eifBlowupArg p t0 V0) (-(p.gL / p.C)) t := by
        unfold eifBlowupArg
        have h1 : HasDerivAt (fun s => t0 - s) (-1) t := (hasDerivAt_id t).const_sub t0
        exact ((h1.const_mul (p.gL / p.C)).const_add (Real.exp (-(V0 - p.VT) / p.ΔT))).congr_deriv
          (by ring)
      have hlog_d : HasDerivAt (fun s => Real.log (eifBlowupArg p t0 V0 s))
          (-(p.gL / p.C) / eifBlowupArg p t0 V0 t) t := harg_d.log hpos.ne'
      have hsol_d : HasDerivAt (eifBlowupSol p t0 V0)
          (-(p.ΔT * (-(p.gL / p.C) / eifBlowupArg p t0 V0 t))) t := by
        unfold eifBlowupSol
        exact (hlog_d.const_mul p.ΔT).const_sub p.VT
      have hexp : Real.exp ((eifBlowupSol p t0 V0 t - p.VT) / p.ΔT) =
          (eifBlowupArg p t0 V0 t)⁻¹ := by
        unfold eifBlowupSol
        have hsimp : (p.VT - p.ΔT * Real.log (eifBlowupArg p t0 V0 t) - p.VT) / p.ΔT =
            -Real.log (eifBlowupArg p t0 V0 t) := by
          field_simp [p.hΔT.ne']
          ring
        rw [hsimp, Real.exp_neg, Real.exp_log hpos]
      exact hsol_d.congr_deriv (by rw [hexp]; field_simp [p.hC.ne', hpos.ne'])
    refine ⟨hgt, hinit, fun t ht => ⟨harg_pos t ht, hderiv t ht⟩, ?_, ?_⟩
    · refine strictMonoOn_of_deriv_pos (convex_Iio _) ?_ ?_
      · intro t ht
        exact (hderiv t (mem_Iio.mp ht)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Iio] at ht
        rw [(hderiv t (mem_Iio.mp ht)).deriv]
        have := p.hC; have := p.hgL; have := p.hΔT; positivity
    · have harg_zero : eifBlowupArg p t0 V0 (eifBlowupTime p t0 V0) = 0 := by
        unfold eifBlowupArg eifBlowupTime
        field_simp [p.hC.ne', p.hgL.ne']
        ring
      have harg_tendsto : Tendsto (eifBlowupArg p t0 V0)
          (𝓝[<] (eifBlowupTime p t0 V0)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (eifBlowupArg p t0 V0) := by unfold eifBlowupArg; fun_prop
          rw [← harg_zero]
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact harg_pos t ht
      have hlog_bot : Tendsto (fun t => Real.log (eifBlowupArg p t0 V0 t))
          (𝓝[<] (eifBlowupTime p t0 V0)) atBot :=
        Real.tendsto_log_nhdsGT_zero.comp harg_tendsto
      have hneg_top : Tendsto (fun t => -Real.log (eifBlowupArg p t0 V0 t))
          (𝓝[<] (eifBlowupTime p t0 V0)) atTop :=
        tendsto_neg_atBot_atTop.comp hlog_bot
      have hmul_top : Tendsto (fun t => p.ΔT * (-Real.log (eifBlowupArg p t0 V0 t)))
          (𝓝[<] (eifBlowupTime p t0 V0)) atTop :=
        Tendsto.const_mul_atTop p.hΔT hneg_top
      have hadd_top : Tendsto (fun t => p.VT + p.ΔT * (-Real.log (eifBlowupArg p t0 V0 t)))
          (𝓝[<] (eifBlowupTime p t0 V0)) atTop :=
        tendsto_atTop_add_const_left _ p.VT hmul_top
      refine hadd_top.congr fun t => ?_
      unfold eifBlowupSol; ring
  · -- 2. Quantitative P21 switching ratio audit
    have hrat : eifExpLeakRatio witnessEIFTable12 (-30) =
        ((9 : ℝ) / 100) * Real.exp ((40 : ℝ) / 9) := by
      unfold eifExpLeakRatio witnessEIFTable12
      have harg : ((-30 : ℝ) - (-46)) / ((18 : ℝ) / 5) = (40 : ℝ) / 9 := by norm_num
      rw [harg]; ring
    have ⟨hlo, hhi⟩ := exp_forty_ninths_bounds
    refine ⟨hrat, ?_, ?_⟩
    · rw [hrat]; linarith
    · rw [hrat]; linarith
  · -- 3. AMPA alpha kernel Eq. (5)
    intro τ hτ
    have hnonneg : ∀ t, 0 ≤ ampaKernel τ t := by
      intro t
      unfold ampaKernel
      split_ifs with h
      · positivity
      · exact le_rfl
    have hpeak : ampaKernel τ τ = (Real.exp 1 * τ)⁻¹ := by
      unfold ampaKernel
      rw [if_pos hτ.le]
      have harg : -τ / τ = -1 := by field_simp [hτ.ne']
      rw [harg, Real.exp_neg]
      field_simp [hτ.ne', (Real.exp_pos 1).ne']
    have hmax : ∀ t, ampaKernel τ t ≤ ampaKernel τ τ := by
      intro t
      rw [hpeak]
      unfold ampaKernel
      split_ifs with h
      · have hle : t / τ ≤ Real.exp (t / τ - 1) := by
          have := Real.add_one_le_exp (t / τ - 1)
          linarith
        have h1 : (t / τ) * Real.exp (-t / τ) ≤ (Real.exp 1)⁻¹ := by
          have hexp_eq : Real.exp (t / τ - 1) = Real.exp (t / τ) * (Real.exp 1)⁻¹ := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
          rw [hexp_eq] at hle
          have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-t / τ)).le
          calc (t / τ) * Real.exp (-t / τ)
              ≤ Real.exp (t / τ) * (Real.exp 1)⁻¹ * Real.exp (-t / τ) := hmul
            _ = (Real.exp 1)⁻¹ := by
              rw [mul_right_comm, ← Real.exp_add]
              have : t / τ + -t / τ = 0 := by ring
              rw [this, Real.exp_zero, one_mul]
        calc (t / τ ^ 2) * Real.exp (-t / τ)
            = ((t / τ) * Real.exp (-t / τ)) / τ := by ring
          _ ≤ (Real.exp 1)⁻¹ / τ := div_le_div_of_nonneg_right h1 hτ.le
          _ = (Real.exp 1 * τ)⁻¹ := by rw [div_eq_mul_inv, mul_inv]
      · positivity
    have hint : (∫ t in Ioi (0 : ℝ), ampaKernel τ t) = 1 := by
      have hcongr : ∫ t in Ioi (0 : ℝ), ampaKernel τ t =
          ∫ t in Ioi (0 : ℝ), (t / τ ^ 2) * Real.exp (-t / τ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        unfold ampaKernel
        rw [if_pos (le_of_lt ht)]
      rw [hcongr]
      let g : ℝ → ℝ := fun t => -(t / τ + 1) * Real.exp (-t / τ)
      have hg_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g ((t / τ ^ 2) * Real.exp (-t / τ)) t := by
        intro t _
        have h1 : HasDerivAt (fun s => -(s / τ + 1)) (-1 / τ) t :=
          ((((hasDerivAt_id t).div_const τ).add_const (1 : ℝ)).neg).congr_deriv (by ring)
        have hl : HasDerivAt (fun s => -s / τ) (-1 / τ) t :=
          (((hasDerivAt_id t).neg).div_const τ).congr_deriv (by ring)
        have h2 : HasDerivAt (fun s => Real.exp (-s / τ)) ((-1 / τ) * Real.exp (-t / τ)) t :=
          hl.exp.congr_deriv (by ring)
        exact (h1.mul h2).congr_deriv (by field_simp [hτ.ne']; ring)
      have hlim : Tendsto g atTop (𝓝 0) := by
        have hdiv : Tendsto (fun t : ℝ => t / τ) atTop atTop :=
          Tendsto.atTop_div_const hτ tendsto_id
        have h1 : Tendsto (fun u : ℝ => u * Real.exp (-u)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h2 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
        have hsum : Tendsto (fun u : ℝ => -(u * Real.exp (-u) + Real.exp (-u))) atTop (𝓝 0) := by
          simpa using (h1.add h2).neg
        refine (hsum.comp hdiv).congr fun t => ?_
        dsimp [g]
        have harg : -t / τ = -(t / τ) := by ring
        rw [harg]; ring
      have heval := integral_Ioi_of_hasDerivAt_of_nonneg' hg_deriv
        (fun t ht => by have : 0 < t := mem_Ioi.mp ht; positivity) hlim
      rw [heval]
      simp [g]
    exact ⟨hnonneg, hpeak, hmax, hint⟩
  · -- 4. Van Rossum squared distance exact closed-form integral
    intro tc t1 t2 htc ht1 ht2
    -- Helper: antiderivative + integrability + improper integral of exp(-2*(t - a)/tc) on Ioi b
    have hExpAntideriv : ∀ a b : ℝ,
        IntegrableOn (fun t => Real.exp (-2 * (t - a) / tc)) (Ioi b) volume ∧
        ∫ t in Ioi b, Real.exp (-2 * (t - a) / tc) = (tc / 2) * Real.exp (-2 * (b - a) / tc) := by
      intro a b
      let F : ℝ → ℝ := fun t => -(tc / 2) * Real.exp (-2 * (t - a) / tc)
      have hFd : ∀ t ∈ Ici b, HasDerivAt F (Real.exp (-2 * (t - a) / tc)) t := by
        intro t _
        have hl : HasDerivAt (fun s => -2 * (s - a) / tc) (-2 / tc) t :=
          ((((hasDerivAt_id t).sub_const a).const_mul (-2 : ℝ)).div_const tc).congr_deriv (by ring)
        have he : HasDerivAt (fun s => Real.exp (-2 * (s - a) / tc))
            ((-2 / tc) * Real.exp (-2 * (t - a) / tc)) t := hl.exp.congr_deriv (by ring)
        exact (he.const_mul (-(tc / 2))).congr_deriv (by field_simp [htc.ne'])
      have hFlim : Tendsto F atTop (𝓝 0) := by
        have hlin : Tendsto (fun t : ℝ => 2 * (t - a) / tc) atTop atTop :=
          Tendsto.atTop_div_const htc (Tendsto.const_mul_atTop (by norm_num)
            (tendsto_atTop_add_const_right _ (-a) tendsto_id))
        have h0 : Tendsto (fun u : ℝ => Real.exp (-u)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
        have hm := (h0.comp hlin).const_mul (-(tc / 2))
        simp only [mul_zero] at hm
        refine hm.congr fun t => ?_
        dsimp [F]
        congr 2; ring
      have hnn : ∀ t ∈ Ioi b, 0 ≤ Real.exp (-2 * (t - a) / tc) := fun t _ => (Real.exp_pos _).le
      refine ⟨integrableOn_Ioi_deriv_of_nonneg' hFd hnn hFlim, ?_⟩
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' hFd hnn hFlim]
      dsimp [F]; ring
    have hVR_ord : ∀ u v : ℝ, 0 ≤ u → u ≤ v →
        (1 / tc) * (∫ t in Ioi (0 : ℝ), (smearedSpike tc u t - smearedSpike tc v t) ^ 2) =
          1 - Real.exp (-(v - u) / tc) := by
      intro u v hu huv
      let f : ℝ → ℝ := fun t => (smearedSpike tc u t - smearedSpike tc v t) ^ 2
      have hsplit1 : Ioi (0 : ℝ) = Ioc 0 v ∪ Ioi v := (Ioc_union_Ioi_eq_Ioi (le_trans hu huv)).symm
      have hsplit2 : Ioc (0 : ℝ) v = Ioc 0 u ∪ Ioc u v := (Ioc_union_Ioc_eq_Ioc hu huv).symm
      have hf_Ioc1 : Set.EqOn f (fun _ => (0 : ℝ)) (Ioo 0 u) := by
        intro t ht
        have h1 : ¬ u ≤ t := not_le.mpr ht.2
        have h2 : ¬ v ≤ t := not_le.mpr (lt_of_lt_of_le ht.2 huv)
        simp [f, smearedSpike, h1, h2]
      have hf_Ioc2 : Set.EqOn f (fun t => Real.exp (-2 * (t - u) / tc)) (Ioo u v) := by
        intro t ht
        have h1 : u ≤ t := le_of_lt ht.1
        have h2 : ¬ v ≤ t := not_le.mpr ht.2
        simp only [f, smearedSpike, h1, h2, ↓reduceIte, sub_zero]
        rw [sq, ← Real.exp_add]
        congr 1; ring
      have hf_Ioi : Set.EqOn f
          (fun t => (1 - Real.exp (-(v - u) / tc)) ^ 2 * Real.exp (-2 * (t - v) / tc)) (Ioi v) := by
        intro t ht
        have h1 : u ≤ t := le_trans huv (le_of_lt (mem_Ioi.mp ht))
        have h2 : v ≤ t := le_of_lt (mem_Ioi.mp ht)
        simp only [f, smearedSpike, h1, h2, ↓reduceIte]
        have hsplit_exp : Real.exp (-(t - u) / tc) =
            Real.exp (-(v - u) / tc) * Real.exp (-(t - v) / tc) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit_exp]
        have hfac : Real.exp (-(v - u) / tc) * Real.exp (-(t - v) / tc) - Real.exp (-(t - v) / tc) =
            -(1 - Real.exp (-(v - u) / tc)) * Real.exp (-(t - v) / tc) := by ring
        rw [hfac, mul_pow, neg_sq, sq (Real.exp _), ← Real.exp_add]
        congr 2; ring
      have hint_Ioc1 : IntegrableOn f (Ioc 0 u) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        exact (integrableOn_zero).congr_fun hf_Ioc1.symm measurableSet_Ioo
      have hint_Ioc2 : IntegrableOn f (Ioc u v) volume := by
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        have hc : Continuous (fun t => Real.exp (-2 * (t - u) / tc)) := by fun_prop
        exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
          hf_Ioc2.symm measurableSet_Ioo
      have hint_exp_Ioi : IntegrableOn (fun t => Real.exp (-2 * (t - v) / tc)) (Ioi v) volume :=
        (hExpAntideriv v v).1
      have hint_Ioi : IntegrableOn f (Ioi v) volume :=
        IntegrableOn.congr_fun
          (hint_exp_Ioi.const_mul ((1 - Real.exp (-(v - u) / tc)) ^ 2))
          hf_Ioi.symm measurableSet_Ioi
      have hint_Iocv : IntegrableOn f (Ioc 0 v) volume := by
        rw [hsplit2]; exact hint_Ioc1.union hint_Ioc2
      have hI1 : ∫ t in Ioc 0 u, f t = 0 := by
        rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hf_Ioc1]
        simp
      have hI2 : ∫ t in Ioc u v, f t = (tc / 2) * (1 - Real.exp (-2 * (v - u) / tc)) := by
        rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hf_Ioc2,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le huv]
        let F : ℝ → ℝ := fun t => -(tc / 2) * Real.exp (-2 * (t - u) / tc)
        have hFd : ∀ t ∈ uIcc u v, HasDerivAt F (Real.exp (-2 * (t - u) / tc)) t := by
          intro t _
          have hl : HasDerivAt (fun s => -2 * (s - u) / tc) (-2 / tc) t :=
            ((((hasDerivAt_id t).sub_const u).const_mul (-2 : ℝ)).div_const tc).congr_deriv (by ring)
          have he : HasDerivAt (fun s => Real.exp (-2 * (s - u) / tc))
              ((-2 / tc) * Real.exp (-2 * (t - u) / tc)) t := hl.exp.congr_deriv (by ring)
          exact (he.const_mul (-(tc / 2))).congr_deriv (by field_simp [htc.ne'])
        have hcont : Continuous (fun t => Real.exp (-2 * (t - u) / tc)) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hcont.intervalIntegrable u v)]
        simp [F]; ring
      have hI3 : ∫ t in Ioi v, f t = (tc / 2) * (1 - Real.exp (-(v - u) / tc)) ^ 2 := by
        rw [setIntegral_congr_fun measurableSet_Ioi hf_Ioi, integral_const_mul, (hExpAntideriv v v).2]
        simp; ring
      have htot : ∫ t in Ioi (0 : ℝ), f t =
          (∫ t in Ioc 0 u, f t) + (∫ t in Ioc u v, f t) + (∫ t in Ioi v, f t) := by
        rw [hsplit1, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_Iocv hint_Ioi,
          hsplit2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_Ioc1 hint_Ioc2]
      rw [show (∫ t in Ioi (0 : ℝ), (smearedSpike tc u t - smearedSpike tc v t) ^ 2) =
          ∫ t in Ioi (0 : ℝ), f t from rfl, htot, hI1, hI2, hI3]
      have hsq : Real.exp (-2 * (v - u) / tc) = (Real.exp (-(v - u) / tc)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hsq]
      field_simp [htc.ne']
      ring
    have hclosed : (1 / tc) * (∫ t in Ioi (0 : ℝ), (smearedSpike tc t1 t - smearedSpike tc t2 t) ^ 2) =
        vanRossumPairClosed tc t1 t2 := by
      unfold vanRossumPairClosed
      rcases le_total t1 t2 with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        simpa [neg_sub] using hVR_ord t1 t2 ht1 hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        have hsym : ∀ t, (smearedSpike tc t1 t - smearedSpike tc t2 t) ^ 2 =
            (smearedSpike tc t2 t - smearedSpike tc t1 t) ^ 2 := fun t => by ring
        simp_rw [hsym]
        exact hVR_ord t2 t1 ht2 hle
    refine ⟨hclosed, ?_, ?_, ?_⟩
    · unfold vanRossumPairClosed
      have hle : Real.exp (-|t1 - t2| / tc) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) htc.le)
      linarith
    · unfold vanRossumPairClosed
      linarith [Real.exp_pos (-|t1 - t2| / tc)]
    · unfold vanRossumPairClosed
      constructor
      · intro h0
        have ha0 : -|t1 - t2| / tc = 0 := exp_eq_one_imp_zero (by linarith)
        have habs : |t1 - t2| = 0 := by
          have : -|t1 - t2| = 0 := (div_eq_zero_iff.mp ha0).resolve_right htc.ne'
          linarith
        exact sub_eq_zero.mp (abs_eq_zero.mp habs)
      · intro heq; subst heq; simp

/-! ### Suite 3: Adaptive EIF (`aEIF`, `P14`, `P28`) Nullclines, Bifurcations & Type I/II Trichotomy -/

/-- **Suite 3 (`P14`, `P28`, Fig. 2)**:
    1. Strict convexity of the `aEIF` V-nullcline and strict concavity of `aeifEqCurrent` with
       unique maximum `I_SN` at `V_SN = V_T + Delta_T ln(1 + a / g_L) > V_T`.
    2. Exact 2x2 Jacobian trace/determinant identities and zero loci (`det = 0 <=> V = V_SN`,
       `tr = 0 <=> V = V_H`).
    3. Exact Bogdanov-Takens (`a * tau_w = C`) & Type I (`a * tau_w < C`) vs Type II
       (`a * tau_w > C`) excitability trichotomy.
    4. Barranca et al. (`P28`) fitted `aEIF` witness is strictly Type II (`0.36 > 0.29`). -/
theorem solution_aeif_nullclines_bifurcations_and_type_classification :
    (∀ (p : AEIFParams) (I : ℝ),
      StrictConvexOn ℝ Set.univ (aeifVNullcline p I) ∧
      StrictConcaveOn ℝ Set.univ (aeifEqCurrent p) ∧
      p.eif.VT < aeifVSN p ∧
      aeifEqCurrent p (aeifVSN p) = aeifISN p ∧
      (∀ V, aeifEqCurrent p V ≤ aeifISN p) ∧
      (∀ V, V ≠ aeifVSN p → aeifEqCurrent p V < aeifISN p) ∧
      (p.eif.VL < p.eif.VT → eifRheobase p.eif < aeifISN p)) ∧
    (∀ (p : AEIFParams) (V : ℝ),
      aeifTrace p V = (p.eif.gL / p.eif.C) * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1) - 1 / p.τw ∧
      aeifDet p V = (1 / (p.eif.C * p.τw)) *
        (p.eif.gL + p.a - p.eif.gL * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) ∧
      (aeifDet p V = 0 ↔ V = aeifVSN p) ∧
      (aeifTrace p V = 0 ↔ V = aeifVH p)) ∧
    (∀ (p : AEIFParams),
      aeifTrace p (aeifVSN p) = (p.a * p.τw - p.eif.C) / (p.eif.C * p.τw) ∧
      aeifDet p (aeifVH p) = (p.a * p.τw - p.eif.C) / (p.eif.C * p.τw ^ 2) ∧
      (p.a * p.τw < p.eif.C ↔ aeifVSN p < aeifVH p) ∧
      (p.a * p.τw = p.eif.C ↔ aeifVSN p = aeifVH p) ∧
      (p.eif.C < p.a * p.τw ↔ aeifVH p < aeifVSN p) ∧
      (p.eif.C < p.a * p.τw →
        aeifTrace p (aeifVH p) = 0 ∧ 0 < aeifDet p (aeifVH p) ∧
        (aeifTrace p (aeifVH p)) ^ 2 - 4 * aeifDet p (aeifVH p) < 0 ∧
        aeifIH p < aeifISN p)) ∧
    (witnessAEIFP28.eif.C < witnessAEIFP28.a * witnessAEIFP28.τw ∧
      aeifVH witnessAEIFP28 < aeifVSN witnessAEIFP28 ∧
      aeifIH witnessAEIFP28 < aeifISN witnessAEIFP28 ∧
      0 < aeifDet witnessAEIFP28 (aeifVH witnessAEIFP28)) := by
  have htr : ∀ (p : AEIFParams) (V : ℝ),
      aeifTrace p V = (p.eif.gL / p.eif.C) * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1) - 1 / p.τw := by
    intro p V
    simp [aeifTrace, aeifJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    ring
  have hdet : ∀ (p : AEIFParams) (V : ℝ),
      aeifDet p V = (1 / (p.eif.C * p.τw)) *
        (p.eif.gL + p.a - p.eif.gL * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) := by
    intro p V
    rw [aeifDet, Matrix.det_fin_two]
    simp only [aeifJac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set E := Real.exp ((V - p.eif.VT) / p.eif.ΔT)
    field_simp [p.eif.hC.ne', p.hτw.ne']
    ring
  have hexp_SN : ∀ (p : AEIFParams),
      Real.exp ((aeifVSN p - p.eif.VT) / p.eif.ΔT) = 1 + p.a / p.eif.gL := by
    intro p
    unfold aeifVSN
    have hpos : 0 < 1 + p.a / p.eif.gL := by
      have := p.ha; have := p.eif.hgL; positivity
    have harg : (p.eif.VT + p.eif.ΔT * Real.log (1 + p.a / p.eif.gL) - p.eif.VT) / p.eif.ΔT =
        Real.log (1 + p.a / p.eif.gL) := by
      field_simp [p.eif.hΔT.ne']; ring
    rw [harg, Real.exp_log hpos]
  have hexp_H : ∀ (p : AEIFParams),
      Real.exp ((aeifVH p - p.eif.VT) / p.eif.ΔT) = 1 + p.eif.C / (p.eif.gL * p.τw) := by
    intro p
    unfold aeifVH
    have hpos : 0 < 1 + p.eif.C / (p.eif.gL * p.τw) := by
      have := p.eif.hC; have := p.eif.hgL; have := p.hτw; positivity
    have harg : (p.eif.VT + p.eif.ΔT * Real.log (1 + p.eif.C / (p.eif.gL * p.τw)) - p.eif.VT) / p.eif.ΔT =
        Real.log (1 + p.eif.C / (p.eif.gL * p.τw)) := by
      field_simp [p.eif.hΔT.ne']; ring
    rw [harg, Real.exp_log hpos]
  have hIeq_max : ∀ (p : AEIFParams) (V : ℝ),
      aeifEqCurrent p V ≤ aeifISN p ∧ (V ≠ aeifVSN p → aeifEqCurrent p V < aeifISN p) := by
    intro p V
    set u := (V - aeifVSN p) / p.eif.ΔT with hu_def
    have hexp_shift : p.eif.gL * Real.exp ((V - p.eif.VT) / p.eif.ΔT) =
        (p.eif.gL + p.a) * Real.exp u := by
      have harg : (V - p.eif.VT) / p.eif.ΔT = (aeifVSN p - p.eif.VT) / p.eif.ΔT + u := by
        rw [hu_def]; ring
      rw [harg, Real.exp_add, hexp_SN p]
      field_simp [p.eif.hgL.ne']
    have hdiff : aeifISN p - aeifEqCurrent p V =
        (p.eif.gL + p.a) * p.eif.ΔT * (Real.exp u - (u + 1)) := by
      unfold aeifISN aeifEqCurrent
      have hm : p.eif.gL * p.eif.ΔT * Real.exp ((V - p.eif.VT) / p.eif.ΔT) =
          (p.eif.gL + p.a) * p.eif.ΔT * Real.exp u := by
        calc p.eif.gL * p.eif.ΔT * Real.exp ((V - p.eif.VT) / p.eif.ΔT)
            = p.eif.ΔT * (p.eif.gL * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) := by ring
          _ = p.eif.ΔT * ((p.eif.gL + p.a) * Real.exp u) := by rw [hexp_shift]
          _ = (p.eif.gL + p.a) * p.eif.ΔT * Real.exp u := by ring
      rw [hm]
      have hV : V = aeifVSN p + p.eif.ΔT * u := by
        have : V - aeifVSN p = p.eif.ΔT * u := by rw [hu_def]; field_simp [p.eif.hΔT.ne']
        linarith
      rw [hV]; ring
    have hcoef : 0 < (p.eif.gL + p.a) * p.eif.ΔT := by
      have := p.eif.hgL; have := p.ha; have := p.eif.hΔT; positivity
    constructor
    · have := Real.add_one_le_exp u
      nlinarith
    · intro hne
      have hu0 : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) p.eif.hΔT.ne'
      have := Real.add_one_lt_exp hu0
      nlinarith
  have htr_SN : ∀ p : AEIFParams,
      aeifTrace p (aeifVSN p) = (p.a * p.τw - p.eif.C) / (p.eif.C * p.τw) := by
    intro p
    rw [htr p (aeifVSN p), hexp_SN p]
    field_simp [p.eif.hC.ne', p.eif.hgL.ne', p.hτw.ne']
    ring
  have hdet_H : ∀ p : AEIFParams,
      aeifDet p (aeifVH p) = (p.a * p.τw - p.eif.C) / (p.eif.C * p.τw ^ 2) := by
    intro p
    rw [hdet p (aeifVH p), hexp_H p]
    field_simp [p.eif.hC.ne', p.eif.hgL.ne', p.hτw.ne']
    ring
  have hord_iff : ∀ p : AEIFParams,
      (p.a * p.τw < p.eif.C ↔ aeifVSN p < aeifVH p) ∧
      (p.a * p.τw = p.eif.C ↔ aeifVSN p = aeifVH p) ∧
      (p.eif.C < p.a * p.τw ↔ aeifVH p < aeifVSN p) := by
    intro p
    have hp1 : 0 < 1 + p.a / p.eif.gL := by have := p.ha; have := p.eif.hgL; positivity
    have hp2 : 0 < 1 + p.eif.C / (p.eif.gL * p.τw) := by
      have := p.eif.hC; have := p.eif.hgL; have := p.hτw; positivity
    have hlog_lt : ∀ x y : ℝ, 0 < x → 0 < y →
        (p.eif.VT + p.eif.ΔT * Real.log x < p.eif.VT + p.eif.ΔT * Real.log y ↔ x < y) := by
      intro x y hx hy
      constructor
      · intro h
        have h1 : Real.log x < Real.log y := by nlinarith [p.eif.hΔT]
        exact (Real.log_lt_log_iff hx hy).mp h1
      · intro h
        have h1 : Real.log x < Real.log y := (Real.log_lt_log_iff hx hy).mpr h
        nlinarith [p.eif.hΔT]
    have hfrac_lt : p.a / p.eif.gL < p.eif.C / (p.eif.gL * p.τw) ↔ p.a * p.τw < p.eif.C := by
      rw [div_lt_div_iff₀ p.eif.hgL (mul_pos p.eif.hgL p.hτw)]
      constructor <;> intro h <;> nlinarith [p.eif.hgL]
    have hfrac_gt : p.eif.C / (p.eif.gL * p.τw) < p.a / p.eif.gL ↔ p.eif.C < p.a * p.τw := by
      rw [div_lt_div_iff₀ (mul_pos p.eif.hgL p.hτw) p.eif.hgL]
      constructor <;> intro h <;> nlinarith [p.eif.hgL]
    refine ⟨?_, ?_, ?_⟩
    · unfold aeifVSN aeifVH
      rw [hlog_lt _ _ hp1 hp2]
      constructor <;> intro h
      · linarith [hfrac_lt.mpr h]
      · exact hfrac_lt.mp (by linarith)
    · unfold aeifVSN aeifVH
      constructor
      · intro heq
        have hrat : p.a / p.eif.gL = p.eif.C / (p.eif.gL * p.τw) := by
          field_simp [p.eif.hgL.ne', p.hτw.ne']; linarith
        rw [hrat]
      · intro heq
        have h1 : Real.log (1 + p.a / p.eif.gL) = Real.log (1 + p.eif.C / (p.eif.gL * p.τw)) := by
          have : p.eif.ΔT * Real.log (1 + p.a / p.eif.gL) =
              p.eif.ΔT * Real.log (1 + p.eif.C / (p.eif.gL * p.τw)) := by linarith
          exact mul_left_cancel₀ p.eif.hΔT.ne' this
        have h2 := (Real.log_injOn_pos hp1 hp2) h1
        have h3 : p.a / p.eif.gL = p.eif.C / (p.eif.gL * p.τw) := by linarith
        have h4 := (div_eq_div_iff p.eif.hgL.ne' (mul_pos p.eif.hgL p.hτw).ne').mp h3
        nlinarith [p.eif.hgL]
    · unfold aeifVSN aeifVH
      rw [hlog_lt _ _ hp2 hp1]
      constructor <;> intro h
      · linarith [hfrac_gt.mpr h]
      · exact hfrac_gt.mp (by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Nullcline convexity, EqCurrent concavity, V_SN, I_SN
    intro p I
    have hV_conv : StrictConvexOn ℝ Set.univ (aeifVNullcline p I) := by
      have h1 : ∀ V, HasDerivAt (aeifVNullcline p I)
          (p.eif.gL * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1)) V := by
        intro V
        have h := (hasDerivAt_eifRHS p.eif I V).const_mul p.eif.C
        have heq : (fun v => p.eif.C * eifRHS p.eif I v) = aeifVNullcline p I := by
          funext v; unfold eifRHS aeifVNullcline; field_simp [p.eif.hC.ne']
        rw [heq] at h
        exact h.congr_deriv (by field_simp [p.eif.hC.ne'])
      have h2 : ∀ V, HasDerivAt (fun v => p.eif.gL * (Real.exp ((v - p.eif.VT) / p.eif.ΔT) - 1))
          ((p.eif.gL / p.eif.ΔT) * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) V := by
        intro V
        exact (((hasDerivAt_exp_shift_div p.eif.VT p.eif.ΔT V).sub_const 1).const_mul
          p.eif.gL).congr_deriv (by ring)
      refine strictConvexOn_of_deriv2_pos convex_univ
        (continuous_iff_continuousAt.mpr fun V => (h1 V).continuousAt).continuousOn ?_
      intro V _
      have hf : deriv (aeifVNullcline p I) =
          fun v => p.eif.gL * (Real.exp ((v - p.eif.VT) / p.eif.ΔT) - 1) := by
        funext v; exact (h1 v).deriv
      change 0 < deriv (deriv (aeifVNullcline p I)) V
      rw [hf, (h2 V).deriv]
      have := p.eif.hgL; have := p.eif.hΔT; positivity
    have hI_conc : StrictConcaveOn ℝ Set.univ (aeifEqCurrent p) := by
      have h1 : ∀ V, HasDerivAt (aeifEqCurrent p)
          (p.eif.gL + p.a - p.eif.gL * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) V := by
        intro V
        have ha : HasDerivAt (fun v => (p.eif.gL + p.a) * (v - p.eif.VL)) (p.eif.gL + p.a) V :=
          (((hasDerivAt_id V).sub_const p.eif.VL).const_mul (p.eif.gL + p.a)).congr_deriv (by ring)
        have hb : HasDerivAt (fun v => p.eif.gL * p.eif.ΔT * Real.exp ((v - p.eif.VT) / p.eif.ΔT))
            (p.eif.gL * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) V :=
          ((hasDerivAt_exp_shift_div p.eif.VT p.eif.ΔT V).const_mul
            (p.eif.gL * p.eif.ΔT)).congr_deriv (by field_simp [p.eif.hΔT.ne'])
        exact ha.sub hb
      have h2 : ∀ V, HasDerivAt (fun v => p.eif.gL + p.a - p.eif.gL * Real.exp ((v - p.eif.VT) / p.eif.ΔT))
          (-(p.eif.gL / p.eif.ΔT) * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) V := by
        intro V
        exact (((hasDerivAt_exp_shift_div p.eif.VT p.eif.ΔT V).const_mul p.eif.gL).const_sub
          (p.eif.gL + p.a)).congr_deriv (by ring)
      refine strictConcaveOn_of_deriv2_neg convex_univ
        (continuous_iff_continuousAt.mpr fun V => (h1 V).continuousAt).continuousOn ?_
      intro V _
      have hf : deriv (aeifEqCurrent p) =
          fun v => p.eif.gL + p.a - p.eif.gL * Real.exp ((v - p.eif.VT) / p.eif.ΔT) := by
        funext v; exact (h1 v).deriv
      change deriv (deriv (aeifEqCurrent p)) V < 0
      rw [hf, (h2 V).deriv]
      have hpos : 0 < (p.eif.gL / p.eif.ΔT) * Real.exp ((V - p.eif.VT) / p.eif.ΔT) := by
        have := p.eif.hgL; have := p.eif.hΔT; positivity
      linarith
    have hVSN_gt : p.eif.VT < aeifVSN p := by
      unfold aeifVSN
      have hlog : 0 < Real.log (1 + p.a / p.eif.gL) :=
        Real.log_pos (by linarith [div_pos p.ha p.eif.hgL])
      nlinarith [p.eif.hΔT]
    have hIeq_SN : aeifEqCurrent p (aeifVSN p) = aeifISN p := by
      unfold aeifEqCurrent aeifISN
      rw [mul_assoc, hexp_SN p]
      field_simp [p.eif.hgL.ne']
    refine ⟨hV_conv, hI_conc, hVSN_gt, hIeq_SN, fun V => (hIeq_max p V).1,
      fun V hne => (hIeq_max p V).2 hne, ?_⟩
    intro hVL
    have h1 : aeifEqCurrent p p.eif.VT < aeifISN p := (hIeq_max p p.eif.VT).2 hVSN_gt.ne
    have h2 : aeifEqCurrent p p.eif.VT = eifRheobase p.eif + p.a * (p.eif.VT - p.eif.VL) := by
      unfold aeifEqCurrent eifRheobase
      simp only [sub_self, zero_div, Real.exp_zero, mul_one]; ring
    have h3 : 0 < p.a * (p.eif.VT - p.eif.VL) := mul_pos p.ha (by linarith)
    linarith
  · -- 2. Jacobian trace, determinant, and zero loci
    intro p V
    refine ⟨htr p V, hdet p V, ?_, ?_⟩
    · rw [hdet p V]
      have hpos : (1 : ℝ) / (p.eif.C * p.τw) ≠ 0 := by
        have := p.eif.hC; have := p.hτw; positivity
      rw [mul_eq_zero, or_iff_right hpos]
      constructor
      · intro h
        have hex : Real.exp ((V - p.eif.VT) / p.eif.ΔT) = 1 + p.a / p.eif.gL := by
          have : p.eif.gL * Real.exp ((V - p.eif.VT) / p.eif.ΔT) = p.eif.gL + p.a := by linarith
          field_simp [p.eif.hgL.ne']; linarith
        have hl := congrArg Real.log hex
        rw [Real.log_exp] at hl
        unfold aeifVSN
        have : V - p.eif.VT = p.eif.ΔT * Real.log (1 + p.a / p.eif.gL) := by
          rw [← hl]; field_simp [p.eif.hΔT.ne']
        linarith
      · intro h; subst h
        rw [hexp_SN p]; field_simp [p.eif.hgL.ne']; ring
    · rw [htr p V]
      constructor
      · intro h
        have hex : Real.exp ((V - p.eif.VT) / p.eif.ΔT) = 1 + p.eif.C / (p.eif.gL * p.τw) := by
          have h1 : (p.eif.gL / p.eif.C) * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1) = 1 / p.τw := by
            linarith
          have h2 : Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1 = p.eif.C / (p.eif.gL * p.τw) := by
            field_simp [p.eif.hC.ne', p.eif.hgL.ne', p.hτw.ne'] at h1 ⊢
            linarith
          linarith
        have hl := congrArg Real.log hex
        rw [Real.log_exp] at hl
        unfold aeifVH
        have : V - p.eif.VT = p.eif.ΔT * Real.log (1 + p.eif.C / (p.eif.gL * p.τw)) := by
          rw [← hl]; field_simp [p.eif.hΔT.ne']
        linarith
      · intro h; subst h
        rw [hexp_H p]; field_simp [p.eif.hC.ne', p.eif.hgL.ne', p.hτw.ne']; ring
  · -- 3. Bogdanov-Takens & Type I / Type II excitability trichotomy
    intro p
    refine ⟨htr_SN p, hdet_H p, (hord_iff p).1, (hord_iff p).2.1, (hord_iff p).2.2, ?_⟩
    intro htype2
    have htr0 : aeifTrace p (aeifVH p) = 0 := by
      rw [htr p (aeifVH p), hexp_H p]
      field_simp [p.eif.hC.ne', p.eif.hgL.ne', p.hτw.ne']; ring
    have hdetpos : 0 < aeifDet p (aeifVH p) := by
      rw [hdet_H p]
      exact div_pos (by linarith) (mul_pos p.eif.hC (sq_pos_of_pos p.hτw))
    have hVH_lt : aeifVH p < aeifVSN p := (hord_iff p).2.2.mp htype2
    have hIH_lt : aeifIH p < aeifISN p := (hIeq_max p (aeifVH p)).2 hVH_lt.ne
    exact ⟨htr0, hdetpos, by rw [htr0]; linarith, hIH_lt⟩
  · -- 4. Barranca et al. P28 aEIF Type II witness
    have hgt : witnessAEIFP28.eif.C < witnessAEIFP28.a * witnessAEIFP28.τw := by
      simp [witnessAEIFP28, witnessEIFTable12]; norm_num
    have hVH_lt : aeifVH witnessAEIFP28 < aeifVSN witnessAEIFP28 := (hord_iff witnessAEIFP28).2.2.mp hgt
    have hIH_lt : aeifIH witnessAEIFP28 < aeifISN witnessAEIFP28 :=
      (hIeq_max witnessAEIFP28 (aeifVH witnessAEIFP28)).2 hVH_lt.ne
    have hdet_pos : 0 < aeifDet witnessAEIFP28 (aeifVH witnessAEIFP28) := by
      rw [hdet_H witnessAEIFP28]
      exact div_pos (by linarith) (mul_pos witnessAEIFP28.eif.hC (sq_pos_of_pos witnessAEIFP28.hτw))
    exact ⟨hgt, hVH_lt, hIH_lt, hdet_pos⟩

/-! ### Suite 4: Muscarinic `I_M` Kinetics (Eqs. 2-3), Exact Boltzmann Sigmoid & Verbatim Erratum 1 -/

/-- **Suite 4 (`Eqs. 3a-3e`, `Equ4`-`Equ8`, `P9`)**:
    1. Strict positivity of `alpha_n, beta_n` and exact Boltzmann reduction `n_inf(V) = 1/(1 + exp(-(V+30)/9))`.
    2. Symmetry about `V = -30 mV` and strict global maximum `tau_n^rep(-30) = 5000/3 ms`.
    3. **Verbatim Erratum 1 (`Eq. 3a` vs `Eq. 3e`)**: verbatim `tau_n^err = (1/3)/(alpha_n + beta_n)`
       equals `(1/9) * tau_n^rep` and produces `9x` the rate in Eq. (3a) for every `V` and every `n != n_inf(V)`. -/
theorem solution_muscarinic_kinetics_and_erratum1 :
    (∀ V : ℝ,
      0 < alphaM V ∧ 0 < betaM V ∧
      alphaM V / (alphaM V + betaM V) = nInfM V ∧
      0 < nInfM V ∧ nInfM V < 1 ∧
      HasDerivAt nInfM ((1 / 9 : ℝ) * nInfM V * (1 - nInfM V)) V) ∧
    StrictMono nInfM ∧
    nInfM (-30) = (1 : ℝ) / 2 ∧
    (∀ u : ℝ, tauMRepaired (-30 - u) = tauMRepaired (-30 + u)) ∧
    tauMRepaired (-30) = (5000 : ℝ) / 3 ∧
    (∀ V : ℝ, V ≠ -30 → 0 < tauMRepaired V ∧ tauMRepaired V < (5000 : ℝ) / 3) ∧
    (∀ V n : ℝ,
      dnDtDirect V n = dnDtRepaired V n ∧
      tauMVerbatim V = ((1 : ℝ) / 9) * tauMRepaired V ∧
      dnDtVerbatim V n = 9 * dnDtDirect V n ∧
      (n ≠ nInfM V → dnDtVerbatim V n ≠ dnDtDirect V n)) ∧
    tauMVerbatim (-30) = (5000 : ℝ) / 27 := by
  have hboltz : ∀ V : ℝ, alphaM V / (alphaM V + betaM V) = nInfM V := by
    intro V
    have ⟨_, hb, hrat⟩ := alphaM_pos_and_betaM_pos V
    rw [hrat]
    unfold nInfM
    have hpos1 : 0 < Real.exp ((V + 30) / 9) + 1 := by positivity
    have hpos2 : 0 < 1 + Real.exp (-(V + 30) / 9) := by positivity
    have hneg : Real.exp (-(V + 30) / 9) = (Real.exp ((V + 30) / 9))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg]
    set E := Real.exp ((V + 30) / 9)
    have hEne : E ≠ 0 := (Real.exp_pos _).ne'
    have h1 : E + 1 ≠ 0 := hpos1.ne'
    have h2 : 1 + E⁻¹ ≠ 0 := by rw [← hneg]; exact hpos2.ne'
    field_simp [hb.ne', hEne, h1, h2]
  have hsymm : ∀ u : ℝ, tauMRepaired (-30 - u) = tauMRepaired (-30 + u) := by
    intro u
    unfold tauMRepaired
    by_cases hu : u = 0
    · subst hu; simp
    · have h1 : -30 - u ≠ -30 := fun h => hu (by linarith)
      have h2 : -30 + u ≠ -30 := fun h => hu (by linarith)
      simp only [alphaM, betaM, h1, h2, ↓reduceIte]
      have ha1 : -30 - u + 30 = -u := by ring
      have ha2 : -30 + u + 30 = u := by ring
      rw [ha1, ha2]
      have harg1 : -(-u) / 9 = u / 9 := by ring
      have harg2 : (-u) / 9 = -u / 9 := by ring
      rw [harg1, harg2]
      congr 1; ring
  have hmax : ∀ V : ℝ, V ≠ -30 → 0 < tauMRepaired V ∧ tauMRepaired V < (5000 : ℝ) / 3 := by
    intro V hV
    refine ⟨tauMRepaired_pos V, ?_⟩
    suffices hsum : (18 : ℝ) / 10000 < alphaM V + betaM V by
      unfold tauMRepaired
      have hpos : (0 : ℝ) < alphaM V + betaM V := by linarith
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      linarith
    have hpos_case : ∀ x : ℝ, 0 < x → (18 : ℝ) / 10000 < alphaM (-30 + 9 * x) + betaM (-30 + 9 * x) := by
      intro x hx
      have hne : -30 + 9 * x ≠ -30 := by linarith
      simp only [alphaM, betaM, hne, ↓reduceIte]
      have ha : -30 + 9 * x + 30 = 9 * x := by ring
      rw [ha]
      have h1 : -(9 * x) / 9 = -x := by ring
      have h2 : 9 * x / 9 = x := by ring
      rw [h1, h2]
      have hexp_gt : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
      have hexp_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hd1 : 0 < 1 - Real.exp (-x) := by linarith
      have hd2 : 0 < Real.exp x - 1 := by linarith
      have hrewrite : ((1 : ℝ) / 10000 * (9 * x)) / (1 - Real.exp (-x)) +
          (-(1 : ℝ) / 10000 * (9 * x)) / (1 - Real.exp x) =
          ((9 : ℝ) / 10000) * (x * (Real.exp x + 1) / (Real.exp x - 1)) := by
        have hmul : Real.exp x * (1 - Real.exp (-x)) = Real.exp x - 1 := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have h1m : 1 - Real.exp x ≠ 0 := by linarith
        field_simp [hd1.ne', hd2.ne', h1m]
        nlinarith [hmul]
      rw [hrewrite]
      have hineq := exp_sub_one_ge_gt hx
      have hgt2 : 2 < x * (Real.exp x + 1) / (Real.exp x - 1) := by
        rw [lt_div_iff₀ hd2]; linarith
      linarith
    rcases lt_or_gt_of_ne hV with hlt | hgt
    · set x := -(V + 30) / 9 with hx_def
      have hx : 0 < x := by rw [hx_def]; linarith
      have hVeq : V = -30 - 9 * x := by rw [hx_def]; ring
      have hsym_sum : alphaM (-30 - 9 * x) + betaM (-30 - 9 * x) =
          alphaM (-30 + 9 * x) + betaM (-30 + 9 * x) := by
        have h := hsymm (9 * x)
        unfold tauMRepaired at h
        have ⟨ha1, hb1, _⟩ := alphaM_pos_and_betaM_pos (-30 - 9 * x)
        have ⟨ha2, hb2, _⟩ := alphaM_pos_and_betaM_pos (-30 + 9 * x)
        have h3 := (div_eq_div_iff (by linarith) (by linarith)).mp h
        linarith
      rw [hVeq, hsym_sum]
      exact hpos_case x hx
    · set x := (V + 30) / 9 with hx_def
      have hx : 0 < x := by rw [hx_def]; linarith
      have hVeq : V = -30 + 9 * x := by rw [hx_def]; ring
      rw [hVeq]
      exact hpos_case x hx
  refine ⟨?_, ?_, ?_, hsymm, ?_, hmax, ?_, ?_⟩
  · intro V
    have ⟨ha, hb, _⟩ := alphaM_pos_and_betaM_pos V
    have ⟨hlo, hhi⟩ := nInfM_bounds V
    exact ⟨ha, hb, hboltz V, hlo, hhi, hasDerivAt_nInfM V⟩
  · refine strictMono_of_deriv_pos fun V => ?_
    rw [(hasDerivAt_nInfM V).deriv]
    have ⟨hlo, hhi⟩ := nInfM_bounds V
    have : 0 < 1 - nInfM V := by linarith
    positivity
  · simp [nInfM]; norm_num
  · simp [tauMRepaired, alphaM, betaM]; norm_num
  · intro V n
    have ⟨ha, hb, _⟩ := alphaM_pos_and_betaM_pos V
    have hab : alphaM V + betaM V ≠ 0 := by linarith
    have h1 : dnDtDirect V n = dnDtRepaired V n := by
      unfold dnDtDirect dnDtRepaired tauMRepaired
      rw [← hboltz V]
      field_simp [hab]
      ring
    have h2 : tauMVerbatim V = ((1 : ℝ) / 9) * tauMRepaired V := by
      unfold tauMVerbatim tauMRepaired
      field_simp [hab]; ring
    have h3 : dnDtVerbatim V n = 9 * dnDtDirect V n := by
      rw [h1]
      unfold dnDtVerbatim dnDtRepaired
      rw [h2]
      have htne : tauMRepaired V ≠ 0 := (tauMRepaired_pos V).ne'
      field_simp [htne]
    refine ⟨h1, h2, h3, ?_⟩
    intro hne heq
    rw [h3] at heq
    have hzero : dnDtDirect V n = 0 := by linarith
    rw [h1] at hzero
    unfold dnDtRepaired at hzero
    have hnum : nInfM V - n = 0 := (div_eq_zero_iff.mp hzero).resolve_right (tauMRepaired_pos V).ne'
    exact hne (by linarith)
  · simp [tauMVerbatim, alphaM, betaM]; norm_num

/-! ### Suite 5: 2D Conductance-Based mEIF Bifurcations & Type II Proof (Answering Discussion `P58`) -/

/-- **Suite 5 (`Eqs. 7a-7b`, `P4`, `P58`, Tables 1-2)**:
    1. Fixed-`n` fast subsystem strict convexity, exact `V_min(n)`, fast rheobase `I_rh^fast(n)`,
       envelope derivative `g_M (V_min(n) - V_K)`, and spike-jump threshold elevation lower bound.
    2. Exact 2D `mEIF` Jacobian determinant `= (1/(C tau_n^rep)) * dI_eq/dV` and Master Saddle-Node
       Trace Identity `tr J(V_SN) = (a_eff(V_SN) * tau_n^rep(V_SN) - C) / (C * tau_n^rep(V_SN))`.
    3. Concrete proof for Barranca et al.'s Tables 1-2 pyramidal `mEIF` that an Andronov-Hopf
       equilibrium `V_H in (-46, -45)` strictly precedes the Saddle-Node `V_SN in (-45, -43.5)`
       with `a_eff(V_SN) * tau_n^rep(V_SN) > 10 * C` (Type II excitability, answering `P58`). -/
theorem solution_meif_conductance_bifurcation_and_excitability :
    (∀ (p : MEIFParams) (I n : ℝ), 0 ≤ n →
      StrictConvexOn ℝ Set.univ (meifFastRHS p I n) ∧
      p.eif.VT ≤ meifFastVMin p n ∧
      (∀ V, (I - meifFastRheobase p n) / p.eif.C ≤ meifFastRHS p I n V) ∧
      meifFastRHS p I n (meifFastVMin p n) = (I - meifFastRheobase p n) / p.eif.C ∧
      HasDerivAt (meifFastRheobase p) (p.gM * (meifFastVMin p n - p.VK)) n ∧
      p.gM * p.jM * (p.eif.VT - p.VK) ≤ meifFastRheobase p (n + p.jM) - meifFastRheobase p n ∧
      0 < p.gM * p.jM * (p.eif.VT - p.VK)) ∧
    (∀ (p : MEIFParams) (V : ℝ),
      HasDerivAt (meifEqCurrent p) (meifEqCurrentDeriv p V) V ∧
      meifDet p V = (1 / (p.eif.C * tauMRepaired V)) * meifEqCurrentDeriv p V ∧
      (meifEqCurrentDeriv p V = 0 →
        meifTrace p V =
          (meifEffAdaptCond p V * tauMRepaired V - p.eif.C) / (p.eif.C * tauMRepaired V)) ∧
      (meifEqCurrentDeriv p V = 0 →
        (meifTrace p V < 0 ↔ meifEffAdaptCond p V * tauMRepaired V < p.eif.C) ∧
        (meifTrace p V = 0 ↔ meifEffAdaptCond p V * tauMRepaired V = p.eif.C) ∧
        (0 < meifTrace p V ↔ p.eif.C < meifEffAdaptCond p V * tauMRepaired V))) ∧
    (∃ VH VSN : ℝ,
      -46 < VH ∧ VH < -45 ∧ -45 < VSN ∧ VSN < -(87 : ℝ) / 2 ∧
      meifTrace witnessMEIFTable12 VH = 0 ∧
      0 < meifDet witnessMEIFTable12 VH ∧
      meifDet witnessMEIFTable12 VSN = 0 ∧
      0 < meifTrace witnessMEIFTable12 VSN ∧
      10 * witnessMEIFTable12.eif.C <
        meifEffAdaptCond witnessMEIFTable12 VSN * tauMRepaired VSN) := by
  have hDet_eq : ∀ (p : MEIFParams) (V : ℝ),
      meifDet p V = (1 / (p.eif.C * tauMRepaired V)) * meifEqCurrentDeriv p V := by
    intro p V
    rw [meifDet, Matrix.det_fin_two]
    simp only [meifJac, meifEqCurrentDeriv, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    set E := Real.exp ((V - p.eif.VT) / p.eif.ΔT)
    have hC := p.eif.hC.ne'
    have ht := (tauMRepaired_pos V).ne'
    field_simp [hC, ht]
    ring
  have hTr_eq : ∀ (p : MEIFParams) (V : ℝ),
      meifTrace p V = (p.eif.gL / p.eif.C) * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1) -
        (p.gM / p.eif.C) * nInfM V - 1 / tauMRepaired V := by
    intro p V
    simp [meifTrace, meifJac, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    ring
  have hTr_SN : ∀ (p : MEIFParams) (V : ℝ), meifEqCurrentDeriv p V = 0 →
      meifTrace p V = (meifEffAdaptCond p V * tauMRepaired V - p.eif.C) / (p.eif.C * tauMRepaired V) := by
    intro p V hSN
    rw [hTr_eq p V]
    unfold meifEqCurrentDeriv at hSN
    have hkey : p.eif.gL * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1) - p.gM * nInfM V =
        meifEffAdaptCond p V := by
      unfold meifEffAdaptCond; linarith
    have h1 : (p.eif.gL / p.eif.C) * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1) -
        (p.gM / p.eif.C) * nInfM V =
        (p.eif.gL * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1) - p.gM * nInfM V) / p.eif.C := by
      ring
    rw [h1, hkey]
    have hC := p.eif.hC.ne'
    have ht := (tauMRepaired_pos V).ne'
    field_simp [hC, ht]
  refine ⟨?_, ?_, ?_⟩
  · -- 1 & 2. Fast-subsystem convexity, V_min(n), fast rheobase, envelope theorem, spike-jump elevation
    intro p I n hn
    have h1pos : 0 < 1 + (p.gM / p.eif.gL) * n := by
      have := p.hgM; have := p.eif.hgL; positivity
    have hVmin_ge : p.eif.VT ≤ meifFastVMin p n := by
      unfold meifFastVMin
      have hlog : 0 ≤ Real.log (1 + (p.gM / p.eif.gL) * n) :=
        Real.log_nonneg (by have := p.hgM; have := p.eif.hgL; nlinarith [div_pos p.hgM p.eif.hgL])
      nlinarith [p.eif.hΔT]
    have hexp_min : Real.exp ((meifFastVMin p n - p.eif.VT) / p.eif.ΔT) =
        1 + (p.gM / p.eif.gL) * n := by
      unfold meifFastVMin
      have harg : (p.eif.VT + p.eif.ΔT * Real.log (1 + (p.gM / p.eif.gL) * n) - p.eif.VT) / p.eif.ΔT =
          Real.log (1 + (p.gM / p.eif.gL) * n) := by
        field_simp [p.eif.hΔT.ne']; ring
      rw [harg, Real.exp_log h1pos]
    have hconv : StrictConvexOn ℝ Set.univ (meifFastRHS p I n) := by
      have hd1 : ∀ V, HasDerivAt (meifFastRHS p I n)
          ((p.eif.gL / p.eif.C) * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1) -
            (p.gM * n) / p.eif.C) V := by
        intro V
        have hlin : HasDerivAt (fun v => p.gM * n * (v - p.VK)) (p.gM * n) V :=
          (((hasDerivAt_id V).sub_const p.VK).const_mul (p.gM * n)).congr_deriv (by ring)
        have ha : HasDerivAt (fun v => p.eif.VL - v) (-1) V := (hasDerivAt_id V).const_sub p.eif.VL
        have hb : HasDerivAt (fun v => p.eif.ΔT * Real.exp ((v - p.eif.VT) / p.eif.ΔT))
            (Real.exp ((V - p.eif.VT) / p.eif.ΔT)) V :=
          ((hasDerivAt_exp_shift_div p.eif.VT p.eif.ΔT V).const_mul p.eif.ΔT).congr_deriv (by
            field_simp [p.eif.hΔT.ne'])
        have h1 : HasDerivAt (fun v => p.eif.gL * (p.eif.VL - v +
            p.eif.ΔT * Real.exp ((v - p.eif.VT) / p.eif.ΔT)))
            (p.eif.gL * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1)) V :=
          ((ha.add hb).const_mul p.eif.gL).congr_deriv (by ring)
        exact (((h1.sub hlin).add_const I).div_const p.eif.C).congr_deriv (by ring)
      have hd2 : ∀ V, HasDerivAt (fun v => (p.eif.gL / p.eif.C) * (Real.exp ((v - p.eif.VT) / p.eif.ΔT) - 1) -
            (p.gM * n) / p.eif.C)
          ((p.eif.gL / (p.eif.C * p.eif.ΔT)) * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) V := by
        intro V
        exact (hasDerivAt_eifRHS_deriv p.eif V).sub_const ((p.gM * n) / p.eif.C)
      refine strictConvexOn_of_deriv2_pos convex_univ
        (continuous_iff_continuousAt.mpr fun V => (hd1 V).continuousAt).continuousOn ?_
      intro V _
      have hf : deriv (meifFastRHS p I n) = fun v =>
          (p.eif.gL / p.eif.C) * (Real.exp ((v - p.eif.VT) / p.eif.ΔT) - 1) - (p.gM * n) / p.eif.C := by
        funext v; exact (hd1 v).deriv
      change 0 < deriv (deriv (meifFastRHS p I n)) V
      rw [hf, (hd2 V).deriv]
      have := p.eif.hgL; have := p.eif.hC; have := p.eif.hΔT; positivity
    have hmin_ge : ∀ V, (I - meifFastRheobase p n) / p.eif.C ≤ meifFastRHS p I n V := by
      intro V
      set u := (V - meifFastVMin p n) / p.eif.ΔT with hu_def
      have hexp_sh : p.eif.gL * Real.exp ((V - p.eif.VT) / p.eif.ΔT) =
          (p.eif.gL + p.gM * n) * Real.exp u := by
        have harg : (V - p.eif.VT) / p.eif.ΔT = (meifFastVMin p n - p.eif.VT) / p.eif.ΔT + u := by
          rw [hu_def]; ring
        rw [harg, Real.exp_add, hexp_min]
        field_simp [p.eif.hgL.ne']
      have hdiff : meifFastRHS p I n V - (I - meifFastRheobase p n) / p.eif.C =
          ((p.eif.gL + p.gM * n) * p.eif.ΔT / p.eif.C) * (Real.exp u - (u + 1)) := by
        unfold meifFastRHS meifFastRheobase
        have hm : p.eif.gL * (p.eif.ΔT * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) =
            (p.eif.gL + p.gM * n) * p.eif.ΔT * Real.exp u := by
          calc p.eif.gL * (p.eif.ΔT * Real.exp ((V - p.eif.VT) / p.eif.ΔT))
              = p.eif.ΔT * (p.eif.gL * Real.exp ((V - p.eif.VT) / p.eif.ΔT)) := by ring
            _ = p.eif.ΔT * ((p.eif.gL + p.gM * n) * Real.exp u) := by rw [hexp_sh]
            _ = (p.eif.gL + p.gM * n) * p.eif.ΔT * Real.exp u := by ring
        rw [mul_add, mul_sub, hm]
        have hV : V = meifFastVMin p n + p.eif.ΔT * u := by
          have : V - meifFastVMin p n = p.eif.ΔT * u := by rw [hu_def]; field_simp [p.eif.hΔT.ne']
          linarith
        rw [hV]
        field_simp [p.eif.hC.ne']
        ring
      have hcoef : 0 < (p.eif.gL + p.gM * n) * p.eif.ΔT / p.eif.C := by
        have := p.eif.hgL; have := p.hgM; have := p.eif.hΔT; have := p.eif.hC; positivity
      have := Real.add_one_le_exp u
      nlinarith
    have hmin_at : meifFastRHS p I n (meifFastVMin p n) = (I - meifFastRheobase p n) / p.eif.C := by
      unfold meifFastRHS meifFastRheobase
      rw [hexp_min]
      field_simp [p.eif.hC.ne', p.eif.hgL.ne']
      ring
    have hEnv : ∀ m : ℝ, 0 ≤ m →
        HasDerivAt (meifFastRheobase p) (p.gM * (meifFastVMin p m - p.VK)) m := by
      intro m hm
      have hmpos : 0 < 1 + (p.gM / p.eif.gL) * m := by
        have := p.hgM; have := p.eif.hgL; positivity
      have hVmin_d : HasDerivAt (meifFastVMin p)
          (p.eif.ΔT * (p.gM / p.eif.gL) / (1 + (p.gM / p.eif.gL) * m)) m := by
        unfold meifFastVMin
        have hlin : HasDerivAt (fun s => 1 + (p.gM / p.eif.gL) * s) (p.gM / p.eif.gL) m :=
          (((hasDerivAt_id m).const_mul (p.gM / p.eif.gL)).const_add 1).congr_deriv (by ring)
        exact (((hlin.log hmpos.ne').const_mul p.eif.ΔT).const_add p.eif.VT).congr_deriv (by ring)
      have hterm1 : HasDerivAt (fun s => p.eif.gL * (meifFastVMin p s - p.eif.VL - p.eif.ΔT))
          (p.eif.gL * (p.eif.ΔT * (p.gM / p.eif.gL) / (1 + (p.gM / p.eif.gL) * m))) m :=
        ((hVmin_d.sub_const p.eif.VL).sub_const p.eif.ΔT).const_mul p.eif.gL
      have hterm2 : HasDerivAt (fun s => p.gM * s * (meifFastVMin p s - p.VK - p.eif.ΔT))
          (p.gM * (meifFastVMin p m - p.VK - p.eif.ΔT) +
            p.gM * m * (p.eif.ΔT * (p.gM / p.eif.gL) / (1 + (p.gM / p.eif.gL) * m))) m := by
        have ha : HasDerivAt (fun s => p.gM * s) p.gM m :=
          ((hasDerivAt_id m).const_mul p.gM).congr_deriv (by ring)
        have hb := (hVmin_d.sub_const p.VK).sub_const p.eif.ΔT
        exact ha.mul hb
      exact (hterm1.add hterm2).congr_deriv (by
        have hD : p.eif.gL + p.gM * m ≠ 0 := by
          have := p.eif.hgL; have := p.hgM; positivity
        have h1 : 1 + (p.gM / p.eif.gL) * m = (p.eif.gL + p.gM * m) / p.eif.gL := by
          field_simp [p.eif.hgL.ne']
        rw [h1]
        field_simp [p.eif.hgL.ne', hD]
        ring)
    have hstep : p.gM * p.jM * (p.eif.VT - p.VK) ≤
        meifFastRheobase p (n + p.jM) - meifFastRheobase p n := by
      have hlt : n < n + p.jM := by linarith [p.hjM]
      have hcont : ContinuousOn (meifFastRheobase p) (Icc n (n + p.jM)) := by
        intro m hm
        exact (hEnv m (le_trans hn hm.1)).continuousAt.continuousWithinAt
      have hdiff : DifferentiableOn ℝ (meifFastRheobase p) (Ioo n (n + p.jM)) := by
        intro m hm
        exact (hEnv m (le_trans hn hm.1.le)).differentiableAt.differentiableWithinAt
      rcases exists_deriv_eq_slope (meifFastRheobase p) hlt hcont hdiff with ⟨c, hc, hslope⟩
      have hc0 : 0 ≤ c := le_trans hn hc.1.le
      rw [(hEnv c hc0).deriv] at hslope
      have hVmin_c : p.eif.VT ≤ meifFastVMin p c := by
        unfold meifFastVMin
        have hlog : 0 ≤ Real.log (1 + (p.gM / p.eif.gL) * c) :=
          Real.log_nonneg (by have := p.hgM; have := p.eif.hgL; nlinarith [div_pos p.hgM p.eif.hgL])
        nlinarith [p.eif.hΔT]
      have hsub : meifFastRheobase p (n + p.jM) - meifFastRheobase p n =
          p.gM * (meifFastVMin p c - p.VK) * p.jM := by
        have hne : (n + p.jM) - n ≠ 0 := by linarith [p.hjM]
        have h := (eq_div_iff hne).mp hslope
        have hsimp : n + p.jM - n = p.jM := by ring
        rw [hsimp] at h; linarith
      rw [hsub]
      have hgj : 0 < p.gM * p.jM := mul_pos p.hgM p.hjM
      nlinarith
    have hstep_pos : 0 < p.gM * p.jM * (p.eif.VT - p.VK) := by
      have := p.hgM; have := p.hjM; have : 0 < p.eif.VT - p.VK := by linarith [p.hVK_lt_VT]
      positivity
    exact ⟨hconv, hVmin_ge, hmin_ge, hmin_at, hEnv n hn, hstep, hstep_pos⟩
  · -- 3. 2D mEIF Jacobian determinant, trace & conductance Bogdanov-Takens criterion
    intro p V
    have hIeq_d : HasDerivAt (meifEqCurrent p) (meifEqCurrentDeriv p V) V := by
      unfold meifEqCurrent meifEqCurrentDeriv
      have h1 : HasDerivAt (fun v => v - p.eif.VL) 1 V := (hasDerivAt_id V).sub_const p.eif.VL
      have h2 : HasDerivAt (fun v => p.eif.ΔT * Real.exp ((v - p.eif.VT) / p.eif.ΔT))
          (Real.exp ((V - p.eif.VT) / p.eif.ΔT)) V :=
        ((hasDerivAt_exp_shift_div p.eif.VT p.eif.ΔT V).const_mul p.eif.ΔT).congr_deriv (by
          field_simp [p.eif.hΔT.ne'])
      have h3 : HasDerivAt (fun v => p.gM * nInfM v * (v - p.VK))
          (p.gM * ((1 / 9 : ℝ) * nInfM V * (1 - nInfM V)) * (V - p.VK) + p.gM * nInfM V * 1) V := by
        have ha := (hasDerivAt_nInfM V).const_mul p.gM
        have hb : HasDerivAt (fun v => v - p.VK) 1 V := (hasDerivAt_id V).sub_const p.VK
        exact ha.mul hb
      exact (((h1.sub h2).const_mul p.eif.gL).add h3).congr_deriv (by ring)
    refine ⟨hIeq_d, hDet_eq p V, hTr_SN p V, ?_⟩
    intro hSN
    rw [hTr_SN p V hSN]
    have hden : 0 < p.eif.C * tauMRepaired V := mul_pos p.eif.hC (tauMRepaired_pos V)
    refine ⟨?_, ?_, ?_⟩
    · exact div_neg_iff.trans (by
        constructor
        · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
        · intro h; right; exact ⟨by linarith, hden⟩)
    · rw [div_eq_zero_iff, or_iff_left hden.ne']; exact sub_eq_zero
    · exact div_pos_iff.trans (by
        constructor
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
        · intro h; left; exact ⟨by linarith, hden⟩)
  · -- 4. Concrete Barranca et al. Tables 1-2 pyramidal mEIF Type II witness
    let p := witnessMEIFTable12
    have hexp_16_9_le : Real.exp ((16 : ℝ) / 9) ≤ (61 : ℝ) / 10 := by
      have h := pow_le_pow_left₀ (Real.exp_pos _).le exp_four_ninths_le 4
      have heq : (Real.exp ((4 : ℝ) / 9)) ^ 4 = Real.exp ((16 : ℝ) / 9) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [heq] at h
      have hnum : ((157 : ℝ) / 100) ^ 4 ≤ (61 : ℝ) / 10 := by norm_num
      linarith
    have hn_m46_ge : (10 : ℝ) / 71 ≤ nInfM (-46) := by
      unfold nInfM
      have harg : -((-46 : ℝ) + 30) / 9 = (16 : ℝ) / 9 := by norm_num
      rw [harg]
      have hden : 1 + Real.exp ((16 : ℝ) / 9) ≤ (71 : ℝ) / 10 := by linarith
      have hpos : 0 < 1 + Real.exp ((16 : ℝ) / 9) := by positivity
      calc (10 : ℝ) / 71 = 1 / ((71 : ℝ) / 10) := by norm_num
        _ ≤ 1 / (1 + Real.exp ((16 : ℝ) / 9)) := one_div_le_one_div_of_le hpos hden
    have hexp_5_3_ge : (4 : ℝ) < Real.exp ((5 : ℝ) / 3) := by
      have h := exp_ge_quad (x := (5 : ℝ) / 3) (by norm_num)
      linarith
    have hexp_3_2_ge : (4 : ℝ) < Real.exp ((3 : ℝ) / 2) := by
      have h := exp_ge_cubic (x := (3 : ℝ) / 2) (by norm_num)
      linarith
    have hn_m45_lt : nInfM (-45) < (1 : ℝ) / 5 := by
      unfold nInfM
      have harg : -((-45 : ℝ) + 30) / 9 = (5 : ℝ) / 3 := by norm_num
      rw [harg]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hn_m435_lt : nInfM (-(87 : ℝ) / 2) < (1 : ℝ) / 5 := by
      unfold nInfM
      have harg : -((-(87 : ℝ) / 2) + 30) / 9 = (3 : ℝ) / 2 := by norm_num
      rw [harg]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hn_mono : StrictMono nInfM := by
      refine strictMono_of_deriv_pos fun V => ?_
      rw [(hasDerivAt_nInfM V).deriv]
      have ⟨hlo, hhi⟩ := nInfM_bounds V
      have : 0 < 1 - nInfM V := by linarith
      positivity
    have htau_ge : ∀ V : ℝ, -45 ≤ V → V ≤ -(87 : ℝ) / 2 → (1000 : ℝ) < tauMRepaired V := by
      intro V hVlo hVhi
      have hne : V ≠ -30 := by linarith
      set x := -(V + 30) / 9 with hx_def
      have hx_lo : (3 : ℝ) / 2 ≤ x := by rw [hx_def]; linarith
      have hx_hi : x ≤ (5 : ℝ) / 3 := by rw [hx_def]; linarith
      have hexp_gt4 : (4 : ℝ) < Real.exp x :=
        lt_of_lt_of_le hexp_3_2_ge (Real.exp_le_exp.mpr hx_lo)
      have hsum_eq : alphaM V + betaM V =
          ((9 : ℝ) / 10000) * (x * (Real.exp x + 1) / (Real.exp x - 1)) := by
        simp only [alphaM, betaM, hne, ↓reduceIte]
        have h1 : -(V + 30) / 9 = x := hx_def.symm
        have h2 : (V + 30) / 9 = -x := by rw [hx_def]; ring
        have h3 : V + 30 = -9 * x := by rw [hx_def]; ring
        rw [h1, h2, h3]
        have hd1 : 1 - Real.exp x ≠ 0 := by linarith
        have hd2 : 1 - Real.exp (-x) ≠ 0 := by
          have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          linarith
        have hd3 : Real.exp x - 1 ≠ 0 := by linarith
        have hmul : Real.exp x * (1 - Real.exp (-x)) = Real.exp x - 1 := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        field_simp [hd1, hd2, hd3]
        nlinarith [hmul]
      have hfrac_lt : (Real.exp x + 1) / (Real.exp x - 1) < (5 : ℝ) / 3 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      have hfrac_nn : 0 ≤ (Real.exp x + 1) / (Real.exp x - 1) :=
        div_nonneg (by positivity) (by linarith)
      have hsum_lt : alphaM V + betaM V < (3 : ℝ) / 1000 := by
        rw [hsum_eq]
        have h1 : x * ((Real.exp x + 1) / (Real.exp x - 1)) < ((5 : ℝ) / 3) * ((5 : ℝ) / 3) :=
          mul_lt_mul' hx_hi hfrac_lt hfrac_nn (by norm_num)
        have h2 : x * (Real.exp x + 1) / (Real.exp x - 1) =
            x * ((Real.exp x + 1) / (Real.exp x - 1)) := by ring
        rw [h2]; linarith
      unfold tauMRepaired
      have ⟨ha, hb, _⟩ := alphaM_pos_and_betaM_pos V
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have htr_m46 : meifTrace p (-46) < 0 := by
      rw [hTr_eq p (-46)]
      have hVT : p.eif.VT = -46 := rfl
      rw [hVT, sub_self, zero_div, Real.exp_zero, sub_self, mul_zero, zero_sub]
      have h1 : 0 < (p.gM / p.eif.C) * nInfM (-46) := by
        have := p.hgM; have := p.eif.hC; have := (nInfM_bounds (-46)).1; positivity
      have h2 : 0 < 1 / tauMRepaired (-46) := one_div_pos.mpr (tauMRepaired_pos (-46))
      linarith
    have htr_m45 : 0 < meifTrace p (-45) := by
      rw [hTr_eq p (-45)]
      have hrat : ((-45 : ℝ) - p.eif.VT) / p.eif.ΔT = (5 : ℝ) / 18 := by
        simp [p, witnessMEIFTable12, witnessEIFTable12]; norm_num
      rw [hrat]
      have hexp : (5 : ℝ) / 18 ≤ Real.exp ((5 : ℝ) / 18) - 1 := by
        have := Real.add_one_le_exp ((5 : ℝ) / 18); linarith
      have hgLC : p.eif.gL / p.eif.C = (1 : ℝ) / 10 := by
        simp [p, witnessMEIFTable12, witnessEIFTable12]; norm_num
      have hgMC : p.gM / p.eif.C = (7 : ℝ) / 100 := by
        simp [p, witnessMEIFTable12, witnessEIFTable12]; norm_num
      rw [hgLC, hgMC]
      have htau := htau_ge (-45) le_rfl (by norm_num)
      have hinv_tau : 1 / tauMRepaired (-45) < (1 : ℝ) / 1000 :=
        one_div_lt_one_div_of_lt (by norm_num) htau
      linarith [hn_m45_lt]
    have hdet_pos_46_45 : ∀ V ∈ Icc (-46 : ℝ) (-45), 0 < meifEqCurrentDeriv p V := by
      intro V hV
      unfold meifEqCurrentDeriv
      have hexp_ub : Real.exp ((V - p.eif.VT) / p.eif.ΔT) ≤ (18 : ℝ) / 13 := by
        have hle : (V - p.eif.VT) / p.eif.ΔT ≤ (5 : ℝ) / 18 := by
          simp [p, witnessMEIFTable12, witnessEIFTable12]; linarith [hV.2]
        calc Real.exp ((V - p.eif.VT) / p.eif.ΔT)
            ≤ Real.exp ((5 : ℝ) / 18) := Real.exp_le_exp.mpr hle
          _ ≤ (1 - (5 : ℝ) / 18)⁻¹ := exp_le_inv_one_sub (by norm_num)
          _ = (18 : ℝ) / 13 := by norm_num
      have hn_lo : (10 : ℝ) / 71 ≤ nInfM V :=
        le_trans hn_m46_ge (hn_mono.monotone hV.1)
      have hn_hi : nInfM V ≤ (1 : ℝ) / 5 :=
        le_trans (hn_mono.monotone hV.2) hn_m45_lt.le
      have hprod : (10 : ℝ) / 71 * (4 / 5) ≤ nInfM V * (1 - nInfM V) := by nlinarith
      have hVVK : (44 : ℝ) ≤ V - p.VK := by
        simp [p, witnessMEIFTable12]; linarith [hV.1]
      have hgL_val : p.eif.gL = (29 : ℝ) / 1000 := rfl
      have hgM_val : p.gM = (203 : ℝ) / 10000 := rfl
      rw [hgL_val, hgM_val]
      nlinarith
    have hIeq_d_m435 : meifEqCurrentDeriv p (-(87 : ℝ) / 2) < 0 := by
      unfold meifEqCurrentDeriv
      have hrat : (-(87 : ℝ) / 2 - p.eif.VT) / p.eif.ΔT = (25 : ℝ) / 36 := by
        simp [p, witnessMEIFTable12, witnessEIFTable12]; norm_num
      rw [hrat]
      have hexp_lb : (1 : ℝ) + (25 : ℝ) / 36 + ((25 : ℝ) / 36) ^ 2 / 2 ≤
          Real.exp ((25 : ℝ) / 36) := exp_ge_quad (by norm_num)
      have hnp : 0 < nInfM (-(87 : ℝ) / 2) := (nInfM_bounds _).1
      have hprod : nInfM (-(87 : ℝ) / 2) * (1 - nInfM (-(87 : ℝ) / 2)) < (1 : ℝ) / 5 * (4 / 5) := by
        nlinarith [hn_m435_lt]
      have hgL_val : p.eif.gL = (29 : ℝ) / 1000 := rfl
      have hgM_val : p.gM = (203 : ℝ) / 10000 := rfl
      have hVK_val : p.VK = -90 := rfl
      rw [hgL_val, hgM_val, hVK_val]
      nlinarith [hn_m435_lt]
    have hcont_tr : Continuous (meifTrace p) := by
      have heq : meifTrace p = fun V =>
          (p.eif.gL / p.eif.C) * (Real.exp ((V - p.eif.VT) / p.eif.ΔT) - 1) -
          (p.gM / p.eif.C) * nInfM V - 1 / tauMRepaired V := funext (hTr_eq p)
      rw [heq]
      have hc_n : Continuous nInfM :=
        continuous_iff_continuousAt.mpr fun V => (hasDerivAt_nInfM V).continuousAt
      have hc_inv_tau : Continuous (fun V => 1 / tauMRepaired V) :=
        continuous_const.div continuous_tauMRepaired (fun V => (tauMRepaired_pos V).ne')
      fun_prop
    have hivt_H := intermediate_value_Icc (a := (-46 : ℝ)) (b := (-45 : ℝ)) (by norm_num)
      hcont_tr.continuousOn ⟨htr_m46.le, htr_m45.le⟩
    rcases hivt_H with ⟨VH, hVH_mem, hVH_tr⟩
    have hVH_gt : -46 < VH := lt_of_le_of_ne hVH_mem.1 (fun h => by rw [← h] at hVH_tr; linarith)
    have hVH_lt : VH < -45 := lt_of_le_of_ne hVH_mem.2 (fun h => by rw [h] at hVH_tr; linarith)
    have hVH_det : 0 < meifDet p VH := by
      rw [hDet_eq p VH]
      exact mul_pos (one_div_pos.mpr (mul_pos p.eif.hC (tauMRepaired_pos VH)))
        (hdet_pos_46_45 VH hVH_mem)
    have hcont_d : Continuous (meifEqCurrentDeriv p) := by
      unfold meifEqCurrentDeriv
      have hc_n : Continuous nInfM :=
        continuous_iff_continuousAt.mpr fun V => (hasDerivAt_nInfM V).continuousAt
      fun_prop
    have hIeq_d_m45 : 0 < meifEqCurrentDeriv p (-45) := hdet_pos_46_45 (-45) ⟨by norm_num, le_rfl⟩
    have hivt_SN := intermediate_value_Icc' (a := (-45 : ℝ)) (b := -(87 : ℝ) / 2) (by norm_num)
      hcont_d.continuousOn ⟨hIeq_d_m435.le, hIeq_d_m45.le⟩
    rcases hivt_SN with ⟨VSN, hVSN_mem, hVSN_d⟩
    have hVSN_gt : -45 < VSN :=
      lt_of_le_of_ne hVSN_mem.1 (fun h => by rw [← h] at hVSN_d; linarith)
    have hVSN_lt : VSN < -(87 : ℝ) / 2 :=
      lt_of_le_of_ne hVSN_mem.2 (fun h => by rw [h] at hVSN_d; linarith)
    have hVSN_det : meifDet p VSN = 0 := by
      rw [hDet_eq p VSN, hVSN_d, mul_zero]
    have haeff_tau : 10 * p.eif.C < meifEffAdaptCond p VSN * tauMRepaired VSN := by
      have hn_lo : (10 : ℝ) / 71 ≤ nInfM VSN :=
        le_trans hn_m46_ge (hn_mono.monotone (by linarith))
      have hn_hi : nInfM VSN ≤ (1 : ℝ) / 5 :=
        le_trans (hn_mono.monotone hVSN_mem.2) hn_m435_lt.le
      have hprod : (10 : ℝ) / 71 * (4 / 5) ≤ nInfM VSN * (1 - nInfM VSN) := by nlinarith
      have hVVK : (45 : ℝ) ≤ VSN - p.VK := by
        simp [p, witnessMEIFTable12]; linarith
      have haeff_lb : (1 : ℝ) / 100 < meifEffAdaptCond p VSN := by
        unfold meifEffAdaptCond
        have hgM_val : p.gM = (203 : ℝ) / 10000 := rfl
        rw [hgM_val]
        nlinarith
      have htau_lb : (1000 : ℝ) < tauMRepaired VSN := htau_ge VSN hVSN_mem.1 hVSN_mem.2
      have hC_val : p.eif.C = (29 : ℝ) / 100 := rfl
      rw [hC_val]
      nlinarith
    have hVSN_tr : 0 < meifTrace p VSN := by
      rw [hTr_SN p VSN hVSN_d]
      have hden : 0 < p.eif.C * tauMRepaired VSN := mul_pos p.eif.hC (tauMRepaired_pos VSN)
      have hCpos : 0 < p.eif.C := p.eif.hC
      exact div_pos (by linarith) hden
    exact ⟨VH, VSN, hVH_gt, hVH_lt, hVSN_gt, hVSN_lt, hVH_tr, hVH_det, hVSN_det, hVSN_tr, haeff_tau⟩

/-! ### Suite 6: Adaptation Return Map (Eq. 8), Linearized f-I Law & Calcium AHP Kinetics (Eq. 16) -/

/-- **Suite 6 (`Eq. 8`, `P19`, `P36`, `Eq. 16`, `Eque`-`Equg`, Tables 9-10)**:
    1. Strict contraction of spike-to-spike adaptation map `Phi_T`, unique fixed point `n^*_+(T)`,
       geometric iteration formula, and exact cycle-mean integral `n_bar(T) = n_inf + j * tau / T`.
    2. Self-consistent steady-state `f-I` law proving threshold shift `+g_ad n_inf` and divisive
       gain attenuation `1 / (1 + kappa g_ad j tau)`.
    3. Calcium AHP sigmoid `s_inf`, Michaelis-Menten gate concavity, positive invariance of `[Ca^2+]`,
       unified `cEIF` saddle-node trace identity, and Table 9 ratio `g_AHP / g_M = 400 / 7`. -/
theorem solution_adaptation_fixed_point_map_and_ahp_kinetics :
    (∀ (nInf τ j T : ℝ), 0 < τ → 0 < j → 0 < T →
      (∀ n1 n2, |adaptReturnMap nInf τ j T n1 - adaptReturnMap nInf τ j T n2| =
        Real.exp (-T / τ) * |n1 - n2|) ∧
      Real.exp (-T / τ) < 1 ∧
      adaptReturnMap nInf τ j T (adaptFixedPost nInf τ j T) = adaptFixedPost nInf τ j T ∧
      adaptFixedPre nInf τ j T = adaptFixedPost nInf τ j T - j ∧
      (∀ (k : ℕ) (n0 : ℝ),
        (adaptReturnMap nInf τ j T)^[k] n0 =
          adaptFixedPost nInf τ j T + (n0 - adaptFixedPost nInf τ j T) * (Real.exp (-T / τ)) ^ k) ∧
      (1 / T) * (∫ t in (0 : ℝ)..T,
          (nInf + (adaptFixedPost nInf τ j T - nInf) * Real.exp (-t / τ))) =
        adaptCycleMean nInf τ j T) ∧
    (∀ (κ I0 gAd nInf j τ I : ℝ), 0 < κ → 0 < gAd → 0 ≤ nInf → 0 < j → 0 < τ →
      let fss := fiSteadyLinear κ I0 gAd nInf j τ I
      fss = κ * (I - I0 - gAd * (nInf + j * τ * fss)) ∧
      (I0 + gAd * nInf < I → 0 < fss ∧ fss < κ * (I - I0))) ∧
    (∀ (V : ℝ),
      0 < sInfCa V ∧ sInfCa V < 1 ∧
      HasDerivAt sInfCa ((1 / 5 : ℝ) * sInfCa V * (1 - sInfCa V)) V) ∧
    (∀ (c : ℝ), 0 ≤ c →
      0 ≤ ahpGate c ∧ ahpGate c < 1 ∧
      HasDerivAt ahpGate (30 / (30 + c) ^ 2) c) ∧
    ahpGate 30 = (1 : ℝ) / 2 ∧
    StrictConcaveOn ℝ (Ici (0 : ℝ)) ahpGate ∧
    (∀ (gCa VCa V : ℝ), 0 < gCa → V < VCa → 0 < caSteady gCa VCa V) ∧
    (∀ (C gL VT ΔT gAHP VK τCa cInf cInfDeriv V : ℝ),
      0 < C → 0 < τCa →
      ceifDet C gL VT ΔT gAHP VK τCa cInf cInfDeriv V = 0 →
      ceifTrace C gL VT ΔT gAHP τCa cInf V =
        (ceifEffAdaptCond gAHP VK cInf cInfDeriv V * τCa - C) / (C * τCa)) ∧
    witnessAHPTable9.2.2.2 / witnessMEIFTable12.gM = (400 : ℝ) / 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Spike-to-spike adaptation return map & exact cycle mean
    intro nInf τ j T hτ hj hT
    set E := Real.exp (-T / τ) with hE_def
    have hexp_lt1 : E < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hτ)
    have h1m_pos : 0 < 1 - E := by linarith
    have hcontr : ∀ n1 n2, |adaptReturnMap nInf τ j T n1 - adaptReturnMap nInf τ j T n2| =
        E * |n1 - n2| := by
      intro n1 n2
      unfold adaptReturnMap
      rw [← hE_def]
      have : nInf + (n1 - nInf) * E + j - (nInf + (n2 - nInf) * E + j) = E * (n1 - n2) := by ring
      rw [this, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hfix : adaptReturnMap nInf τ j T (adaptFixedPost nInf τ j T) =
        adaptFixedPost nInf τ j T := by
      unfold adaptReturnMap adaptFixedPost
      rw [← hE_def]
      field_simp [h1m_pos.ne']
      ring
    have hpre : adaptFixedPre nInf τ j T = adaptFixedPost nInf τ j T - j := by
      unfold adaptFixedPre adaptFixedPost
      rw [← hE_def]
      field_simp [h1m_pos.ne']
      ring
    have hiter : ∀ (k : ℕ) (n0 : ℝ),
        (adaptReturnMap nInf τ j T)^[k] n0 =
          adaptFixedPost nInf τ j T + (n0 - adaptFixedPost nInf τ j T) * E ^ k := by
      intro k n0
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        have hstep : ∀ x, adaptReturnMap nInf τ j T x - adaptFixedPost nInf τ j T =
            (x - adaptFixedPost nInf τ j T) * E := by
          intro x
          conv_lhs => rw [← hfix]
          unfold adaptReturnMap; rw [← hE_def]; ring
        have h := hstep (adaptFixedPost nInf τ j T + (n0 - adaptFixedPost nInf τ j T) * E ^ k)
        rw [pow_succ]; linarith
    have hmean : (1 / T) * (∫ t in (0 : ℝ)..T,
        (nInf + (adaptFixedPost nInf τ j T - nInf) * Real.exp (-t / τ))) =
        adaptCycleMean nInf τ j T := by
      set A := adaptFixedPost nInf τ j T - nInf with hA_def
      have hA_eq : A = j / (1 - E) := by
        rw [hA_def]; unfold adaptFixedPost; rw [← hE_def]; ring
      let F : ℝ → ℝ := fun t => nInf * t - A * τ * Real.exp (-t / τ)
      have hFd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt F (nInf + A * Real.exp (-t / τ)) t := by
        intro t _
        have h1 : HasDerivAt (fun s => nInf * s) nInf t :=
          ((hasDerivAt_id t).const_mul nInf).congr_deriv (by ring)
        have hl : HasDerivAt (fun s => -s / τ) (-1 / τ) t :=
          (((hasDerivAt_id t).neg).div_const τ).congr_deriv (by ring)
        have he : HasDerivAt (fun s => Real.exp (-s / τ)) ((-1 / τ) * Real.exp (-t / τ)) t :=
          hl.exp.congr_deriv (by ring)
        have h2 : HasDerivAt (fun s => A * τ * Real.exp (-s / τ)) (-(A * Real.exp (-t / τ))) t :=
          (he.const_mul (A * τ)).congr_deriv (by field_simp [hτ.ne'])
        exact (h1.sub h2).congr_deriv (by ring)
      have hcont : Continuous (fun t => nInf + A * Real.exp (-t / τ)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd (hcont.intervalIntegrable 0 T)]
      dsimp [F]
      simp only [mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
      rw [← hE_def, hA_eq]
      unfold adaptCycleMean
      field_simp [hT.ne', h1m_pos.ne']
      ring
    exact ⟨hcontr, hexp_lt1, hfix, hpre, hiter, hmean⟩
  · -- 2. Linearized steady-state f-I adaptation law
    intro κ I0 gAd nInf j τ I hκ hgAd hnInf hj hτ
    dsimp only
    have hden : 0 < 1 + κ * gAd * j * τ := by positivity
    constructor
    · unfold fiSteadyLinear
      field_simp [hden.ne']
      ring
    · intro hsup
      unfold fiSteadyLinear
      constructor
      · exact div_pos (mul_pos hκ (by linarith)) hden
      · have hg_nn : 0 ≤ gAd * nInf := mul_nonneg hgAd.le hnInf
        have h1 : κ * (I - (I0 + gAd * nInf)) ≤ κ * (I - I0) := by nlinarith
        have h2 : 0 < κ * (I - (I0 + gAd * nInf)) := mul_pos hκ (by linarith)
        have h3 : 1 < 1 + κ * gAd * j * τ := by
          have : 0 < κ * gAd * j * τ := by positivity
          linarith
        calc κ * (I - (I0 + gAd * nInf)) / (1 + κ * gAd * j * τ)
            < κ * (I - (I0 + gAd * nInf)) / 1 :=
              div_lt_div_of_pos_left h2 zero_lt_one h3
          _ = κ * (I - (I0 + gAd * nInf)) := div_one _
          _ ≤ κ * (I - I0) := h1
  · -- 3. Calcium sigmoid sInfCa
    intro V
    have he : 0 < Real.exp (-(V + 25) / 5) := Real.exp_pos _
    have hne : 1 + Real.exp (-(V + 25) / 5) ≠ 0 := by positivity
    refine ⟨by unfold sInfCa; positivity, ?_, ?_⟩
    · unfold sInfCa; rw [div_lt_one (by linarith)]; linarith
    · have hl : HasDerivAt (fun v => -(v + 25) / 5) (-1 / 5 : ℝ) V :=
        ((((hasDerivAt_id V).add_const (25 : ℝ)).neg).div_const (5 : ℝ)).congr_deriv (by ring)
      have hden : HasDerivAt (fun v => 1 + Real.exp (-(v + 25) / 5))
          ((-1 / 5 : ℝ) * Real.exp (-(V + 25) / 5)) V :=
        (hl.exp.const_add 1).congr_deriv (by ring)
      have hinv := (hasDerivAt_const V (1 : ℝ)).div hden hne
      exact hinv.congr_deriv (by
        unfold sInfCa
        set E := Real.exp (-(V + 25) / 5)
        have hE : 1 + E ≠ 0 := hne
        field_simp [hE]
        ring)
  · -- 4. Michaelis-Menten AHP gate
    intro c hc
    have hden : 0 < 30 + c := by linarith
    refine ⟨div_nonneg hc hden.le, (div_lt_one hden).mpr (by linarith), ?_⟩
    have h1 : HasDerivAt (fun x : ℝ => x) 1 c := hasDerivAt_id c
    have h2 : HasDerivAt (fun x : ℝ => 30 + x) 1 c := (hasDerivAt_id c).const_add 30
    exact (h1.div h2 hden.ne').congr_deriv (by ring)
  · -- 5. Half-saturation ahpGate 30 = 1/2
    simp [ahpGate]; norm_num
  · -- 6. Strict concavity of ahpGate on [0, inf)
    have hd1 : ∀ c ∈ Ici (0 : ℝ), HasDerivAt ahpGate (30 / (30 + c) ^ 2) c := by
      intro c hc
      have hden : (30 + c) ≠ 0 := by linarith [mem_Ici.mp hc]
      exact ((hasDerivAt_id c).div ((hasDerivAt_id c).const_add 30) hden).congr_deriv (by
        simp only [id_eq]; ring)
    have hd2 : ∀ c ∈ Ioi (0 : ℝ), HasDerivAt (fun x => 30 / (30 + x) ^ 2)
        (-60 / (30 + c) ^ 3) c := by
      intro c hc
      have hden : (30 + c) ≠ 0 := by linarith [mem_Ioi.mp hc]
      have hp : HasDerivAt (fun x : ℝ => (30 + x) ^ 2) (2 * (30 + c)) c :=
        (((hasDerivAt_id c).const_add 30).pow 2).congr_deriv (by simp only [id_eq]; ring)
      exact ((hasDerivAt_const c (30 : ℝ)).div hp (pow_ne_zero 2 hden)).congr_deriv (by
        field_simp [hden]; ring)
    refine strictConcaveOn_of_deriv2_neg (convex_Ici 0)
      (fun c hc => (hd1 c hc).continuousAt.continuousWithinAt) ?_
    intro c hc
    rw [interior_Ici] at hc
    have hEqOn : EqOn (deriv ahpGate) (fun x => 30 / (30 + x) ^ 2) (Ioi 0) := by
      intro x hx; exact (hd1 x (le_of_lt (mem_Ioi.mp hx))).deriv
    have hnhds : deriv ahpGate =ᶠ[𝓝 c] fun x => 30 / (30 + x) ^ 2 :=
      Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hc) hEqOn
    change deriv (deriv ahpGate) c < 0
    rw [hnhds.deriv_eq, (hd2 c hc).deriv]
    have hpos : 0 < (30 + c) ^ 3 := pow_pos (by linarith [mem_Ioi.mp hc]) 3
    exact div_neg_of_neg_of_pos (by norm_num) hpos
  · -- 7. Positive invariance of [Ca^2+] >= 0 for V < V_Ca
    intro gCa VCa V hgCa hV
    unfold caSteady
    have hs : 0 < sInfCa V := by unfold sInfCa; positivity
    have hd : 0 < VCa - V := by linarith
    positivity
  · -- 8. Unified cEIF conductance Bogdanov-Takens saddle-node trace identity
    intro C gL VT ΔT gAHP VK τCa cInf cInfDeriv V hC hτCa hdet0
    unfold ceifDet at hdet0
    have hpos : (1 : ℝ) / (C * τCa) ≠ 0 := by positivity
    have hzero := (mul_eq_zero.mp hdet0).resolve_left hpos
    unfold ceifTrace
    have hkey : gL * (Real.exp ((V - VT) / ΔT) - 1) - gAHP * ahpGate cInf =
        ceifEffAdaptCond gAHP VK cInf cInfDeriv V := by linarith
    have h1 : (gL / C) * (Real.exp ((V - VT) / ΔT) - 1) - (gAHP / C) * ahpGate cInf =
        (gL * (Real.exp ((V - VT) / ΔT) - 1) - gAHP * ahpGate cInf) / C := by ring
    rw [h1, hkey]
    field_simp [hC.ne', hτCa.ne']
  · -- 9. Table 9 conductance ratio g_AHP / g_M = 400 / 7
    simp [witnessAHPTable9, witnessMEIFTable12, witnessEIFTable12]; norm_num

/-! ### Suite 7: Appendix HH Verbatim Errata 3 & 4 (`Equr`, `Equw`), Eq. (13)-(15) & Benchmarks -/

/-- **Suite 7 (Appendix `Equr` & `Equw`, `Eqs. 13-15`, Tables 4, 7, 8)**:
    1. **Verbatim Erratum 3 (`Equr`)**: `betaHVerbatim V = betaHRepaired (V - 20)` (`+20 mV` shift),
       strict underestimation everywhere, and ratio `(1 + exp 4)/2 > 27` at `V = -10 mV`.
    2. **Verbatim Erratum 4 (`Equw`)**: missing `/5` divisor yields `5x` attenuation at `-35 mV`
       and `< exp(-28) < 1 / 10^12` collapse at resting potential `V = -70 mV`.
    3. Critical-exponent scaling Eq. (13) monotonicity, log-linearity & divergence as `I -> I_c^-`.
    4. Table 7 benchmarks, Eq. (14) subthreshold-crossing periodic envelope `[0.5, 2.5] nA`,
       Eq. (15) network mean-field conductance, and Tables 4 & 8 runtime savings `> 85%`. -/
theorem solution_appendix_hh_errata_and_published_benchmarks :
    (∀ V : ℝ,
      betaHVerbatim V = betaHRepaired (V - 20) ∧
      0 < betaHVerbatim V ∧ betaHVerbatim V < betaHRepaired V) ∧
    (betaHRepaired (-10) = 2 ∧
      betaHRepaired (-10) / betaHVerbatim (-10) = (1 + Real.exp 4) / 2 ∧
      (27 : ℝ) < betaHRepaired (-10) / betaHVerbatim (-10)) ∧
    (alphaKRepaired (-35) = 5 * alphaKVerbatim (-35) ∧
      (∀ V : ℝ, V < -35 →
        0 < alphaKVerbatim V ∧ 0 < alphaKRepaired V ∧
        alphaKVerbatim V / alphaKRepaired V < Real.exp (4 * (V + 35) / 5)) ∧
      alphaKVerbatim (-70) / alphaKRepaired (-70) < (1 : ℝ) / (10 : ℝ) ^ 12) ∧
    (∀ (A Ic Δ : ℝ), 0 < A → 0 < Δ →
      (∀ I < Ic, 0 < critTimeFire A Ic Δ I ∧
        Real.log (critTimeFire A Ic Δ I) = Real.log A - Δ * Real.log (Ic - I)) ∧
      StrictMonoOn (critTimeFire A Ic Δ) (Iio Ic) ∧
      Tendsto (critTimeFire A Ic Δ) (𝓝[<] Ic) atTop) ∧
    (eifRheobase witnessEIFTable12 < witnessTable7.IT_mEIF ∧
      witnessTable7.IT_mEIF < witnessTable7.Ic_mEIF ∧
      (witnessTable7.Δ_mEIF - witnessTable7.Δ_mHH) / witnessTable7.Δ_mHH = (3 : ℝ) / 29 ∧
      (∀ f0 t : ℝ, (1 : ℝ) / 2 ≤ periodicDrive ((3 : ℝ) / 2) 1 f0 t ∧
        periodicDrive ((3 : ℝ) / 2) 1 f0 t ≤ (5 : ℝ) / 2) ∧
      (1 : ℝ) / 2 < eifRheobase witnessEIFTable12 ∧
      witnessTable7.Ic_mEIF < (5 : ℝ) / 2 ∧
      networkMeanSynCond ((1 : ℝ) / 20) 1 1 ((126 : ℝ) / 10000) 10 = (3067 : ℝ) / 50000 ∧
      (1 - (4 : ℝ) / 28 > (85 : ℝ) / 100) ∧
      (1 - (8 : ℝ) / 57 > (85 : ℝ) / 100) ∧
      (1 - (14 : ℝ) / 100 > (85 : ℝ) / 100)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Verbatim Erratum 3 (Equr)
    intro V
    have hshift : betaHVerbatim V = betaHRepaired (V - 20) := by
      unfold betaHVerbatim betaHRepaired
      congr 2; ring
    have hpos : 0 < betaHVerbatim V := by
      unfold betaHVerbatim; positivity
    have hlt : betaHVerbatim V < betaHRepaired V := by
      unfold betaHVerbatim betaHRepaired
      have hexp : Real.exp (-(V + 10) / 5) < Real.exp ((-V + 10) / 5) :=
        Real.exp_lt_exp.mpr (by linarith)
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    exact ⟨hshift, hpos, hlt⟩
  · -- 2. Exact ratio at V = -10 mV
    have hrep : betaHRepaired (-10) = 2 := by
      unfold betaHRepaired
      have : -((-10 : ℝ) + 10) / 5 = 0 := by norm_num
      rw [this, Real.exp_zero]; norm_num
    have hrat : betaHRepaired (-10) / betaHVerbatim (-10) = (1 + Real.exp 4) / 2 := by
      rw [hrep]
      unfold betaHVerbatim
      have : (-(-10 : ℝ) + 10) / 5 = 4 := by norm_num
      rw [this]
      have hne : 1 + Real.exp 4 ≠ 0 := by positivity
      field_simp [hne]; ring
    have hgt27 : (27 : ℝ) < betaHRepaired (-10) / betaHVerbatim (-10) := by
      rw [hrat]
      have hpow : ((65 : ℝ) / 24) ^ 4 ≤ (Real.exp 1) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) exp_one_ge 4
      have he4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he4] at hpow
      have hnum : (53 : ℝ) < ((65 : ℝ) / 24) ^ 4 := by norm_num
      linarith
    exact ⟨hrep, hrat, hgt27⟩
  · -- 3. Verbatim Erratum 4 (Equw)
    have hsing : alphaKRepaired (-35) = 5 * alphaKVerbatim (-35) := by
      simp [alphaKRepaired, alphaKVerbatim]; norm_num
    have hsub : ∀ V : ℝ, V < -35 →
        0 < alphaKVerbatim V ∧ 0 < alphaKRepaired V ∧
        alphaKVerbatim V / alphaKRepaired V < Real.exp (4 * (V + 35) / 5) := by
      intro V hV
      have hne : V ≠ -35 := hV.ne
      set u := -(V + 35) with hu_def
      have hu : 0 < u := by rw [hu_def]; linarith
      have hnum : 0 < -(32 : ℝ) / 1000 * (V + 35) := by linarith
      have hd1 : 0 < Real.exp u - 1 := by
        have := Real.one_lt_exp_iff.mpr hu; linarith
      have hd2 : 0 < Real.exp (u / 5) - 1 := by
        have := Real.one_lt_exp_iff.mpr (by linarith : 0 < u / 5); linarith
      have hkv : alphaKVerbatim V = (-(32 : ℝ) / 1000 * (V + 35)) / (Real.exp u - 1) := by
        simp [alphaKVerbatim, hne, hu_def]
      have hkr : alphaKRepaired V = (-(32 : ℝ) / 1000 * (V + 35)) / (Real.exp (u / 5) - 1) := by
        simp [alphaKRepaired, hne, hu_def]
      have hkv_pos : 0 < alphaKVerbatim V := by rw [hkv]; exact div_pos hnum hd1
      have hkr_pos : 0 < alphaKRepaired V := by rw [hkr]; exact div_pos hnum hd2
      have hratio : alphaKVerbatim V / alphaKRepaired V = (Real.exp (u / 5) - 1) / (Real.exp u - 1) := by
        rw [hkv, hkr]
        have hV35 : V + 35 ≠ 0 := by linarith
        field_simp [hV35, hd1.ne', hd2.ne']
      refine ⟨hkv_pos, hkr_pos, ?_⟩
      rw [hratio]
      have harg : 4 * (V + 35) / 5 = -(4 * u / 5) := by rw [hu_def]; ring
      rw [harg, Real.exp_neg (4 * u / 5)]
      have hgt1 : 1 < Real.exp (4 * u / 5) := Real.one_lt_exp_iff.mpr (by linarith)
      have hmul_eq : Real.exp (4 * u / 5) * Real.exp (u / 5) = Real.exp u := by
        rw [← Real.exp_add]; congr 1; ring
      rw [div_lt_iff₀ hd1, inv_mul_eq_div, lt_div_iff₀ (Real.exp_pos _)]
      nlinarith [hmul_eq]
    refine ⟨hsing, hsub, ?_⟩
    have hm70 := (hsub (-70) (by norm_num)).2.2
    have harg : 4 * ((-70 : ℝ) + 35) / 5 = -28 := by norm_num
    rw [harg] at hm70
    have he28 : (10 : ℝ) ^ 12 < Real.exp 28 := by
      have hbase : (27 : ℝ) / 10 ≤ Real.exp 1 := by linarith [exp_one_ge]
      have hpow : ((27 : ℝ) / 10) ^ 28 ≤ (Real.exp 1) ^ 28 :=
        pow_le_pow_left₀ (by norm_num) hbase 28
      have heeq : (Real.exp 1) ^ 28 = Real.exp 28 := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [heeq] at hpow
      have hnum : (10 : ℝ) ^ 12 < ((27 : ℝ) / 10) ^ 28 := by norm_num
      linarith
    have hinv : Real.exp (-28) < (1 : ℝ) / (10 : ℝ) ^ 12 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) he28
    linarith
  · -- 4. Critical-exponent scaling law Eq. (13)
    intro A Ic Δ hA hΔ
    have hpos_log : ∀ I < Ic, 0 < critTimeFire A Ic Δ I ∧
        Real.log (critTimeFire A Ic Δ I) = Real.log A - Δ * Real.log (Ic - I) := by
      intro I hI
      have hd : 0 < Ic - I := by linarith
      unfold critTimeFire
      constructor
      · exact mul_pos hA (Real.rpow_pos_of_pos hd (-Δ))
      · rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hd (-Δ)).ne', Real.log_rpow hd]
        ring
    refine ⟨hpos_log, ?_, ?_⟩
    · intro I1 hI1 I2 hI2 hlt
      have hd1 : 0 < Ic - I1 := by linarith [mem_Iio.mp hI1]
      have hd2 : 0 < Ic - I2 := by linarith [mem_Iio.mp hI2]
      have hsub_lt : Ic - I2 < Ic - I1 := by linarith
      unfold critTimeFire
      refine mul_lt_mul_of_pos_left ?_ hA
      rw [Real.rpow_neg hd1.le, Real.rpow_neg hd2.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hd2 Δ) (Real.rpow_lt_rpow hd2.le hsub_lt hΔ)
    · have hsub : Tendsto (fun I : ℝ => Ic - I) (𝓝[<] Ic) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun I : ℝ => Ic - I) := by fun_prop
          have h0 : Ic - Ic = 0 := sub_self Ic
          rw [← h0]
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with I hI
          exact sub_pos.mpr (mem_Iio.mp hI)
      have hlog : Tendsto (fun I : ℝ => Real.log (Ic - I)) (𝓝[<] Ic) atBot :=
        Real.tendsto_log_nhdsGT_zero.comp hsub
      have hneg : Tendsto (fun I : ℝ => Δ * (-Real.log (Ic - I))) (𝓝[<] Ic) atTop :=
        Tendsto.const_mul_atTop hΔ (tendsto_neg_atBot_atTop.comp hlog)
      have hexp : Tendsto (fun I : ℝ => Real.exp (Δ * (-Real.log (Ic - I)))) (𝓝[<] Ic) atTop :=
        Real.tendsto_exp_atTop.comp hneg
      have hmul : Tendsto (fun I : ℝ => A * Real.exp (Δ * (-Real.log (Ic - I)))) (𝓝[<] Ic) atTop :=
        Tendsto.const_mul_atTop hA hexp
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with I hI
      have hd : 0 < Ic - I := sub_pos.mpr (mem_Iio.mp hI)
      unfold critTimeFire
      rw [Real.rpow_def_of_pos hd]
      congr 2; ring
  · -- 5. Table 7 benchmarks, Eq. (14) periodic envelope, Eq. (15) mean-field & Tables 4/8 speedups
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [eifRheobase, witnessEIFTable12, witnessTable7]; norm_num
    · simp [witnessTable7]; norm_num
    · simp [witnessTable7]; norm_num
    · intro f0 t
      unfold periodicDrive
      have hlo := Real.neg_one_le_sin (2 * Real.pi * f0 * t)
      have hhi := Real.sin_le_one (2 * Real.pi * f0 * t)
      constructor <;> linarith
    · simp [eifRheobase, witnessEIFTable12]; norm_num
    · simp [witnessTable7]; norm_num
    · simp [networkMeanSynCond]; norm_num
    · norm_num
    · norm_num
    · norm_num

end

end BioProblems.ExponentialIFAdaptation
