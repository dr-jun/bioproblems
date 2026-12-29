import BioProblems.Statements.AstrocyteEdgeOfChaosLSM

/-!
# Formal Proofs for Astrocyte-Modulated Edge-of-Chaos Liquid State Machines

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
the verbatim published erratum in `Eq. (eq:207)` (`L177`) for Ivanov & Michmizos (2021,
`arXiv:2111.01760`).
-/

namespace BioProblems.AstrocyteEdgeOfChaosLSM

noncomputable section

open Finset

/-! ### Suite 1: LIF Membrane Equilibrium & Gaussian Spatial Connectivity Bounds (`L102, L109`) -/

theorem solution_lif_membrane_equilibrium_and_gaussian_connectivity_bounds :
    -- Subthreshold LIF equilibrium `-(1/tau_v) v + u = 0 <-> v = tau_v * u` (`L102`)
    (∀ tauV v u : ℝ, 0 < tauV → (-(1 / tauV) * v + u = 0 ↔ v = tauV * u)) ∧
    -- Spatial connection probability `P(i, j) = C * exp(-(D / lam)^2) in (0, C]` (`L109`),
    -- strictly decreasing in `D >= 0` for `C, lam > 0`
    (∀ C lam D1 D2 : ℝ, 0 < C → 0 < lam → 0 ≤ D1 → D1 < D2 →
      0 < spatialConnProb C D1 lam ∧
      spatialConnProb C D1 lam ≤ C ∧
      spatialConnProb C D2 lam < spatialConnProb C D1 lam) := by
  refine ⟨?_, ?_⟩
  · intro tauV v u htau
    have htau0 : tauV ≠ 0 := ne_of_gt htau
    constructor
    · intro h
      field_simp [htau0] at h
      linarith
    · intro h; rw [h]; field_simp [htau0]; ring
  · intro C lam D1 D2 hC hlam hD1 hlt
    unfold spatialConnProb
    have hex1_pos : 0 < Real.exp (-((D1 / lam) ^ 2)) := Real.exp_pos _
    have hex1_le : Real.exp (-((D1 / lam) ^ 2)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hsq : (D1 / lam) ^ 2 < (D2 / lam) ^ 2 := by
      have hd1 : 0 ≤ D1 / lam := div_nonneg hD1 (le_of_lt hlam)
      have hdiv : D1 / lam < D2 / lam := div_lt_div_of_pos_right hlt hlam
      nlinarith
    have hex_lt : Real.exp (-((D2 / lam) ^ 2)) < Real.exp (-((D1 / lam) ^ 2)) :=
      Real.exp_lt_exp.mpr (by linarith)
    exact ⟨mul_pos hC hex1_pos, by nlinarith, mul_lt_mul_of_pos_left hex_lt hC⟩

/-! ### Suite 2: STDP Trace Equilibrium & Balanced-Potentiation Condition (`L118-L126`) -/

theorem solution_stdp_trace_equilibrium_and_weight_balance_bounds :
    -- Mean-rate STDP trace equilibrium `-T_pre + a_+ r_pre = 0 <-> T_pre = a_+ r_pre` (`L122, L125`)
    -- and mean STDP drift `A_+ (a_+ r_pre) r_post - A_- (a_- r_post) r_pre = (A_+ a_+ - A_- a_-) r_pre r_post` (`L118`)
    (∀ Apos Aneg aPos aNeg rPre rPost : ℝ,
      Apos * (aPos * rPre) * rPost - Aneg * (aNeg * rPost) * rPre =
        (Apos * aPos - Aneg * aNeg) * (rPre * rPost)) ∧
    -- For positive firing rates `r_pre, r_post > 0`, depression dominates (`dw/dt < 0`) iff `A_+ a_+ < A_- a_-`
    (∀ Apos Aneg aPos aNeg rPre rPost : ℝ, 0 < rPre → 0 < rPost →
      (Apos * (aPos * rPre) * rPost - Aneg * (aNeg * rPost) * rPre < 0 ↔
        Apos * aPos < Aneg * aNeg)) := by
  refine ⟨fun _ _ _ _ _ _ => by ring, ?_⟩
  intro Apos Aneg aPos aNeg rPre rPost h1 h2
  have hr : 0 < rPre * rPost := mul_pos h1 h2
  have hfac : Apos * (aPos * rPre) * rPost - Aneg * (aNeg * rPost) * rPre =
      (Apos * aPos - Aneg * aNeg) * (rPre * rPost) := by ring
  rw [hfac, mul_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · linarith
  · intro hlt; exact Or.inr ⟨by linarith, hr⟩

/-! ### Suite 3: LIM Astrocyte Critical Branching Fixed Point (`Eqs. eq:lim_astro, eq:bf_proxy`, L133-L137) -/

theorem solution_lim_astrocyte_critical_branching_fixed_point :
    -- For `w_astro > 0`, `r_inp > 0`:
    -- (1) `A_-^{astro,*} = b_astro <-> r_liq = r_inp <-> BF_proxy = 1` (criticality!)
    -- (2) Supercritical (`BF_proxy > 1`) implies `A_-^{astro,*} > b_astro` (elevated LTD restores criticality)
    -- (3) Subcritical (`BF_proxy < 1`) implies `A_-^{astro,*} < b_astro` (reduced LTD increases activity)
    ∀ wAstro rLiq rInp bAstro : ℝ, 0 < wAstro → 0 < rInp →
      (astroEquilibrium wAstro rLiq rInp bAstro = bAstro ↔ bfProxy rLiq rInp = 1) ∧
      (bAstro < astroEquilibrium wAstro rLiq rInp bAstro ↔ 1 < bfProxy rLiq rInp) ∧
      (astroEquilibrium wAstro rLiq rInp bAstro < bAstro ↔ bfProxy rLiq rInp < 1) := by
  intro wAstro rLiq rInp bAstro hw hr
  unfold astroEquilibrium bfProxy
  have hdiv_eq : rLiq / rInp = 1 ↔ rLiq = rInp := div_eq_one_iff_eq (ne_of_gt hr)
  have hdiv_gt : 1 < rLiq / rInp ↔ rInp < rLiq := one_lt_div hr
  have hdiv_lt : rLiq / rInp < 1 ↔ rLiq < rInp := div_lt_one hr
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiv_eq]
    constructor
    · intro h; have : wAstro * (rLiq - rInp) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    · intro h; rw [h]; ring
  · rw [hdiv_gt]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  · rw [hdiv_lt]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith

/-! ### Suite 4: Edge-of-Chaos E/I Balance & Spike Autocorrelation Nonnegativity (`L394, L398, L405`) -/

theorem solution_edge_of_chaos_ei_ratio_and_spike_autocorrelation_bounds :
    -- Weight balance `W_{E/I} in [-1, 1]` and `W_{E/I} = 0 <-> n_pos = n_neg` (`L394`)
    (∀ nPos nNeg : ℝ, 0 ≤ nPos → 0 ≤ nNeg → 0 < nPos + nNeg →
      -1 ≤ weightBalanceEI nPos nNeg ∧ weightBalanceEI nPos nNeg ≤ 1 ∧
      (weightBalanceEI nPos nNeg = 0 ↔ nPos = nNeg)) ∧
    -- Firing E/I metric `f_{E/I} = |f_e - f_i| / f_l >= 0` (`L398`) and binary spike autocorrelation `in [0, 1]` (`L405`)
    (∀ fe fi fl : ℝ, 0 < fl → 0 ≤ |fe - fi| / fl) ∧
    (∀ {N T : ℕ} (s1 s2 : Fin N → Fin T → ℝ), 0 < N → 0 < T →
      (∀ i t, 0 ≤ s1 i t ∧ s1 i t ≤ 1) → (∀ i t, 0 ≤ s2 i t ∧ s2 i t ≤ 1) →
      let A := (∑ i : Fin N, ∑ t : Fin T, s1 i t * s2 i t) / ((N : ℝ) * (T : ℝ))
      0 ≤ A ∧ A ≤ 1) := by
  refine ⟨?_, fun fe fi fl hfl => div_nonneg (abs_nonneg _) (le_of_lt hfl), ?_⟩
  · intro nPos nNeg hp hn hsum
    unfold weightBalanceEI
    refine ⟨(le_div_iff₀ hsum).mpr (by linarith), (div_le_one hsum).mpr (by linarith), ?_⟩
    rw [div_eq_zero_iff]
    constructor
    · rintro (h | h) <;> linarith
    · intro h; left; linarith
  · intro N T s1 s2 hN hT hs1 hs2
    dsimp only
    have hNT : (0 : ℝ) < (N : ℝ) * (T : ℝ) := mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hT)
    have hnn : 0 ≤ ∑ i : Fin N, ∑ t : Fin T, s1 i t * s2 i t :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun t _ =>
        mul_nonneg (hs1 i t).1 (hs2 i t).1
    have hle : ∑ i : Fin N, ∑ t : Fin T, s1 i t * s2 i t ≤ (N : ℝ) * (T : ℝ) := by
      calc ∑ i : Fin N, ∑ t : Fin T, s1 i t * s2 i t
          ≤ ∑ _i : Fin N, ∑ _t : Fin T, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun t _ => by
              nlinarith [(hs1 i t).1, (hs1 i t).2, (hs2 i t).1, (hs2 i t).2]
        _ = (N : ℝ) * (T : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ⟨div_nonneg hnn (le_of_lt hNT), (div_le_one hNT).mpr hle⟩

/-! ### Suite 5: Verbatim Published Erratum in `Eq. (eq:207)` (`L177`) Missing Parentheses in BCE Loss -/

theorem solution_verbatim_erratum_bce_loss_missing_parentheses_sign_flip :
    -- True BCE loss is strictly positive for all `y in {0, 1}` and `yHat in (0, 1)`,
    -- whereas verbatim printed `L177` (missing parentheses after `-1/m sum`) flips the sign of
    -- `(1 - y) log(1 - yHat)`, yielding STRICTLY NEGATIVE loss at `y = 0` for EVERY `yHat in (0, 1)`,
    -- with exact gap `bceTrue - bcePrintedSingle = -2 (1 - y) log(1 - yHat)`!
    (∀ y yHat : ℝ, 0 < yHat → yHat < 1 →
      bceTrue y yHat - bcePrintedSingle y yHat = -2 * (1 - y) * Real.log (1 - yHat)) ∧
    (∀ yHat : ℝ, 0 < yHat → yHat < 1 →
      0 < bceTrue 0 yHat ∧ bcePrintedSingle 0 yHat < 0 ∧
      bcePrintedSingle 0 yHat = -(bceTrue 0 yHat)) ∧
    -- Furthermore, as `yHat -> 1` (wrong prediction for `y = 0`), printed loss diverges to `-infty` (unbounded below!)
    (∀ M : ℝ, ∃ yHat : ℝ, 0 < yHat ∧ yHat < 1 ∧ bcePrintedSingle 0 yHat < M) := by
  refine ⟨fun _ _ _ _ => by unfold bceTrue bcePrintedSingle; ring, ?_, ?_⟩
  · intro yHat h0 h1
    unfold bceTrue bcePrintedSingle
    have hlog : Real.log (1 - yHat) < 0 := Real.log_neg (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, by ring⟩
  · intro M
    -- Choose `1 - yHat = min (1 / 2) (exp (M - 1))`, so `log(1 - yHat) <= M - 1 < M`
    set eps := min (1 / 2) (Real.exp (M - 1))
    have he0 : 0 < eps := lt_min (by norm_num) (Real.exp_pos _)
    have he1 : eps < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨1 - eps, by linarith, by linarith, ?_⟩
    unfold bcePrintedSingle
    have hsub : 1 - (1 - eps) = eps := by ring
    rw [zero_mul, neg_zero, zero_add, sub_zero, one_mul, hsub]
    have hle : Real.log eps ≤ M - 1 := by
      calc Real.log eps ≤ Real.log (Real.exp (M - 1)) := Real.log_le_log he0 (min_le_right _ _)
        _ = M - 1 := Real.log_exp (M - 1)
    linarith

end

end BioProblems.AstrocyteEdgeOfChaosLSM
