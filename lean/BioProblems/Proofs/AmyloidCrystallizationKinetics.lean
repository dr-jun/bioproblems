import BioProblems.Statements.AmyloidCrystallizationKinetics

/-!
# Formal Proofs for A Generic Crystallization-Like Model of Amyloid Fibril Formation

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical suites covering all
20 display equations (`Eqs. 1-20`) and all 5 verbatim-verified published mathematical/scientific
errata (audited directly against `PMC3436372.html`, `FD1.jpg`-`FD20.jpg`, and `fig1.jpg`,
`fig3.jpg`, `fig4.jpg`, `fig5.jpg`) for:

Rosa Crespo, Fernando A. Rocha, Ana M. Damas & Pedro M. Martins (2012),
*A Generic Crystallization-like Model That Describes the Kinetics of Amyloid Fibril Formation*,
*Journal of Biological Chemistry* 287(36), 30585-30594,
DOI:10.1074/jbc.M112.375345, PMID:22767606, PMCID:PMC3436372.

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.AmyloidCrystallizationKinetics

noncomputable section

open Finset

/-! ### Auxiliary Analytical Helpers -/

private lemma log_one_add_lt_self {u : ℝ} (hu : 0 < u) :
    Real.log (1 + u) < u := by
  have hpos : 0 < 1 + u := by linarith
  have hne : 1 + u ≠ 1 := by linarith
  have h := Real.log_lt_sub_one_of_pos hpos hne
  linarith

private lemma div_one_add_lt_log_one_add {u : ℝ} (hu : 0 < u) :
    u / (1 + u) < Real.log (1 + u) := by
  have h1u : 0 < 1 + u := by linarith
  have hinv_pos : 0 < (1 + u)⁻¹ := inv_pos.mpr h1u
  have hinv_ne : (1 + u)⁻¹ ≠ 1 := by
    intro heq
    have : 1 + u = 1 := by
      have := congrArg Inv.inv heq
      simpa using this
    linarith
  have h := Real.log_lt_sub_one_of_pos hinv_pos hinv_ne
  rw [Real.log_inv] at h
  have hsub : (1 + u)⁻¹ - 1 = -(u / (1 + u)) := by
    field_simp [ne_of_gt h1u]
    ring
  linarith

private lemma two_mul_lt_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * u < Real.log ((1 + u) / (1 - u)) := by
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (1 / (1 + x) + 1 / (1 - x) - 2) x := by
    intro x hx
    have h1x : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have hmx : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 + y) 1 x :=
        (hasDerivAt_id x).const_add (1 : ℝ)
      simpa [one_div] using ha.log h1x
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-(1 / (1 - x))) x := by
      have ha : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      have hl := ha.log hmx
      refine hl.congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hall := (h1.fun_sub h2).fun_sub h3
    refine hall.congr_deriv ?_
    ring
  have hcont : ContinuousOn g (Set.Icc 0 u) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo 0 u, HasDerivAt g (1 / (1 + x) + 1 / (1 - x) - 2) x :=
    fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun x => 1 / (1 + x) + 1 / (1 - x) - 2) hu0 hcont hdiff
  have hc0 : 0 < c := hc.1
  have hc1 : c < 1 := lt_trans hc.2 hu1
  have hpos_d : 0 < 1 / (1 + c) + 1 / (1 - c) - 2 := by
    have h1c : 0 < 1 + c := by linarith
    have hmc : 0 < 1 - c := by linarith
    have hrew : 1 / (1 + c) + 1 / (1 - c) - 2 = 2 * c ^ 2 / ((1 + c) * (1 - c)) := by
      field_simp [ne_of_gt h1c, ne_of_gt hmc]
      ring
    rw [hrew]
    positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hgu : 0 < g u := by
    have hsub : (g u - g 0) / (u - 0) > 0 := by linarith
    rw [hg0, sub_zero, sub_zero] at hsub
    exact (div_pos_iff_of_pos_right hu0).mp hsub
  have hlog_eq : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [g] at hgu
  linarith

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) :
    Real.exp x ≤ 1 / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  have h := Real.add_one_le_exp (-x)
  have hneg : 1 - x ≤ (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hneg (le_of_lt (Real.exp_pos x))
  rw [mul_inv_cancel₀ (ne_of_gt (Real.exp_pos x))] at hmul
  rw [le_div_iff₀ h1x]
  linarith

private lemma exp_one_lt_272 : Real.exp 1 < (272 : ℝ) / 100 := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_nat_lt_pow_272 (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (n : ℝ) < ((272 : ℝ) / 100) ^ n := by
  have h1 : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [h1]
  exact pow_lt_pow_left₀ exp_one_lt_272 (le_of_lt (Real.exp_pos 1)) (by omega)

private lemma seeded_denom_pos {ka kb α0 t : ℝ} (hka : 0 < ka) (hkb : 0 < kb)
    (hα0 : 0 ≤ α0) (ht : 0 ≤ t) :
    0 < ((kb + α0) / (1 + α0)) * (Real.exp (ka * t * (1 + α0)) - 1) + 1 := by
  have h1a : 0 < 1 + α0 := by linarith
  have hcoeff : 0 < (kb + α0) / (1 + α0) := div_pos (by linarith) h1a
  have harg : 0 ≤ ka * t * (1 + α0) := by positivity
  have hexp : 1 ≤ Real.exp (ka * t * (1 + α0)) := Real.one_le_exp harg
  nlinarith

private lemma hasDerivAt_clmSeededSol {ka kb α0 t : ℝ} (hka : 0 < ka) (hkb : 0 < kb)
    (hα0 : 0 ≤ α0) (ht : 0 ≤ t) :
    HasDerivAt (clmSeededSol ka kb α0)
      (clmRHS ka kb α0 (clmSeededSol ka kb α0 t)) t := by
  set c : ℝ := (kb + α0) / (1 + α0)
  set r : ℝ := ka * (1 + α0)
  set D : ℝ → ℝ := fun x => c * (Real.exp (ka * x * (1 + α0)) - 1) + 1
  have hDpos : 0 < D t := seeded_denom_pos hka hkb hα0 ht
  have hDne : D t ≠ 0 := ne_of_gt hDpos
  have h1a : 1 + α0 ≠ 0 := by linarith
  have harg : HasDerivAt (fun x : ℝ => ka * x * (1 + α0)) r t := by
    have h1 : HasDerivAt (fun x : ℝ => ka * x) ka t := by
      simpa using (hasDerivAt_id t).const_mul ka
    have h2 : HasDerivAt (fun x : ℝ => ka * x * (1 + α0)) (ka * (1 + α0)) t :=
      h1.mul_const (1 + α0)
    exact h2
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (ka * x * (1 + α0)))
      (Real.exp (ka * t * (1 + α0)) * r) t := harg.exp
  have hD : HasDerivAt D (c * (Real.exp (ka * t * (1 + α0)) * r)) t := by
    have hsub : HasDerivAt (fun x : ℝ => Real.exp (ka * x * (1 + α0)) - 1)
        (Real.exp (ka * t * (1 + α0)) * r) t :=
      hexp.sub_const (1 : ℝ)
    have hmul : HasDerivAt (fun x : ℝ => c * (Real.exp (ka * x * (1 + α0)) - 1))
        (c * (Real.exp (ka * t * (1 + α0)) * r)) t := hsub.const_mul c
    exact hmul.add_const (1 : ℝ)
  have hinv : HasDerivAt (fun x : ℝ => 1 / D x)
      (-(c * (Real.exp (ka * t * (1 + α0)) * r)) / (D t) ^ 2) t := by
    have hi := hD.fun_inv hDne
    have hfun : (fun x : ℝ => (D x)⁻¹) = (fun x : ℝ => 1 / D x) := by
      funext x; rw [one_div]
    rw [hfun] at hi
    exact hi
  have hsol : HasDerivAt (fun x : ℝ => 1 - 1 / D x)
      (0 - -(c * (Real.exp (ka * t * (1 + α0)) * r)) / (D t) ^ 2) t :=
    (hasDerivAt_const t (1 : ℝ)).fun_sub hinv
  have hfun_eq : (fun x : ℝ => 1 - 1 / D x) = clmSeededSol ka kb α0 := by
    funext x; rfl
  rw [hfun_eq] at hsol
  refine hsol.congr_deriv ?_
  unfold clmRHS clmSeededSol
  dsimp only [D, c, r] at hDne ⊢
  set E : ℝ := Real.exp (ka * t * (1 + α0))
  set numD : ℝ := 1 - kb + (kb + α0) * E
  have hD_rew : (kb + α0) / (1 + α0) * (E - 1) + 1 = numD / (1 + α0) := by
    dsimp only [numD]
    field_simp [h1a]
    ring
  have hnumD_ne : numD ≠ 0 := by
    intro h0
    apply hDne
    rw [hD_rew, h0, zero_div]
  rw [hD_rew]
  field_simp [h1a, hnumD_ne]
  dsimp only [numD]
  ring

private lemma hasDerivAt_clmMasterCurve {kb : ℝ} (hkb : 0 < kb) :
    HasDerivAt clmMasterCurve (clmMasterCurveDeriv kb) kb := by
  have hkb_ne : kb ≠ 0 := ne_of_gt hkb
  have hu_pos : 0 < 1 / kb + 1 := by positivity
  have hu_ne : 1 / kb + 1 ≠ 0 := ne_of_gt hu_pos
  have hlin : HasDerivAt (fun x : ℝ => x + 1) 1 kb :=
    (hasDerivAt_id kb).add_const (1 : ℝ)
  have hinv : HasDerivAt (fun x : ℝ => 1 / x + 1) (-(1 / kb ^ 2)) kb := by
    have hi : HasDerivAt (fun x : ℝ => x⁻¹) (-(kb ^ 2)⁻¹) kb := hasDerivAt_inv hkb_ne
    have hadd : HasDerivAt (fun x : ℝ => x⁻¹ + 1) (-(kb ^ 2)⁻¹) kb := hi.add_const (1 : ℝ)
    have hfun : (fun x : ℝ => x⁻¹ + 1) = (fun x : ℝ => 1 / x + 1) := by
      funext x; rw [one_div]
    rw [hfun] at hadd
    refine hadd.congr_deriv ?_
    field_simp [hkb_ne]
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 / x + 1))
      (-(1 / kb ^ 2) / (1 / kb + 1)) kb := hinv.log hu_ne
  have hprod := hlin.fun_mul hlog
  have hscaled := hprod.const_mul ((1 : ℝ) / 4)
  have hfun_eq : (fun x : ℝ => (1 : ℝ) / 4 * ((x + 1) * Real.log (1 / x + 1))) = clmMasterCurve := by
    funext x; unfold clmMasterCurve; ring
  rw [hfun_eq] at hscaled
  refine hscaled.congr_deriv ?_
  unfold clmMasterCurveDeriv
  field_simp [hkb_ne, hu_ne]
  ring

private lemma clmMasterCurve_strictAnti {kb1 kb2 : ℝ} (h1 : 0 < kb1) (hlt : kb1 < kb2) :
    clmMasterCurve kb2 < clmMasterCurve kb1 := by
  have hderiv : ∀ x ∈ Set.Icc kb1 kb2, HasDerivAt clmMasterCurve (clmMasterCurveDeriv x) x :=
    fun x hx => hasDerivAt_clmMasterCurve (lt_of_lt_of_le h1 hx.1)
  have hcont : ContinuousOn clmMasterCurve (Set.Icc kb1 kb2) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo kb1 kb2, HasDerivAt clmMasterCurve (clmMasterCurveDeriv x) x :=
    fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope clmMasterCurve clmMasterCurveDeriv
    hlt hcont hdiff
  have hc_pos : 0 < c := lt_trans h1 hc.1
  have hneg : clmMasterCurveDeriv c < 0 := by
    unfold clmMasterCurveDeriv
    have hlog := log_one_add_lt_self (div_pos zero_lt_one hc_pos)
    have hrew : 1 / c + 1 = 1 + 1 / c := by ring
    rw [hrew]
    linarith
  have hsub_pos : 0 < kb2 - kb1 := sub_pos.mpr hlt
  have hq_neg : (clmMasterCurve kb2 - clmMasterCurve kb1) / (kb2 - kb1) < 0 := by linarith
  have hnum_neg : clmMasterCurve kb2 - clmMasterCurve kb1 < 0 :=
    (div_neg_iff.mp hq_neg).elim (fun h => absurd h.2 (not_lt.mpr (le_of_lt hsub_pos))) (fun h => h.1)
  linarith

/-! ### Theorem Suite 1: Supersaturation Thermodynamics, Critical Nucleus & Verbatim Erratum 5a -/

/-- **Suite 1 (`Eqs. 1, 4-8, 12`, Verbatim Erratum 5a)**:
    Proves the exact mass-balance supersaturation identity `sigma = sigma_0 (1 - alpha)` (Eq. 6),
    finite equilibrium solubility `C(1) = C* > 0` (avoiding the Finke-Watzky `C_inf = 0` paradox),
    strict positivity, monotonicity, and linear upper bound `0 < Delta mu(sigma) < k T sigma` for
    ideal chemical potential (Eq. 4), strict decrease of critical nucleus size `n*(sigma)` with
    supersaturation (Eq. 7, formalizing the CNT tension observed for M-TTR in Fig. 5B), and
    **Verbatim Erratum 5a** (proving that combining unfrozen Eq. 7 with Eq. 8 in Eq. 12 yields a
    strict positive uniform lower floor `A V nu M_r / (N_A (k T)^2) > 0` for all `sigma > 0`,
    violating phase equilibrium `dm/dt = 0` at `sigma -> 0+` unless `n*` is frozen to `nbar*`). -/
theorem solution_supersaturation_thermodynamics_and_equilibrium_paradox :
    (∀ C0 Cstar C V : ℝ, 0 < Cstar → 0 < V → Cstar < C0 →
      let dmT := V * (C0 - Cstar)
      let dm := V * (C0 - C)
      let α := conversionFraction dm dmT
      supersaturation C Cstar = supersaturation C0 Cstar * (1 - α) ∧
      dissolvedConc C0 Cstar α = C) ∧
    (∀ C0 Cstar α : ℝ, 0 < Cstar → Cstar < C0 →
      dissolvedConc C0 Cstar 0 = C0 ∧
      dissolvedConc C0 Cstar 1 = Cstar ∧
      (0 ≤ α → α < 1 → Cstar < dissolvedConc C0 Cstar α ∧ dissolvedConc C0 Cstar α ≤ C0)) ∧
    (∀ kB T σ C Cstar : ℝ, 0 < kB → 0 < T → 0 < σ → 0 < Cstar →
      idealChemPotential kB T 0 = 0 ∧
      0 < idealChemPotential kB T σ ∧
      idealChemPotential kB T σ < kB * T * σ ∧
      (Cstar < C →
        idealChemPotential kB T (supersaturation C Cstar) = chemPotentialDrive kB T C Cstar)) ∧
    (∀ kB T ν σ1 σ2 : ℝ, 0 < kB → 0 < T → 0 < ν → 0 < σ1 → σ1 < σ2 →
      idealChemPotential kB T σ1 < idealChemPotential kB T σ2 ∧
      1 < criticalNucleusSize ν (idealChemPotential kB T σ1) ∧
      criticalNucleusSize ν (idealChemPotential kB T σ2) <
        criticalNucleusSize ν (idealChemPotential kB T σ1)) ∧
    (∀ A V ν Mr NA kB T σ : ℝ,
      0 < A → 0 < V → 0 < ν → 0 < Mr → 0 < NA → 0 < kB → 0 < T → 0 < σ →
      A * V * ν * Mr / (NA * (kB * T) ^ 2) <
        unfrozenNucleationMassRate A V ν Mr NA kB T σ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro C0 Cstar C V hCs hV hC0
    dsimp only
    unfold conversionFraction supersaturation dissolvedConc
    have hCs_ne : Cstar ≠ 0 := ne_of_gt hCs
    have hV_ne : V ≠ 0 := ne_of_gt hV
    have hdiff_ne : C0 - Cstar ≠ 0 := ne_of_gt (sub_pos.mpr hC0)
    constructor
    · field_simp [hCs_ne, hV_ne, hdiff_ne]
      ring
    · field_simp [hV_ne, hdiff_ne]
      ring
  · intro C0 Cstar α _ hC0
    unfold dissolvedConc
    refine ⟨by ring, by ring, ?_⟩
    intro hα0 hα1
    constructor <;> nlinarith
  · intro kB T σ C Cstar hkB hT hσ hCs
    unfold idealChemPotential chemPotentialDrive supersaturation
    refine ⟨by simp, ?_, ?_, ?_⟩
    · have hlog : 0 < Real.log (1 + σ) := Real.log_pos (by linarith)
      positivity
    · have hlog : Real.log (1 + σ) < σ := log_one_add_lt_self hσ
      have hkT : 0 < kB * T := mul_pos hkB hT
      have hmul := mul_lt_mul_of_pos_left hlog hkT
      linarith
    · intro hC
      have hCs_ne : Cstar ≠ 0 := ne_of_gt hCs
      have harg : 1 + (C - Cstar) / Cstar = C / Cstar := by
        field_simp [hCs_ne]
        ring
      rw [harg]
  · intro kB T ν σ1 σ2 hkB hT hν hσ1 hlt
    have hkT : 0 < kB * T := mul_pos hkB hT
    have hdmu1 : 0 < idealChemPotential kB T σ1 := by
      unfold idealChemPotential
      have hl : 0 < Real.log (1 + σ1) := Real.log_pos (by linarith)
      positivity
    have hdmu_lt : idealChemPotential kB T σ1 < idealChemPotential kB T σ2 := by
      unfold idealChemPotential
      have hlog_lt : Real.log (1 + σ1) < Real.log (1 + σ2) :=
        Real.log_lt_log (by linarith) (by linarith)
      have hmul := mul_lt_mul_of_pos_left hlog_lt hkT
      linarith
    refine ⟨hdmu_lt, ?_, ?_⟩
    · unfold criticalNucleusSize
      have : 0 < ν / (idealChemPotential kB T σ1) ^ 2 := by positivity
      linarith
    · unfold criticalNucleusSize
      have hsq1 : 0 < (idealChemPotential kB T σ1) ^ 2 := by positivity
      have hsq_lt : (idealChemPotential kB T σ1) ^ 2 < (idealChemPotential kB T σ2) ^ 2 :=
        sq_lt_sq' (by linarith) hdmu_lt
      have hdiv := div_lt_div_of_pos_left hν hsq1 hsq_lt
      linarith
  · intro A V ν Mr NA kB T σ hA hV hν hMr hNA hkB hT hσ
    unfold unfrozenNucleationMassRate nucleationRate criticalNucleusSize idealChemPotential
    have hlog_pos : 0 < Real.log (1 + σ) := Real.log_pos (by linarith)
    have hlog_lt : Real.log (1 + σ) < σ := log_one_add_lt_self hσ
    have hkT : 0 < kB * T := mul_pos hkB hT
    have hdmu_pos : 0 < kB * T * Real.log (1 + σ) := mul_pos hkT hlog_pos
    have hdmu_lt : kB * T * Real.log (1 + σ) < kB * T * σ := by
      have := mul_lt_mul_of_pos_left hlog_lt hkT
      linarith
    have hsq_pos : 0 < (kB * T * Real.log (1 + σ)) ^ 2 := by positivity
    have hsq_lt : (kB * T * Real.log (1 + σ)) ^ 2 < (kB * T * σ) ^ 2 :=
      sq_lt_sq' (by linarith) hdmu_lt
    have hfrac_gt : ν / (kB * T * σ) ^ 2 < ν / (kB * T * Real.log (1 + σ)) ^ 2 :=
      div_lt_div_of_pos_left hν hsq_pos hsq_lt
    have hplus1 : ν / (kB * T * σ) ^ 2 < ν / (kB * T * Real.log (1 + σ)) ^ 2 + 1 := by linarith
    have hpref_pos : 0 < A * σ ^ 2 * V * (Mr / NA) := by positivity
    have hmul := mul_lt_mul_of_pos_left hplus1 hpref_pos
    have hsimp : A * σ ^ 2 * V * (Mr / NA) * (ν / (kB * T * σ) ^ 2) =
        A * V * ν * Mr / (NA * (kB * T) ^ 2) := by
      have hσ_ne : σ ≠ 0 := ne_of_gt hσ
      have hNA_ne : NA ≠ 0 := ne_of_gt hNA
      have hkT_ne : kB * T ≠ 0 := ne_of_gt hkT
      field_simp [hσ_ne, hNA_ne, hkT_ne]
    have hrhs_eq :
        A * σ ^ 2 * V * (Mr / NA) * (ν / (kB * T * Real.log (1 + σ)) ^ 2 + 1) =
          A * σ ^ 2 * V * (ν / (kB * T * Real.log (1 + σ)) ^ 2 + 1) * (Mr / NA) := by ring
    linarith

/-! ### Theorem Suite 2: Fibril Mass Balance, Fragmentation Invariance & CLM ODE Derivation -/

/-- **Suite 2 (`Eqs. 9-15`)**:
    Proves the exact collapse of size-dependent elongation to total fibril mass (Eqs. 9-12),
    exact **fragmentation invariance** under arbitrary multi-piece fibril scission (`sum L_j = L_0`),
    exact algebraic derivation of the dimensionless CLM ODE (Eq. 13) from Eq. 12 with `k_a` (Eq. 14)
    and `k_b` (Eq. 15), strict positivity on `[0, 1)`, equilibrium at `alpha = 1`, and the exact
    seeding boost ratio `v_0(alpha_0) / v_0(0) = 1 + alpha_0 / k_b` quantifying why `beta2m`
    (`k_b = 1.6e-10`) accelerates by `> 6 * 10^7` at `1%` seed while `M-TTR` (`k_b = 1.95`)
    accelerates by `< 1%`. -/
theorem solution_fibril_mass_balance_fragmentation_invariance_and_clm_ode :
    (∀ {ι : Type*} (S : Finset ι) (aRho kg σ : ℝ) (n L : ι → ℝ),
      totalElongationMassRate S aRho kg σ n L = kg * σ * totalFibrilMass S aRho n L) ∧
    (∀ {ι : Type*} (F : Finset ι) (aRho kg σ n0 L0 : ℝ) (Lfrag : ι → ℝ),
      (∑ j ∈ F, Lfrag j = L0) →
      totalFibrilMass F aRho (fun _ => n0) Lfrag = aRho * (n0 * L0) ∧
      totalElongationMassRate F aRho kg σ (fun _ => n0) Lfrag =
        aRho * (n0 * elongationRate kg σ L0)) ∧
    (∀ A V nbar Mr NA Cstar C0 kg m0 α : ℝ,
      0 < V → 0 < Cstar → Cstar < C0 → 0 < NA → 0 < kg →
      let dmT := V * (C0 - Cstar)
      let σ0 := supersaturation C0 Cstar
      let σ := σ0 * (1 - α)
      let m := m0 + α * dmT
      let α0 := m0 / dmT
      let ka := clmKa kg σ0
      let kb := clmKb A nbar Mr NA Cstar kg
      clmMassRate A V nbar Mr NA kg σ m / dmT = clmRHS ka kb α0 α) ∧
    (∀ ka kb α0 α : ℝ, 0 < ka → 0 < kb → 0 ≤ α0 →
      clmRHS ka kb α0 1 = 0 ∧
      clmRHS ka kb α0 0 = ka * (kb + α0) ∧
      (0 ≤ α → α < 1 → 0 < clmRHS ka kb α0 α) ∧
      clmRHS ka kb α0 0 / clmRHS ka kb 0 0 = 1 + α0 / kb) ∧
    ((6 : ℝ) * 10 ^ 7 <
        clmRHS witnessCrespo2012.beta2mFig3Ka_invH witnessCrespo2012.beta2mFig3Kb ((1 : ℝ) / 100) 0 /
        clmRHS witnessCrespo2012.beta2mFig3Ka_invH witnessCrespo2012.beta2mFig3Kb 0 0 ∧
      clmRHS witnessCrespo2012.mttrFig5bRefKa_invS witnessCrespo2012.mttrFig5bRefKb ((1 : ℝ) / 100) 0 /
        clmRHS witnessCrespo2012.mttrFig5bRefKa_invS witnessCrespo2012.mttrFig5bRefKb 0 0 <
        (101 : ℝ) / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ι S aRho kg σ n L
    unfold totalElongationMassRate totalFibrilMass elongationRate
    have hsum :
        ∑ i ∈ S, n i * (kg * σ * L i) = kg * σ * ∑ i ∈ S, n i * L i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring
  · intro ι F aRho kg σ n0 L0 Lfrag hsumL
    unfold totalFibrilMass totalElongationMassRate elongationRate
    constructor
    · rw [← Finset.mul_sum, hsumL]
    · have hs : ∑ j ∈ F, n0 * (kg * σ * Lfrag j) = n0 * (kg * σ * ∑ j ∈ F, Lfrag j) := by
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hs, hsumL]
  · intro A V nbar Mr NA Cstar C0 kg m0 α hV hCs hC0 hNA hkg
    dsimp only
    unfold clmMassRate clmRHS clmKa clmKb supersaturation
    have hV_ne : V ≠ 0 := ne_of_gt hV
    have hCs_ne : Cstar ≠ 0 := ne_of_gt hCs
    have hdiff_ne : C0 - Cstar ≠ 0 := ne_of_gt (sub_pos.mpr hC0)
    have hNA_ne : NA ≠ 0 := ne_of_gt hNA
    have hkg_ne : kg ≠ 0 := ne_of_gt hkg
    field_simp [hV_ne, hCs_ne, hdiff_ne, hNA_ne, hkg_ne]
    ring
  · intro ka kb α0 α hka hkb hα0
    unfold clmRHS
    refine ⟨by ring, by ring, ?_, ?_⟩
    · intro hα_nn hα_lt
      have h1 : 0 < 1 - α := sub_pos.mpr hα_lt
      have h2 : 0 < kb * (1 - α) + α + α0 := by nlinarith
      positivity
    · have hka_ne : ka ≠ 0 := ne_of_gt hka
      have hkb_ne : kb ≠ 0 := ne_of_gt hkb
      field_simp [hka_ne, hkb_ne]
      ring
  · unfold clmRHS witnessCrespo2012
    constructor <;> norm_num

/-! ### Theorem Suite 3: Exact Seeded & Unseeded Analytical Solutions & Gauge Equivalence -/

/-- **Suite 3 (`Eqs. 13, 16-18`)**:
    Proves via exact `HasDerivAt` that Eq. (16) solves the seeded CLM ODE Eq. (13) with
    `alpha(0) = 0` and Eq. (17) solves the unseeded ODE, establishes strict range `0 <= alpha < 1`
    and strict monotonicity on `[0, infty)`, proves the exact **seeded-to-unseeded gauge
    equivalence** `alpha_seeded(t; k_a, k_b, alpha_0) = alpha_unseeded(t; k_a^eff, k_b^eff)`
    (showing structural non-identifiability from a single trajectory, opposite shift directions of
    `k_b^eff` for `k_b < 1` vs. `k_b > 1`, and strict half-time acceleration for all `k_b > 0`),
    and proves exact `p`-quantile inversion `clmQuantileTime` recovering `t_50` and `t_95`. -/
theorem solution_exact_clm_seeded_and_unseeded_solutions :
    (∀ ka kb α0 t : ℝ, 0 < ka → 0 < kb → 0 ≤ α0 → 0 ≤ t →
      HasDerivAt (clmSeededSol ka kb α0)
        (clmRHS ka kb α0 (clmSeededSol ka kb α0 t)) t ∧
      clmSeededSol ka kb α0 0 = 0 ∧
      0 ≤ clmSeededSol ka kb α0 t ∧
      clmSeededSol ka kb α0 t < 1 ∧
      0 < clmRHS ka kb α0 (clmSeededSol ka kb α0 t)) ∧
    (∀ ka kb t : ℝ, 0 < ka → 0 < kb → 0 ≤ t →
      clmSeededSol ka kb 0 t = clmUnseededSol ka kb t ∧
      HasDerivAt (clmUnseededSol ka kb)
        (clmRHS ka kb 0 (clmUnseededSol ka kb t)) t ∧
      clmUnseededSol ka kb 0 = 0) ∧
    (∀ ka kb t1 t2 : ℝ, 0 < ka → 0 < kb → 0 ≤ t1 → t1 < t2 →
      clmUnseededSol ka kb t1 < clmUnseededSol ka kb t2) ∧
    (∀ ka kb α0 t : ℝ, 0 < ka → 0 < kb → 0 ≤ α0 →
      clmSeededSol ka kb α0 t =
        clmUnseededSol (seededEffKa ka α0) (seededEffKb kb α0) t) ∧
    (∀ ka kb α0 : ℝ, 0 < ka → 0 < kb → 0 < α0 →
      (kb < 1 → kb < seededEffKb kb α0 ∧ seededEffKb kb α0 < 1) ∧
      (kb = 1 → seededEffKb kb α0 = 1) ∧
      (1 < kb → 1 < seededEffKb kb α0 ∧ seededEffKb kb α0 < kb) ∧
      clmT50 (seededEffKa ka α0) (seededEffKb kb α0) < clmT50 ka kb) ∧
    (∀ ka kb p p1 p2 : ℝ, 0 < ka → 0 < kb → 0 < p → p < 1 →
      clmUnseededSol ka kb (clmQuantileTime ka kb p) = p ∧
      0 < clmQuantileTime ka kb p ∧
      clmQuantileTime ka kb ((1 : ℝ) / 2) = clmT50 ka kb ∧
      clmQuantileTime ka kb ((19 : ℝ) / 20) = clmT95 ka kb ∧
      (0 < p1 → p1 < p2 → p2 < 1 →
        clmQuantileTime ka kb p1 < clmQuantileTime ka kb p2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ka kb α0 t hka hkb hα0 ht
    have hD := seeded_denom_pos hka hkb hα0 ht
    have h1a : 0 < 1 + α0 := by linarith
    have hcoeff : 0 < (kb + α0) / (1 + α0) := div_pos (by linarith) h1a
    have hexp : 1 ≤ Real.exp (ka * t * (1 + α0)) := Real.one_le_exp (by positivity)
    have hD_ge1 : 1 ≤ ((kb + α0) / (1 + α0)) * (Real.exp (ka * t * (1 + α0)) - 1) + 1 := by
      nlinarith
    have hα_nn : 0 ≤ clmSeededSol ka kb α0 t := by
      unfold clmSeededSol
      have hle : 1 / (((kb + α0) / (1 + α0)) * (Real.exp (ka * t * (1 + α0)) - 1) + 1) ≤ 1 :=
        (div_le_one hD).mpr hD_ge1
      linarith
    have hα_lt1 : clmSeededSol ka kb α0 t < 1 := by
      unfold clmSeededSol
      have hpos : 0 < 1 / (((kb + α0) / (1 + α0)) * (Real.exp (ka * t * (1 + α0)) - 1) + 1) :=
        div_pos zero_lt_one hD
      linarith
    refine ⟨hasDerivAt_clmSeededSol hka hkb hα0 ht, ?_, hα_nn, hα_lt1, ?_⟩
    · unfold clmSeededSol; simp
    · unfold clmRHS
      have h1 : 0 < 1 - clmSeededSol ka kb α0 t := sub_pos.mpr hα_lt1
      have h2 : 0 < kb * (1 - clmSeededSol ka kb α0 t) + clmSeededSol ka kb α0 t + α0 := by
        nlinarith
      positivity
  · intro ka kb t hka hkb ht
    have hfun : clmSeededSol ka kb 0 = clmUnseededSol ka kb := by
      funext x
      unfold clmSeededSol clmUnseededSol
      simp
    refine ⟨by rw [hfun], ?_, ?_⟩
    · have hd := hasDerivAt_clmSeededSol hka hkb (le_refl 0) ht
      simpa [hfun] using hd
    · unfold clmUnseededSol; simp
  · intro ka kb t1 t2 hka hkb ht1 hlt
    unfold clmUnseededSol
    have h1 : 1 ≤ Real.exp (ka * t1) := Real.one_le_exp (by positivity)
    have hD1 : 0 < kb * (Real.exp (ka * t1) - 1) + 1 := by nlinarith
    have hexp_lt : Real.exp (ka * t1) < Real.exp (ka * t2) :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hlt hka)
    have hD_lt : kb * (Real.exp (ka * t1) - 1) + 1 < kb * (Real.exp (ka * t2) - 1) + 1 := by
      nlinarith
    have hdiv := div_lt_div_of_pos_left zero_lt_one hD1 hD_lt
    linarith
  · intro ka kb α0 t _ _ _
    unfold clmSeededSol clmUnseededSol seededEffKa seededEffKb
    congr 3
    congr 2
    congr 1
    ring
  · intro ka kb α0 hka hkb hα0
    have h1a : 0 < 1 + α0 := by linarith
    have h1a_ne : 1 + α0 ≠ 0 := ne_of_gt h1a
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hkb1
      unfold seededEffKb
      constructor
      · rw [lt_div_iff₀ h1a]; nlinarith
      · rw [div_lt_one h1a]; linarith
    · intro hkb1
      unfold seededEffKb
      rw [hkb1, div_self h1a_ne]
    · intro hkb1
      unfold seededEffKb
      constructor
      · rw [one_lt_div h1a]; linarith
      · rw [div_lt_iff₀ h1a]; nlinarith
    · unfold clmT50 seededEffKa seededEffKb
      have hka_eff : 0 < ka * (1 + α0) := mul_pos hka h1a
      have hlog_pos : 0 < Real.log (1 / kb + 1) := Real.log_pos (by linarith [div_pos zero_lt_one hkb])
      let h : ℝ → ℝ := fun x =>
        (1 + x) * Real.log (1 / kb + 1) - Real.log ((1 + kb + 2 * x) / (kb + x))
      have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) α0,
          HasDerivAt h (Real.log (1 / kb + 1) -
            (kb - 1) / ((kb + x) * (1 + kb + 2 * x))) x := by
        intro x hx
        have hkx : 0 < kb + x := by linarith [hx.1]
        have hnum : 0 < 1 + kb + 2 * x := by linarith [hx.1]
        have hkx_ne : kb + x ≠ 0 := ne_of_gt hkx
        have hnum_ne : 1 + kb + 2 * x ≠ 0 := ne_of_gt hnum
        have h1 : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 / kb + 1))
            (1 * Real.log (1 / kb + 1)) x :=
          ((hasDerivAt_id x).const_add (1 : ℝ)).mul_const _
        have hq : HasDerivAt (fun y : ℝ => (1 + kb + 2 * y) / (kb + y))
            ((2 * (kb + x) - (1 + kb + 2 * x) * 1) / (kb + x) ^ 2) x := by
          have ha : HasDerivAt (fun y : ℝ => 1 + kb + 2 * y) 2 x := by
            have h2y : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
              simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
            exact h2y.const_add (1 + kb)
          have hb : HasDerivAt (fun y : ℝ => kb + y) 1 x :=
            (hasDerivAt_id x).const_add kb
          exact ha.fun_div hb hkx_ne
        have hq_ne : (1 + kb + 2 * x) / (kb + x) ≠ 0 := ne_of_gt (div_pos hnum hkx)
        have hl := hq.log hq_ne
        have hsub := h1.fun_sub hl
        refine hsub.congr_deriv ?_
        field_simp [hkx_ne, hnum_ne]
        ring
      have hcont : ContinuousOn h (Set.Icc 0 α0) :=
        fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo 0 α0,
          HasDerivAt h (Real.log (1 / kb + 1) -
            (kb - 1) / ((kb + x) * (1 + kb + 2 * x))) x :=
        fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
        (fun x => Real.log (1 / kb + 1) - (kb - 1) / ((kb + x) * (1 + kb + 2 * x)))
        hα0 hcont hdiff
      have hc0 : 0 < c := hc.1
      have hderiv_pos : 0 < Real.log (1 / kb + 1) - (kb - 1) / ((kb + c) * (1 + kb + 2 * c)) := by
        have hden : 0 < (kb + c) * (1 + kb + 2 * c) := by positivity
        by_cases hkb1 : kb ≤ 1
        · have hle0 : (kb - 1) / ((kb + c) * (1 + kb + 2 * c)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hden)
          linarith
        · push Not at hkb1
          have hlb := div_one_add_lt_log_one_add (div_pos zero_lt_one hkb)
          have hsimp_lb : (1 / kb) / (1 + 1 / kb) = 1 / (kb + 1) := by
            field_simp [ne_of_gt hkb]
          rw [hsimp_lb] at hlb
          have hrew : 1 + 1 / kb = 1 / kb + 1 := by ring
          rw [hrew] at hlb
          have hfrac_lt : (kb - 1) / ((kb + c) * (1 + kb + 2 * c)) < 1 / (kb + 1) := by
            rw [div_lt_div_iff₀ hden (by linarith)]
            nlinarith
          linarith
      have hh0 : h 0 = 0 := by
        dsimp only [h]
        have harg : (1 + kb + 2 * (0 : ℝ)) / (kb + 0) = 1 / kb + 1 := by
          field_simp [ne_of_gt hkb]
          ring
        rw [harg]
        ring
      have hh_pos : 0 < h α0 := by
        have hq : 0 < (h α0 - h 0) / (α0 - 0) := by linarith
        rw [hh0, sub_zero, sub_zero] at hq
        exact (div_pos_iff_of_pos_right hα0).mp hq
      have harg_eq : 1 / ((kb + α0) / (1 + α0)) + 1 = (1 + kb + 2 * α0) / (kb + α0) := by
        have hka0_ne : kb + α0 ≠ 0 := by linarith
        field_simp [h1a_ne, hka0_ne]
        ring
      rw [harg_eq, div_lt_div_iff₀ hka_eff hka]
      dsimp only [h] at hh_pos
      nlinarith
  · intro ka kb p p1 p2 hka hkb hp0 hp1
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have harg_pos : 0 < p / ((1 - p) * kb) := by positivity
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold clmUnseededSol clmQuantileTime
      have hka_ne : ka ≠ 0 := ne_of_gt hka
      have hkb_ne : kb ≠ 0 := ne_of_gt hkb
      have h1p_ne : 1 - p ≠ 0 := ne_of_gt h1p
      rw [mul_div_cancel₀ _ hka_ne, Real.exp_log (by linarith)]
      field_simp [hkb_ne, h1p_ne]
      ring
    · unfold clmQuantileTime
      have hlog : 0 < Real.log (p / ((1 - p) * kb) + 1) := Real.log_pos (by linarith)
      exact div_pos hlog hka
    · unfold clmQuantileTime clmT50
      congr 2
      field_simp [ne_of_gt hkb]
      ring
    · unfold clmQuantileTime clmT95
      congr 2
      field_simp [ne_of_gt hkb]
      ring
    · intro hp1_pos hlt hp2_lt
      unfold clmQuantileTime
      have hq_lt : p1 / ((1 - p1) * kb) < p2 / ((1 - p2) * kb) := by
        have h1p1 : 0 < (1 - p1) * kb := by nlinarith
        have h1p2 : 0 < (1 - p2) * kb := by nlinarith
        rw [div_lt_div_iff₀ h1p1 h1p2]
        nlinarith
      have h1p1_pos : 0 < 1 - p1 := by linarith
      have hlog_lt : Real.log (p1 / ((1 - p1) * kb) + 1) < Real.log (p2 / ((1 - p2) * kb) + 1) :=
        Real.log_lt_log (by positivity) (by linarith)
      exact div_lt_div_of_pos_right hlog_lt hka

/-! ### Theorem Suite 4: Inflection Point, Curvature, Lag Time & Verbatim Erratum 2 -/

/-- **Suite 4 (`Eqs. 13, 17, 20`, Verbatim Erratum 2)**:
    Proves exact curvature `clmRHSDeriv` and second derivative of `clmUnseededSol`, exact sigmoidal
    inflection conversion Eq. (20), inflection time `0 < t_i < t_50`, global maximum rate
    `v_max = k_a / (4 (1 - k_b))` exceeding `v_50` by `k_a k_b^2 / (4 (1 - k_b))`, exact positive
    tangent lag time `t_lag > 0` for all `0 < k_b < 1/2`, exact seeded inflection threshold
    `2 k_b + alpha_0 < 1`, and **Verbatim Erratum 2** (4-part formal audit of the text after Eq. 20:
    seed misprint `alpha_0 = 0.5`, boundary concavity already at `k_b = 1/2`, zero-denominator pole
    at `k_b = 1`, and unphysical branch jump `alpha_i > 1` for every `k_b > 1`). -/
theorem solution_inflection_point_curvature_lag_time_and_erratum2 :
    (∀ ka kb α0 α : ℝ,
      HasDerivAt (clmRHS ka kb α0) (clmRHSDeriv ka kb α0 α) α) ∧
    (∀ ka kb t : ℝ, 0 < ka → 0 < kb → 0 ≤ t →
      HasDerivAt (fun x => clmRHS ka kb 0 (clmUnseededSol ka kb x))
        (clmRHSDeriv ka kb 0 (clmUnseededSol ka kb t) *
          clmRHS ka kb 0 (clmUnseededSol ka kb t)) t) ∧
    (∀ ka kb : ℝ, 0 < ka → 0 < kb → kb < (1 : ℝ) / 2 →
      0 < clmInflectionAlpha kb ∧
      clmInflectionAlpha kb < (1 : ℝ) / 2 ∧
      clmRHSDeriv ka kb 0 (clmInflectionAlpha kb) = 0 ∧
      clmUnseededSol ka kb (clmInflectionTime ka kb) = clmInflectionAlpha kb ∧
      0 < clmInflectionTime ka kb ∧
      clmInflectionTime ka kb < clmT50 ka kb ∧
      clmRHS ka kb 0 (clmInflectionAlpha kb) = clmVMaxSigmoidal ka kb ∧
      clmVMaxSigmoidal ka kb - clmV50 ka kb = ka * kb ^ 2 / (4 * (1 - kb)) ∧
      (∀ α : ℝ, clmRHS ka kb 0 α ≤ clmVMaxSigmoidal ka kb) ∧
      clmInflectionTime ka kb - clmInflectionAlpha kb / clmVMaxSigmoidal ka kb =
        clmTangentLagTime ka kb ∧
      0 < clmTangentLagTime ka kb) ∧
    (∀ ka kb α0 : ℝ, 0 < ka → 0 < kb → kb < 1 → 0 ≤ α0 →
      clmRHSDeriv ka kb α0 (clmSeededInflectionAlpha kb α0) = 0 ∧
      (0 < clmSeededInflectionAlpha kb α0 ↔ 2 * kb + α0 < 1) ∧
      (2 * kb + α0 < 1 ↔ seededEffKb kb α0 < (1 : ℝ) / 2)) ∧
    (∀ ka kb α : ℝ, 0 < ka →
      (0 < kb → kb < 1 → clmSeededInflectionAlpha kb ((1 : ℝ) / 2) < (1 : ℝ) / 4) ∧
      clmInflectionAlpha ((1 : ℝ) / 2) = 0 ∧
      ((1 : ℝ) / 2 ≤ kb → 0 < α → α < 1 → clmRHSDeriv ka kb 0 α < 0) ∧
      ((1 : ℝ) / 2 ≤ kb → 0 ≤ α → α ≤ 1 → clmRHS ka kb 0 α ≤ clmRHS ka kb 0 0) ∧
      (2 * (1 - (1 : ℝ)) = 0 ∧
        (∀ t : ℝ, clmUnseededSol ka 1 t = 1 - Real.exp (-ka * t)) ∧
        clmRHSDeriv ka 1 0 α = -ka) ∧
      (1 < kb → clmInflectionAlpha kb = 1 + 1 / (2 * (kb - 1)) ∧ 1 < clmInflectionAlpha kb) ∧
      clmInflectionAlpha 2 = (3 : ℝ) / 2 ∧
      clmInflectionAlpha witnessCrespo2012.mttrFig5bRefKb = (29 : ℝ) / 19) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ka kb α0 α
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) α := by
      simpa using (hasDerivAt_const α (1 : ℝ)).fun_sub (hasDerivAt_id α)
    have h2 : HasDerivAt (fun x : ℝ => kb * (1 - x) + x + α0) (-kb + 1) α := by
      have ha := h1.const_mul kb
      have hb := ha.fun_add (hasDerivAt_id α)
      have hc := hb.add_const α0
      refine hc.congr_deriv ?_
      ring
    have hprod := (h1.fun_mul h2).const_mul ka
    have hfun : (fun x : ℝ => ka * ((1 - x) * (kb * (1 - x) + x + α0))) = clmRHS ka kb α0 := by
      funext x; unfold clmRHS; ring
    rw [hfun] at hprod
    refine hprod.congr_deriv ?_
    unfold clmRHSDeriv
    ring
  · intro ka kb t hka hkb ht
    have hfun : clmSeededSol ka kb 0 = clmUnseededSol ka kb := by
      funext x; unfold clmSeededSol clmUnseededSol; simp
    have hsol : HasDerivAt (clmUnseededSol ka kb)
        (clmRHS ka kb 0 (clmUnseededSol ka kb t)) t := by
      have hd := hasDerivAt_clmSeededSol hka hkb (le_refl 0) ht
      simpa [hfun] using hd
    have hrhs : HasDerivAt (clmRHS ka kb 0) (clmRHSDeriv ka kb 0 (clmUnseededSol ka kb t))
        (clmUnseededSol ka kb t) := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) (clmUnseededSol ka kb t) := by
        simpa using (hasDerivAt_const _ (1 : ℝ)).fun_sub (hasDerivAt_id _)
      have h2 : HasDerivAt (fun x : ℝ => kb * (1 - x) + x + 0) (-kb + 1)
          (clmUnseededSol ka kb t) := by
        have ha := (h1.const_mul kb).fun_add (hasDerivAt_id _)
        have hb := ha.add_const (0 : ℝ)
        refine hb.congr_deriv ?_; ring
      have hp := (h1.fun_mul h2).const_mul ka
      have hf : (fun x : ℝ => ka * ((1 - x) * (kb * (1 - x) + x + 0))) = clmRHS ka kb 0 := by
        funext x; unfold clmRHS; ring
      rw [hf] at hp
      refine hp.congr_deriv ?_; unfold clmRHSDeriv; ring
    exact hrhs.comp t hsol
  · intro ka kb hka hkb hkb_half
    have h1k : 0 < 1 - kb := by linarith
    have h1k_ne : 1 - kb ≠ 0 := ne_of_gt h1k
    have hkb_ne : kb ≠ 0 := ne_of_gt hkb
    have hka_ne : ka ≠ 0 := ne_of_gt hka
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold clmInflectionAlpha
      exact div_pos (by linarith) (by linarith)
    · unfold clmInflectionAlpha
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    · unfold clmRHSDeriv clmInflectionAlpha
      field_simp [h1k_ne]
      ring
    · unfold clmUnseededSol clmInflectionTime clmInflectionAlpha
      rw [mul_div_cancel₀ _ hka_ne, Real.exp_log (div_pos h1k hkb)]
      have hden_simp : kb * ((1 - kb) / kb - 1) + 1 = 2 * (1 - kb) := by
        field_simp [hkb_ne]
        ring
      rw [hden_simp]
      field_simp [h1k_ne]
      ring
    · unfold clmInflectionTime
      have hgt1 : 1 < (1 - kb) / kb := by
        rw [one_lt_div hkb]; linarith
      exact div_pos (Real.log_pos hgt1) hka
    · unfold clmInflectionTime clmT50
      have harg : (1 - kb) / kb < 1 / kb + 1 := by
        have hrew : 1 / kb + 1 = (1 + kb) / kb := by field_simp [hkb_ne]
        rw [hrew]
        exact div_lt_div_of_pos_right (by linarith) hkb
      exact div_lt_div_of_pos_right (Real.log_lt_log (div_pos h1k hkb) harg) hka
    · unfold clmRHS clmInflectionAlpha clmVMaxSigmoidal
      field_simp [h1k_ne]
      ring
    · unfold clmVMaxSigmoidal clmV50
      field_simp [h1k_ne]
      ring
    · intro α
      unfold clmRHS clmVMaxSigmoidal
      have hdiff : ka / (4 * (1 - kb)) - ka * (1 - α) * (kb * (1 - α) + α + 0) =
          ka * (2 * (1 - kb) * α - (1 - 2 * kb)) ^ 2 / (4 * (1 - kb)) := by
        field_simp [h1k_ne]
        ring
      have hnn : 0 ≤ ka * (2 * (1 - kb) * α - (1 - 2 * kb)) ^ 2 / (4 * (1 - kb)) := by positivity
      linarith
    · unfold clmInflectionTime clmInflectionAlpha clmVMaxSigmoidal clmTangentLagTime
      field_simp [hka_ne, h1k_ne]
      ring
    · unfold clmTangentLagTime
      set u : ℝ := 1 - 2 * kb
      have hu0 : 0 < u := by dsimp only [u]; linarith
      have hu1 : u < 1 := by dsimp only [u]; linarith
      have hlog := two_mul_lt_log_one_add_div_one_sub hu0 hu1
      have harg : (1 + u) / (1 - u) = (1 - kb) / kb := by
        dsimp only [u]
        have h2kb_ne : 1 - (1 - 2 * kb) ≠ 0 := by linarith
        field_simp [h2kb_ne, hkb_ne]
        ring
      rw [harg] at hlog
      have hnum : 0 < Real.log ((1 - kb) / kb) - 2 * (1 - 2 * kb) := by
        dsimp only [u] at hlog; linarith
      exact div_pos hnum hka
  · intro ka kb α0 hka hkb hkb1 hα0
    have h1k : 0 < 1 - kb := by linarith
    have h1k_ne : 1 - kb ≠ 0 := ne_of_gt h1k
    have h1a : 0 < 1 + α0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold clmRHSDeriv clmSeededInflectionAlpha
      field_simp [h1k_ne]
      ring
    · unfold clmSeededInflectionAlpha
      rw [div_pos_iff_of_pos_right (by linarith : (0 : ℝ) < 2 * (1 - kb))]
      constructor <;> intro h <;> linarith
    · unfold seededEffKb
      rw [div_lt_div_iff₀ h1a (by norm_num)]
      constructor <;> intro h <;> linarith
  · intro ka kb α hka
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hkb0 hkb1
      unfold clmSeededInflectionAlpha
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    · unfold clmInflectionAlpha; norm_num
    · intro hkb_ge hα0 hα1
      unfold clmRHSDeriv
      have hlin : (1 - 2 * kb - 0) - 2 * (1 - kb) * α < 0 := by nlinarith
      exact mul_neg_of_pos_of_neg hka hlin
    · intro hkb_ge hα0 hα1
      unfold clmRHS
      have hdiff : ka * (1 - 0) * (kb * (1 - 0) + 0 + 0) - ka * (1 - α) * (kb * (1 - α) + α + 0) =
          ka * α * ((2 * kb - 1) + (1 - kb) * α) := by ring
      have hfac : 0 ≤ (2 * kb - 1) + (1 - kb) * α := by nlinarith
      have hnn : 0 ≤ ka * α * ((2 * kb - 1) + (1 - kb) * α) := by positivity
      linarith
    · refine ⟨by norm_num, ?_, ?_⟩
      · intro t
        unfold clmUnseededSol
        have hneg : -ka * t = -(ka * t) := by ring
        rw [one_mul, sub_add_cancel, hneg, Real.exp_neg, one_div]
      · unfold clmRHSDeriv; ring
    · intro hkb1
      have hk1 : 0 < kb - 1 := sub_pos.mpr hkb1
      have h1k_ne : 1 - kb ≠ 0 := by linarith
      have hk1_ne : kb - 1 ≠ 0 := ne_of_gt hk1
      have heq : clmInflectionAlpha kb = 1 + 1 / (2 * (kb - 1)) := by
        unfold clmInflectionAlpha
        field_simp [h1k_ne, hk1_ne]
        ring
      refine ⟨heq, ?_⟩
      rw [heq]
      have hpos : 0 < 1 / (2 * (kb - 1)) := by positivity
      linarith
    · unfold clmInflectionAlpha; norm_num
    · unfold clmInflectionAlpha witnessCrespo2012; norm_num

/-! ### Theorem Suite 5: Universal Master Curve, Sensitivity & Verbatim Erratum 4 -/

/-- **Suite 5 (`Eqs. 18-19`, `Fig. 3`, Verbatim Erratum 4)**:
    Proves exact Eqs. (18)-(19) showing `v_50 t_50 = M(k_b)` is independent of `k_a`, proves
    exact `HasDerivAt` and strict decrease `M'(k_b) < 0` on `(0, infty)`, proves the universal
    strict floor `M(k_b) > 1/4`, proves the exact Fig. 3B crossover at `k_b = 3`
    (`M(3) = ln(4/3) = k_a t_50`), proves exact exponential condition number
    `1 / (k_b |M'(k_b)|) = clmKbConditionNumber k_b > 4`, proves the low-`k_b` shortcut identity
    `k_a / (4 v_50) = 1 / (1 + k_b)`, and proves **Verbatim Erratum 4** (mutual inconsistency of
    Fig. 3A-B values `t_50 = 15.6, v_50 = 0.36, k_b = 1.6e-10, k_a = 1.44` under Eqs. 18-19, plus
    `M(10^-11) > 6` and `M(10^-4) > 2` refuting the prose `[2, 6]` range endpoints). -/
theorem solution_universal_master_curve_sensitivity_and_erratum4 :
    (∀ ka kb : ℝ, 0 < ka → 0 < kb →
      ka * clmT50 ka kb = Real.log (1 / kb + 1) ∧
      clmRHS ka kb 0 ((1 : ℝ) / 2) = clmV50 ka kb ∧
      clmV50 ka kb * clmT50 ka kb = clmMasterCurve kb ∧
      ka / (4 * clmV50 ka kb) = 1 / (1 + kb)) ∧
    (∀ kb : ℝ, 0 < kb →
      HasDerivAt clmMasterCurve (clmMasterCurveDeriv kb) kb ∧
      clmMasterCurveDeriv kb < 0 ∧
      (1 : ℝ) / 4 < clmMasterCurve kb ∧
      (-kb * clmMasterCurveDeriv kb)⁻¹ = clmKbConditionNumber kb ∧
      4 < clmKbConditionNumber kb) ∧
    (∀ kb1 kb2 : ℝ, 0 < kb1 → kb1 < kb2 →
      clmMasterCurve kb2 < clmMasterCurve kb1) ∧
    (∀ kb : ℝ, 0 < kb →
      clmMasterCurve kb / Real.log (1 / kb + 1) = (kb + 1) / 4 ∧
      clmMasterCurve 3 = Real.log (1 / (3 : ℝ) + 1) ∧
      (kb < 3 → clmMasterCurve kb < Real.log (1 / kb + 1)) ∧
      (3 < kb → Real.log (1 / kb + 1) < clmMasterCurve kb)) ∧
    (witnessCrespo2012.beta2mFig3V50_invH * witnessCrespo2012.beta2mFig3T50_h = (5616 : ℝ) / 1000 ∧
      4 * witnessCrespo2012.beta2mFig3V50_invH = witnessCrespo2012.beta2mFig3Ka_invH ∧
      (5616 : ℝ) / 1000 < clmMasterCurve witnessCrespo2012.beta2mFig3Kb ∧
      witnessCrespo2012.beta2mFig3Ka_invH <
        Real.log (1 / witnessCrespo2012.beta2mFig3Kb + 1) / witnessCrespo2012.beta2mFig3T50_h ∧
      6 < clmMasterCurve ((1 : ℝ) / 10 ^ 11) ∧
      2 < clmMasterCurve ((1 : ℝ) / 10 ^ 4)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ka kb hka hkb
    have hka_ne : ka ≠ 0 := ne_of_gt hka
    have hkb1_ne : kb + 1 ≠ 0 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold clmT50; exact mul_div_cancel₀ _ hka_ne
    · unfold clmRHS clmV50; ring
    · unfold clmV50 clmT50 clmMasterCurve
      field_simp [hka_ne]
    · unfold clmV50
      field_simp [hka_ne, hkb1_ne]
      ring
  · intro kb hkb
    have hkb_ne : kb ≠ 0 := ne_of_gt hkb
    have hlog_lt : Real.log (1 / kb + 1) < 1 / kb := by
      have h := log_one_add_lt_self (div_pos zero_lt_one hkb)
      have hr : 1 + 1 / kb = 1 / kb + 1 := by ring
      rw [hr] at h
      exact h
    have hlog_gt : (1 / kb) / (1 / kb + 1) < Real.log (1 / kb + 1) := by
      have h := div_one_add_lt_log_one_add (div_pos zero_lt_one hkb)
      have hr : 1 + 1 / kb = 1 / kb + 1 := by ring
      rw [hr] at h
      exact h
    have hlog_pos : 0 < Real.log (1 / kb + 1) := Real.log_pos (by linarith [div_pos zero_lt_one hkb])
    have hden_pos : 0 < 1 - kb * Real.log (1 / kb + 1) := by
      have hm := mul_lt_mul_of_pos_left hlog_lt hkb
      rw [mul_one_div_cancel hkb_ne] at hm
      linarith
    have hden_lt1 : 1 - kb * Real.log (1 / kb + 1) < 1 := by
      have : 0 < kb * Real.log (1 / kb + 1) := mul_pos hkb hlog_pos
      linarith
    refine ⟨hasDerivAt_clmMasterCurve hkb, ?_, ?_, ?_, ?_⟩
    · unfold clmMasterCurveDeriv; linarith
    · unfold clmMasterCurve
      have hsimp : (kb + 1) * ((1 / kb) / (1 / kb + 1)) = 1 := by
        have h1k : 1 / kb + 1 ≠ 0 := by positivity
        field_simp [hkb_ne, h1k]
        ring
      have hm := mul_lt_mul_of_pos_left hlog_gt (by linarith : (0 : ℝ) < kb + 1)
      rw [hsimp] at hm
      linarith
    · unfold clmMasterCurveDeriv clmKbConditionNumber
      have hrew : -kb * ((1 : ℝ) / 4 * (Real.log (1 / kb + 1) - 1 / kb)) =
          (1 - kb * Real.log (1 / kb + 1)) / 4 := by
        field_simp [hkb_ne]
        ring
      rw [hrew, inv_div]
    · unfold clmKbConditionNumber
      rw [lt_div_iff₀ hden_pos]
      linarith
  · intro kb1 kb2 h1 hlt
    exact clmMasterCurve_strictAnti h1 hlt
  · intro kb hkb
    have hlog_pos : 0 < Real.log (1 / kb + 1) := Real.log_pos (by linarith [div_pos zero_lt_one hkb])
    have hlog_ne : Real.log (1 / kb + 1) ≠ 0 := ne_of_gt hlog_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold clmMasterCurve
      rw [mul_div_cancel_right₀ _ hlog_ne]
      ring
    · unfold clmMasterCurve; norm_num
    · intro hlt3
      unfold clmMasterCurve
      have hfac : (1 : ℝ) / 4 * (kb + 1) < 1 := by linarith
      nlinarith
    · intro hgt3
      unfold clmMasterCurve
      have hfac : 1 < (1 : ℝ) / 4 * (kb + 1) := by linarith
      nlinarith
  · -- Erratum 4 quantitative bounds via exp(45) < (6.25e9)^2, exp(24) < 1e11, exp(8) < 1e4
    have hlog_fig3 : (45 : ℝ) / 2 < Real.log (1 / witnessCrespo2012.beta2mFig3Kb + 1) := by
      unfold witnessCrespo2012
      have h45 : Real.exp (45 : ℝ) < ((6250000000 : ℝ)) ^ 2 := by
        have he := exp_nat_lt_pow_272 45 (by omega)
        have hnum : ((272 : ℝ) / 100) ^ 45 < ((6250000000 : ℝ)) ^ 2 := by norm_num
        linarith
      have h225 : Real.exp ((45 : ℝ) / 2) < 6250000000 := by
        have hsq : (Real.exp ((45 : ℝ) / 2)) ^ 2 = Real.exp (45 : ℝ) := by
          rw [sq, ← Real.exp_add]; congr 1; norm_num
        nlinarith [Real.exp_pos ((45 : ℝ) / 2)]
      have hlt_arg : Real.exp ((45 : ℝ) / 2) < 1 / ((16 : ℝ) / 100000000000) + 1 := by
        norm_num at h225 ⊢
        linarith
      rw [← Real.log_exp ((45 : ℝ) / 2)]
      exact Real.log_lt_log (Real.exp_pos _) hlt_arg
    have hlog_1e11 : (24 : ℝ) < Real.log (1 / ((1 : ℝ) / 10 ^ 11) + 1) := by
      have h24 : Real.exp (24 : ℝ) < (10 : ℝ) ^ 11 := by
        have he := exp_nat_lt_pow_272 24 (by omega)
        have hnum : ((272 : ℝ) / 100) ^ 24 < (10 : ℝ) ^ 11 := by norm_num
        linarith
      rw [← Real.log_exp (24 : ℝ)]
      refine Real.log_lt_log (Real.exp_pos _) ?_
      have hr : 1 / ((1 : ℝ) / 10 ^ 11) + 1 = (10 : ℝ) ^ 11 + 1 := by norm_num
      linarith
    have hlog_1e4 : (8 : ℝ) < Real.log (1 / ((1 : ℝ) / 10 ^ 4) + 1) := by
      have h8 : Real.exp (8 : ℝ) < (10 : ℝ) ^ 4 := by
        have he := exp_nat_lt_pow_272 8 (by omega)
        have hnum : ((272 : ℝ) / 100) ^ 8 < (10 : ℝ) ^ 4 := by norm_num
        linarith
      rw [← Real.log_exp (8 : ℝ)]
      refine Real.log_lt_log (Real.exp_pos _) ?_
      have hr : 1 / ((1 : ℝ) / 10 ^ 4) + 1 = (10 : ℝ) ^ 4 + 1 := by norm_num
      linarith
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold witnessCrespo2012; norm_num
    · unfold witnessCrespo2012; norm_num
    · unfold clmMasterCurve
      have hkb_pos : 0 < witnessCrespo2012.beta2mFig3Kb := witnessCrespo2012.hBeta2mKb
      nlinarith
    · have ht50 : witnessCrespo2012.beta2mFig3T50_h = (78 : ℝ) / 5 := rfl
      have hka : witnessCrespo2012.beta2mFig3Ka_invH = (36 : ℝ) / 25 := rfl
      rw [ht50, hka, lt_div_iff₀ (by norm_num)]
      linarith
    · unfold clmMasterCurve
      nlinarith
    · unfold clmMasterCurve
      nlinarith

/-! ### Theorem Suite 6: Finke-Watzky Isomorphism, Equilibrium Paradox & Limiting Regimes -/

/-- **Suite 6 (`Eqs. 2-3, 17`, Verbatim Erratum 5b)**:
    Proves via exact `HasDerivAt` that Eq. (3) solves the Finke-Watzky ODE Eq. (2) with
    `C(0) = C_0`, proves finite-time violation of any positive solubility floor `C* > 0`
    (formalizing Crespo's phase-equilibrium paradox against CLM's permanent `C(t) > C*`), proves
    **Verbatim Erratum 5b** (exact constant degeneracy `C(t) = C_0` at `k_1 = 0` under unseeded
    `C(0) = C_0`), proves the exact **CLM-to-Finke-Watzky algebraic isomorphism** on `0 < k_b < 1`
    with strict separation of regimes (`M(k_b) > ln(2)/2` in Finke-Watzky, `M(1) = ln(2)/2`
    exponential decay at `k_b = 1`, negative `k_2 < 0` and `1/4 < M(k_b) < ln(2)/2` for `k_b > 1`),
    and verifies the exact second-order rectangular-hyperbola limit `K_n t / (1 + K_n t)` with
    `v_50 t_50 = 1/4`. -/
theorem solution_finke_watzky_isomorphism_and_limiting_regimes :
    (∀ k1 k2 C0 t : ℝ, 0 < k1 → 0 < k2 → 0 < C0 → 0 ≤ t →
      HasDerivAt (fwConcSol k1 k2 C0) (fwConcRHS k1 k2 C0 (fwConcSol k1 k2 C0 t)) t ∧
      fwConcSol k1 k2 C0 0 = C0 ∧
      0 < fwConcSol k1 k2 C0 t ∧
      fwConcSol k1 k2 C0 t ≤ C0 ∧
      (C0 - fwConcSol k1 k2 C0 t) / C0 = fwConversionSol k1 k2 C0 t) ∧
    (∀ k1 k2 C0 Cstar : ℝ, 0 < k1 → 0 < k2 → 0 < C0 → 0 < Cstar → Cstar < C0 →
      ∃ t : ℝ, 0 < t ∧ fwConcSol k1 k2 C0 t < Cstar) ∧
    (∀ k2 C0 t : ℝ,
      fwConcRHS 0 k2 C0 C0 = 0 ∧
      HasDerivAt (fun _ : ℝ => C0) (fwConcRHS 0 k2 C0 C0) t) ∧
    (∀ ka kb C0 t : ℝ, 0 < ka → 0 < kb → kb < 1 → 0 < C0 →
      let k1 := ka * kb
      let k2 := ka * (1 - kb) / C0
      0 < k1 ∧ 0 < k2 ∧ fwConversionSol k1 k2 C0 t = clmUnseededSol ka kb t) ∧
    (∀ k1 k2 C0 t : ℝ, 0 < k1 → 0 < k2 → 0 < C0 →
      let ka := k1 + k2 * C0
      let kb := k1 / (k1 + k2 * C0)
      0 < ka ∧ 0 < kb ∧ kb < 1 ∧
      fwConversionSol k1 k2 C0 t = clmUnseededSol ka kb t ∧
      Real.log 2 / 2 < clmMasterCurve kb) ∧
    (∀ ka kb C0 : ℝ, 0 < ka → 1 < kb → 0 < C0 →
      clmMasterCurve 1 = Real.log 2 / 2 ∧
      ka * (1 - kb) / C0 < 0 ∧
      (1 : ℝ) / 4 < clmMasterCurve kb ∧
      clmMasterCurve kb < Real.log 2 / 2) ∧
    (∀ Kn t : ℝ, 0 < Kn → 0 ≤ t →
      HasDerivAt (clmHyperbolaLimit Kn) (Kn * (1 - clmHyperbolaLimit Kn t) ^ 2) t ∧
      clmHyperbolaLimit Kn 0 = 0 ∧
      clmHyperbolaLimit Kn (1 / Kn) = (1 : ℝ) / 2 ∧
      (Kn * (1 - (1 : ℝ) / 2) ^ 2) * (1 / Kn) = (1 : ℝ) / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k1 k2 C0 t hk1 hk2 hC0 ht
    set r : ℝ := k1 / (k2 * C0)
    set a : ℝ := (1 + r) * k2 * C0
    have hr_pos : 0 < r := by positivity
    have hden_pos : 0 < 1 + r * Real.exp (a * t) := by positivity
    have hden_ne : 1 + r * Real.exp (a * t) ≠ 0 := ne_of_gt hden_pos
    have hC0_ne : C0 ≠ 0 := ne_of_gt hC0
    have h1r_ge : 1 + r ≤ 1 + r * Real.exp (a * t) := by
      have hexp : 1 ≤ Real.exp (a * t) := Real.one_le_exp (by positivity)
      nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have harg : HasDerivAt (fun x : ℝ => a * x) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have hden : HasDerivAt (fun x : ℝ => 1 + r * Real.exp (a * x))
          (r * (Real.exp (a * t) * a)) t :=
        (harg.exp.const_mul r).const_add (1 : ℝ)
      have hsol : HasDerivAt (fun x : ℝ => C0 * (1 + r) / (1 + r * Real.exp (a * x)))
          (-(C0 * (1 + r)) * (r * (Real.exp (a * t) * a)) /
            (1 + r * Real.exp (a * t)) ^ 2) t := by
        have hi := hden.fun_inv hden_ne
        have hm := hi.const_mul (C0 * (1 + r))
        have hf : (fun x : ℝ => C0 * (1 + r) * (1 + r * Real.exp (a * x))⁻¹) =
            (fun x : ℝ => C0 * (1 + r) / (1 + r * Real.exp (a * x))) := by
          funext x; rw [div_eq_mul_inv]
        rw [hf] at hm
        refine hm.congr_deriv ?_
        field_simp [hden_ne]
      have hfun : (fun x : ℝ => C0 * (1 + r) / (1 + r * Real.exp (a * x))) = fwConcSol k1 k2 C0 := by
        funext x; unfold fwConcSol; dsimp only [r, a]
      rw [hfun] at hsol
      refine hsol.congr_deriv ?_
      unfold fwConcRHS fwConcSol
      dsimp only [r, a] at hden_ne ⊢
      have hk2_ne : k2 ≠ 0 := ne_of_gt hk2
      set E : ℝ := Real.exp ((1 + k1 / (k2 * C0)) * k2 * C0 * t)
      set numD : ℝ := k2 * C0 + k1 * E
      have hden_rew : 1 + k1 / (k2 * C0) * E = numD / (k2 * C0) := by
        dsimp only [numD]; field_simp [hk2_ne, hC0_ne]
      have hnumD_ne : numD ≠ 0 := by
        intro h0; apply hden_ne; rw [hden_rew, h0, zero_div]
      rw [hden_rew]
      field_simp [hk2_ne, hC0_ne, hnumD_ne]
      dsimp only [numD]
      ring
    · unfold fwConcSol
      dsimp only
      have h1r_ne : 1 + k1 / (k2 * C0) ≠ 0 := by positivity
      simp only [mul_zero, Real.exp_zero, mul_one]
      exact mul_div_cancel_right₀ C0 h1r_ne
    · unfold fwConcSol
      dsimp only
      have hnum : 0 < C0 * (1 + r) := by positivity
      exact div_pos hnum hden_pos
    · unfold fwConcSol
      dsimp only
      rw [div_le_iff₀ hden_pos]
      nlinarith
    · unfold fwConcSol fwConversionSol
      dsimp only
      field_simp [hC0_ne, hden_ne]
  · intro k1 k2 C0 Cstar hk1 hk2 hC0 hCs hCs_lt
    set r : ℝ := k1 / (k2 * C0)
    set a : ℝ := (1 + r) * k2 * C0
    have hr_pos : 0 < r := by positivity
    have ha_pos : 0 < a := by positivity
    set M : ℝ := (C0 * (1 + r) / Cstar) / r + 1
    have hM_gt1 : 1 < M := by
      dsimp only [M]
      have : 0 < (C0 * (1 + r) / Cstar) / r := by positivity
      linarith
    refine ⟨Real.log M / a, div_pos (Real.log_pos hM_gt1) ha_pos, ?_⟩
    unfold fwConcSol
    dsimp only
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have harg : (1 + k1 / (k2 * C0)) * k2 * C0 * (Real.log M / a) = Real.log M := by
      dsimp only [a, r]
      exact mul_div_cancel₀ _ ha_ne
    rw [harg, Real.exp_log (by linarith)]
    have hden_pos : 0 < 1 + r * M := by positivity
    rw [div_lt_iff₀ hden_pos]
    have hM_mul : r * M = C0 * (1 + r) / Cstar + r := by
      dsimp only [M]
      field_simp [ne_of_gt hr_pos]
    have hCs_ne : Cstar ≠ 0 := ne_of_gt hCs
    have hCstar_mul : Cstar * (1 + r * M) = Cstar * (1 + r) + C0 * (1 + r) := by
      rw [hM_mul]
      field_simp [hCs_ne]
      ring
    nlinarith
  · intro k2 C0 t
    have h0 : fwConcRHS 0 k2 C0 C0 = 0 := by unfold fwConcRHS; ring
    refine ⟨h0, ?_⟩
    rw [h0]
    exact hasDerivAt_const t C0
  · intro ka kb C0 t hka hkb hkb1 hC0
    dsimp only
    have hk1 : 0 < ka * kb := mul_pos hka hkb
    have hk2 : 0 < ka * (1 - kb) / C0 := by positivity
    refine ⟨hk1, hk2, ?_⟩
    unfold fwConversionSol clmUnseededSol
    dsimp only
    have hC0_ne : C0 ≠ 0 := ne_of_gt hC0
    have hka_ne : ka ≠ 0 := ne_of_gt hka
    have h1k_ne : 1 - kb ≠ 0 := by linarith
    have hr : ka * kb / (ka * (1 - kb) / C0 * C0) = kb / (1 - kb) := by
      field_simp [hC0_ne, hka_ne, h1k_ne]
    have hexp : (1 + kb / (1 - kb)) * (ka * (1 - kb) / C0) * C0 * t = ka * t := by
      field_simp [hC0_ne, h1k_ne]
      ring
    rw [hr, hexp]
    have h1r : 1 + kb / (1 - kb) = 1 / (1 - kb) := by
      field_simp [h1k_ne]; ring
    rw [h1r]
    set E : ℝ := Real.exp (ka * t)
    have hdiv_eq : 1 / (1 - kb) / (1 + kb / (1 - kb) * E) = 1 / (kb * (E - 1) + 1) := by
      have hrew : 1 + kb / (1 - kb) * E = (kb * (E - 1) + 1) / (1 - kb) := by
        field_simp [h1k_ne]; ring
      rw [hrew, div_div_div_cancel_right₀ h1k_ne]
    rw [hdiv_eq]
  · intro k1 k2 C0 t hk1 hk2 hC0
    dsimp only
    have hka : 0 < k1 + k2 * C0 := by positivity
    have hkb_pos : 0 < k1 / (k1 + k2 * C0) := div_pos hk1 hka
    have hkb_lt1 : k1 / (k1 + k2 * C0) < 1 := by
      rw [div_lt_one hka]; nlinarith
    have hmaster1 : clmMasterCurve 1 = Real.log 2 / 2 := by
      unfold clmMasterCurve; norm_num; ring
    refine ⟨hka, hkb_pos, hkb_lt1, ?_, ?_⟩
    · unfold fwConversionSol clmUnseededSol
      dsimp only
      have hka_ne : k1 + k2 * C0 ≠ 0 := ne_of_gt hka
      have hk2_ne : k2 ≠ 0 := ne_of_gt hk2
      have hC0_ne : C0 ≠ 0 := ne_of_gt hC0
      have hexp : (1 + k1 / (k2 * C0)) * k2 * C0 * t = (k1 + k2 * C0) * t := by
        field_simp [hk2_ne, hC0_ne]; ring
      rw [hexp]
      set E : ℝ := Real.exp ((k1 + k2 * C0) * t)
      have hden1_pos : 0 < 1 + k1 / (k2 * C0) * E := by
        have : 0 < E := Real.exp_pos _
        positivity
      have hden2_pos : 0 < k1 / (k1 + k2 * C0) * (E - 1) + 1 := by
        have : 0 < E := Real.exp_pos _
        have hrew : k1 / (k1 + k2 * C0) * (E - 1) + 1 = (k1 * E + k2 * C0) / (k1 + k2 * C0) := by
          field_simp [hka_ne]; ring
        rw [hrew]
        positivity
      have hfrac : (1 + k1 / (k2 * C0)) / (1 + k1 / (k2 * C0) * E) =
          1 / (k1 / (k1 + k2 * C0) * (E - 1) + 1) := by
        field_simp [hk2_ne, hC0_ne, hka_ne, ne_of_gt hden1_pos, ne_of_gt hden2_pos]
        ring
      rw [hfrac]
    · rw [← hmaster1]
      exact clmMasterCurve_strictAnti hkb_pos hkb_lt1
  · intro ka kb C0 hka hkb1 hC0
    have hmaster1 : clmMasterCurve 1 = Real.log 2 / 2 := by
      unfold clmMasterCurve; norm_num; ring
    refine ⟨hmaster1, ?_, ?_, ?_⟩
    · have hnum : ka * (1 - kb) < 0 := mul_neg_of_pos_of_neg hka (by linarith)
      exact div_neg_of_neg_of_pos hnum hC0
    · unfold clmMasterCurve
      have hkb : 0 < kb := by linarith
      have hkb_ne : kb ≠ 0 := ne_of_gt hkb
      have hlb := div_one_add_lt_log_one_add (div_pos zero_lt_one hkb)
      have hrew : 1 + 1 / kb = 1 / kb + 1 := by ring
      rw [hrew] at hlb
      have hsimp : (kb + 1) * ((1 / kb) / (1 / kb + 1)) = 1 := by
        have h1k : 1 / kb + 1 ≠ 0 := by positivity
        field_simp [hkb_ne, h1k]
        ring
      have hm := mul_lt_mul_of_pos_left hlb (by linarith : (0 : ℝ) < kb + 1)
      rw [hsimp] at hm
      linarith
    · rw [← hmaster1]
      exact clmMasterCurve_strictAnti zero_lt_one hkb1
  · intro Kn t hKn ht
    have hKn_ne : Kn ≠ 0 := ne_of_gt hKn
    have hden_pos : 0 < 1 + Kn * t := by positivity
    have hden_ne : 1 + Kn * t ≠ 0 := ne_of_gt hden_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : HasDerivAt (fun x : ℝ => Kn * x) Kn t := by
        simpa using (hasDerivAt_id t).const_mul Kn
      have h2 : HasDerivAt (fun x : ℝ => 1 + Kn * x) Kn t :=
        h1.const_add (1 : ℝ)
      have hq := h1.fun_div h2 hden_ne
      have hf : (fun x : ℝ => Kn * x / (1 + Kn * x)) = clmHyperbolaLimit Kn := by
        funext x; rfl
      rw [hf] at hq
      refine hq.congr_deriv ?_
      unfold clmHyperbolaLimit
      field_simp [hden_ne]
      ring
    · unfold clmHyperbolaLimit; simp
    · unfold clmHyperbolaLimit
      field_simp [hKn_ne]
      norm_num
    · field_simp [hKn_ne]
      norm_num

/-! ### Theorem Suite 7: Published Experimental Witnesses & Verbatim Errata 1 & 3 -/

/-- **Suite 7 (`Figs. 1, 3-5`, Verbatim Errata 1 & 3)**:
    Verifies the published `beta2m`, `M-TTR`, and Fandrich (298 curves) witnesses, proves
    **Verbatim Erratum 1a** (`t_50 < t_95` strictly with exact gap
    `(1/k_a) ln((19 + k_b)/(1 + k_b)) > 0`, exceeding `25/18 h` at Fig. 3B parameters, proving
    Fig. 1's `t_95 = 15.6 h` and Fig. 3A's `t_50 = 15.6 h` are mutually impossible), proves
    **Verbatim Erratum 1b** (at Fig. 5B parameters for `0.15 mg/mL M-TTR`, `alpha(23.4 s) < 1/10 < 0.95`
    and `t_95 > 1000 s >> 23.4 s`, confirming `t_95 = 23.4 s` in Fig. 1 is a 60x unit misprint for
    `23.4 min = 1404 s`), and proves **Verbatim Erratum 3** (exact dimensionless initial
    supersaturations `sigma_0 = 1250 C_0 - 1` for all 7 Fig. 5B `M-TTR` concentrations equal
    `{61.5, 124, 186.5, 249, 311.5, 374, 499}`, proving Fig. 5B plots raw `C_0 in [0, 0.5] mg/mL`
    contradicting its caption and Results text). -/
theorem solution_published_witnesses_and_errata1_3 :
    (∀ ka kb : ℝ, 0 < ka → 0 < kb →
      clmT95 ka kb - clmT50 ka kb = Real.log ((19 + kb) / (1 + kb)) / ka ∧
      clmT50 ka kb < clmT95 ka kb) ∧
    (witnessCrespo2012.beta2mFig1T95Verbatim_h = witnessCrespo2012.beta2mFig3T50_h ∧
      (25 : ℝ) / 18 <
        clmT95 witnessCrespo2012.beta2mFig3Ka_invH witnessCrespo2012.beta2mFig3Kb -
          clmT50 witnessCrespo2012.beta2mFig3Ka_invH witnessCrespo2012.beta2mFig3Kb) ∧
    (60 * witnessCrespo2012.mttrFig1T95Verbatim_s = 1404 ∧
      clmUnseededSol witnessCrespo2012.mttrFig5bRefKa_invS witnessCrespo2012.mttrFig5bRefKb
          witnessCrespo2012.mttrFig1T95Verbatim_s < (1 : ℝ) / 10 ∧
      1000 < clmT95 witnessCrespo2012.mttrFig5bRefKa_invS witnessCrespo2012.mttrFig5bRefKb) ∧
    (∀ C0 : ℝ, supersaturation C0 witnessCrespo2012.mttrCStar_mgPerMl = 1250 * C0 - 1) ∧
    (supersaturation ((5 : ℝ) / 100) witnessCrespo2012.mttrCStar_mgPerMl = (123 : ℝ) / 2 ∧
      supersaturation ((10 : ℝ) / 100) witnessCrespo2012.mttrCStar_mgPerMl = 124 ∧
      supersaturation ((15 : ℝ) / 100) witnessCrespo2012.mttrCStar_mgPerMl = (373 : ℝ) / 2 ∧
      supersaturation ((20 : ℝ) / 100) witnessCrespo2012.mttrCStar_mgPerMl = 249 ∧
      supersaturation ((25 : ℝ) / 100) witnessCrespo2012.mttrCStar_mgPerMl = (623 : ℝ) / 2 ∧
      supersaturation ((30 : ℝ) / 100) witnessCrespo2012.mttrCStar_mgPerMl = 374 ∧
      supersaturation ((40 : ℝ) / 100) witnessCrespo2012.mttrCStar_mgPerMl = 499) ∧
    (supersaturation witnessCrespo2012.beta2mMaxC0_uM witnessCrespo2012.beta2mCStar_uM =
        (24283 : ℝ) / 67 ∧
      362 < supersaturation witnessCrespo2012.beta2mMaxC0_uM witnessCrespo2012.beta2mCStar_uM ∧
      witnessCrespo2012.fandrichCount = 298 ∧
      witnessCrespo2012.fandrichMean - witnessCrespo2012.fandrichSD = (8 : ℝ) / 5 ∧
      witnessCrespo2012.fandrichMean + witnessCrespo2012.fandrichSD = (37 : ℝ) / 5 ∧
      (1 : ℝ) / 2 < witnessCrespo2012.beta2mFig4PowerExp ∧
      witnessCrespo2012.beta2mFig4PowerExp < 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ka kb hka hkb
    have hkb_ne : kb ≠ 0 := ne_of_gt hkb
    have h19 : 0 < 19 / kb + 1 := by positivity
    have h1 : 0 < 1 / kb + 1 := by positivity
    have hgap : clmT95 ka kb - clmT50 ka kb = Real.log ((19 + kb) / (1 + kb)) / ka := by
      unfold clmT95 clmT50
      rw [← sub_div, ← Real.log_div (ne_of_gt h19) (ne_of_gt h1)]
      congr 2
      have h1kb : 1 + kb ≠ 0 := by linarith
      field_simp [hkb_ne, h1kb]
    refine ⟨hgap, ?_⟩
    have hgt1 : 1 < (19 + kb) / (1 + kb) := by
      rw [one_lt_div (by linarith)]; linarith
    have hpos : 0 < Real.log ((19 + kb) / (1 + kb)) / ka :=
      div_pos (Real.log_pos hgt1) hka
    linarith
  · refine ⟨rfl, ?_⟩
    have hkb_pos : 0 < witnessCrespo2012.beta2mFig3Kb := witnessCrespo2012.hBeta2mKb
    have hkb_ne : witnessCrespo2012.beta2mFig3Kb ≠ 0 := ne_of_gt hkb_pos
    have h19 : 0 < 19 / witnessCrespo2012.beta2mFig3Kb + 1 := by positivity
    have h1 : 0 < 1 / witnessCrespo2012.beta2mFig3Kb + 1 := by positivity
    have hgap :
        clmT95 witnessCrespo2012.beta2mFig3Ka_invH witnessCrespo2012.beta2mFig3Kb -
          clmT50 witnessCrespo2012.beta2mFig3Ka_invH witnessCrespo2012.beta2mFig3Kb =
        Real.log ((19 + witnessCrespo2012.beta2mFig3Kb) /
            (1 + witnessCrespo2012.beta2mFig3Kb)) / witnessCrespo2012.beta2mFig3Ka_invH := by
      unfold clmT95 clmT50
      rw [← sub_div, ← Real.log_div (ne_of_gt h19) (ne_of_gt h1)]
      congr 2
      have h1kb : 1 + witnessCrespo2012.beta2mFig3Kb ≠ 0 := by
        linarith [witnessCrespo2012.hBeta2mKb]
      field_simp [hkb_ne, h1kb]
    rw [hgap]
    unfold witnessCrespo2012
    have hlog2 : (2 : ℝ) < Real.log ((19 + (16 : ℝ) / 100000000000) /
        (1 + (16 : ℝ) / 100000000000)) := by
      have he2 : Real.exp (2 : ℝ) < (19 + (16 : ℝ) / 100000000000) /
          (1 + (16 : ℝ) / 100000000000) := by
        have h := exp_nat_lt_pow_272 2 (by omega)
        have hnum : ((272 : ℝ) / 100) ^ 2 < (19 + (16 : ℝ) / 100000000000) /
            (1 + (16 : ℝ) / 100000000000) := by norm_num
        linarith
      rw [← Real.log_exp (2 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) he2
    rw [lt_div_iff₀ (by norm_num)]
    linarith
  · refine ⟨by unfold witnessCrespo2012; norm_num, ?_, ?_⟩
    · unfold clmUnseededSol witnessCrespo2012
      have hexp_ub : Real.exp ((157 : ℝ) / 100000 * ((117 : ℝ) / 5)) ≤
          1 / (1 - (157 : ℝ) / 100000 * ((117 : ℝ) / 5)) :=
        exp_le_inv_one_sub (by norm_num)
      have hden_ub : (195 : ℝ) / 100 * (Real.exp ((157 : ℝ) / 100000 * ((117 : ℝ) / 5)) - 1) + 1 <
          (10 : ℝ) / 9 := by
        nlinarith
      have hden_pos : 0 < (195 : ℝ) / 100 * (Real.exp ((157 : ℝ) / 100000 * ((117 : ℝ) / 5)) - 1) + 1 := by
        have h1 : 1 ≤ Real.exp ((157 : ℝ) / 100000 * ((117 : ℝ) / 5)) :=
          Real.one_le_exp (by norm_num)
        nlinarith
      have hgt : (9 : ℝ) / 10 <
          1 / ((195 : ℝ) / 100 * (Real.exp ((157 : ℝ) / 100000 * ((117 : ℝ) / 5)) - 1) + 1) := by
        rw [div_lt_div_iff₀ (by norm_num) hden_pos]
        linarith
      linarith
    · unfold clmT95 witnessCrespo2012
      have hlog2 : (2 : ℝ) < Real.log (19 / ((195 : ℝ) / 100) + 1) := by
        have he2 : Real.exp (2 : ℝ) < 19 / ((195 : ℝ) / 100) + 1 := by
          have h := exp_nat_lt_pow_272 2 (by omega)
          have hnum : ((272 : ℝ) / 100) ^ 2 < 19 / ((195 : ℝ) / 100) + 1 := by norm_num
          linarith
        rw [← Real.log_exp (2 : ℝ)]
        exact Real.log_lt_log (Real.exp_pos _) he2
      rw [lt_div_iff₀ (by norm_num)]
      linarith
  · intro C0
    unfold supersaturation witnessCrespo2012
    ring
  · unfold supersaturation witnessCrespo2012
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · unfold supersaturation witnessCrespo2012
    refine ⟨by norm_num, by norm_num, rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end BioProblems.AmyloidCrystallizationKinetics
