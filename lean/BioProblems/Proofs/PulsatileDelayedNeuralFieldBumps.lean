import BioProblems.Statements.PulsatileDelayedNeuralFieldBumps

/-!
# Verified Proofs: Pulsatile Localized Dynamics in Delayed Neural-Field Equations

Machine-verified Lean 4.33.1 + Mathlib proofs of all four target theorems in
`BioProblems.Statements.PulsatileDelayedNeuralFieldBumps` for
Grégory Faye & Jonathan Touboul (2014), `arXiv:1402.0530`.
-/

namespace BioProblems.Proofs.PulsatileDelayedNeuralFieldBumps

open BioProblems.Statements.PulsatileDelayedNeuralFieldBumps
open Filter Topology

/-- Helper: for `|R| > 1`, `1 + √(R² - 1) i = |R| · exp(i arccos(1/|R|))`. -/
private lemma one_add_sqrt_I_polar (R : ℝ) (hR : 1 < |R|) :
    let ω := Real.sqrt (R ^ 2 - 1)
    let α := Real.arccos (1 / |R|)
    (1 : ℂ) + (ω : ℂ) * Complex.I =
      ((|R| : ℝ) : ℂ) * Complex.exp ((α : ℂ) * Complex.I) := by
  dsimp only
  have hRpos : 0 < |R| := by linarith
  have hRne : |R| ≠ 0 := ne_of_gt hRpos
  have hinv_le1 : 1 / |R| ≤ 1 := by
    rw [div_le_one hRpos]; exact le_of_lt hR
  have hinv_ge : -1 ≤ 1 / |R| := by
    have : 0 ≤ 1 / |R| := div_nonneg zero_le_one (le_of_lt hRpos)
    linarith
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arccos hinv_ge hinv_le1, Real.sin_arccos]
  have hcos : |R| * (1 / |R|) = 1 := by field_simp [hRne]
  have hsin : |R| * Real.sqrt (1 - (1 / |R|) ^ 2) = Real.sqrt (R ^ 2 - 1) := by
    have hR2 : |R| ^ 2 = R ^ 2 := sq_abs R
    have h1 : 0 ≤ 1 - (1 / |R|) ^ 2 := by
      have hsq : (1 / |R|) ^ 2 ≤ 1 := by nlinarith [div_pos one_pos hRpos, hinv_le1]
      linarith
    have h2 : 0 ≤ R ^ 2 - 1 := by nlinarith [hR2]
    have hsq_eq : (|R| * Real.sqrt (1 - (1 / |R|) ^ 2)) ^ 2 = (Real.sqrt (R ^ 2 - 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
      field_simp [hRne]
      rw [hR2]
    nlinarith [mul_nonneg (le_of_lt hRpos) (Real.sqrt_nonneg (1 - (1 / |R|) ^ 2)),
      Real.sqrt_nonneg (R ^ 2 - 1)]
  calc (1 : ℂ) + (Real.sqrt (R ^ 2 - 1) : ℂ) * Complex.I
      = ((|R| * (1 / |R|) : ℝ) : ℂ) +
          ((|R| * Real.sqrt (1 - (1 / |R|) ^ 2) : ℝ) : ℂ) * Complex.I := by
        rw [hcos, hsin, Complex.ofReal_one]
    _ = ((|R| : ℝ) : ℂ) * (((1 / |R| : ℝ) : ℂ) +
          ((Real.sqrt (1 - (1 / |R|) ^ 2) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring

theorem solution_delay_hopf_characteristic_and_front_stability :
    TargetDelayHopfCharacteristicEquationAndFrontStability := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a1) `|R| < 1`, `τD ≥ 0` implies `Re(lam) < 0`
    intro R τD lam hτD hR hchar
    by_contra hre
    push Not at hre
    have hnorm := congr_arg (fun z : ℂ => ‖z‖) hchar
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs] at hnorm
    have h1 : 1 ≤ ‖lam + 1‖ := by
      have := Complex.re_le_norm (lam + 1)
      simp only [Complex.add_re, Complex.one_re] at this
      linarith
    have h2 : 1 ≤ Real.exp (lam * (τD : ℂ)).re := by
      rw [Real.one_le_exp_iff]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonneg hre hτD
    have hprod : 1 ≤ Real.exp (lam * (τD : ℂ)).re * ‖lam + 1‖ := by nlinarith
    linarith
  · -- (a2) `R = 1`, `τD ≥ 0` implies `Re(lam) ≤ 0` and `(Re(lam) = 0 ↔ lam = 0)`
    intro τD lam hτD hchar
    have hnorm := congr_arg (fun z : ℂ => ‖z‖) hchar
    rw [norm_mul, Complex.norm_exp, norm_one] at hnorm
    have hre_exp : (lam * (τD : ℂ)).re = lam.re * τD := by
      simp [Complex.mul_re]
    rw [hre_exp] at hnorm
    have hle : lam.re ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have h1 : 1 < ‖lam + 1‖ := by
        have := Complex.re_le_norm (lam + 1)
        simp only [Complex.add_re, Complex.one_re] at this
        linarith
      have h2 : 1 ≤ Real.exp (lam.re * τD) :=
        Real.one_le_exp (mul_nonneg (le_of_lt hpos) hτD)
      nlinarith
    refine ⟨hle, ?_⟩
    constructor
    · intro hre0
      rw [hre0, zero_mul, Real.exp_zero, one_mul] at hnorm
      have hnsq : Complex.normSq (lam + 1) = 1 := by
        have hsq : ‖lam + 1‖ ^ 2 = 1 := by rw [hnorm]; norm_num
        rwa [Complex.sq_norm] at hsq
      rw [Complex.normSq_apply] at hnsq
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, hre0,
        zero_add, add_zero] at hnsq
      have him0 : lam.im = 0 := by nlinarith
      exact Complex.ext hre0 him0
    · intro h0
      rw [h0]
      simp
  · -- (b) `R > 1`, `τD ≥ 0`: real positive root via IVT
    intro R τD hτD hR
    let g : ℝ → ℝ := fun x => Real.exp (x * τD) * (x + 1)
    have hcont : ContinuousOn g (Set.Icc 0 R) := by
      have h1 : Continuous g := by
        unfold g
        fun_prop
      exact h1.continuousOn
    have hg0 : g 0 = 1 := by simp [g]
    have hgR : R ≤ g R := by
      unfold g
      have he : 1 ≤ Real.exp (R * τD) := Real.one_le_exp (mul_nonneg (by linarith) hτD)
      nlinarith
    have hmem : R ∈ Set.Icc (g 0) (g R) := ⟨by linarith [hg0], hgR⟩
    obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R) hcont hmem
    have hx_pos : 0 < x := by
      rcases eq_or_lt_of_le hxIcc.1 with rfl | hlt
      · linarith [hg0, hgx]
      · exact hlt
    exact ⟨x, hx_pos, hgx⟩
  · -- (c1) Exact complex Hopf curve for `R < -1`
    intro R k hR
    dsimp only
    have hR2 : 0 < R ^ 2 - 1 := by nlinarith
    set ω : ℝ := Real.sqrt (R ^ 2 - 1)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hR2
    have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
    have habs : |R| = -R := abs_of_neg (by linarith)
    have habs_gt1 : 1 < |R| := by linarith
    set α : ℝ := Real.arccos (1 / |R|)
    set τD : ℝ := (Real.pi - α + 2 * (k : ℝ) * Real.pi) / ω
    refine ⟨hω_pos, ?_, ?_⟩
    · intro hk
      subst hk
      have hinv_pos : 0 < 1 / |R| := div_pos one_pos (by linarith)
      have hα_lt : α < Real.pi / 2 := by
        change Real.arccos (1 / |R|) < Real.pi / 2
        rw [Real.arccos_lt_pi_div_two]
        exact hinv_pos
      have hnum : 0 < Real.pi - α + 2 * ((0 : ℤ) : ℝ) * Real.pi := by
        simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
        linarith [Real.pi_pos]
      exact div_pos hnum hω_pos
    · have hpolar := one_add_sqrt_I_polar R habs_gt1
      have hωτ : ω * τD = Real.pi - α + 2 * (k : ℝ) * Real.pi := by
        change ω * ((Real.pi - α + 2 * (k : ℝ) * Real.pi) / ω) = _
        field_simp [hω_ne]
      have hmul : Complex.exp (Complex.I * (ω : ℂ) * (τD : ℂ)) *
          Complex.exp ((α : ℂ) * Complex.I) = -1 := by
        rw [← Complex.exp_add]
        have harg : Complex.I * (ω : ℂ) * (τD : ℂ) + (α : ℂ) * Complex.I =
            (Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
          have h1 : Complex.I * (ω : ℂ) * (τD : ℂ) = ((ω * τD : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h1, hωτ]
          push_cast
          ring
        rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      calc Complex.exp (Complex.I * (ω : ℂ) * (τD : ℂ)) * (Complex.I * (ω : ℂ) + 1)
          = Complex.exp (Complex.I * (ω : ℂ) * (τD : ℂ)) * ((1 : ℂ) + (ω : ℂ) * Complex.I) := by ring
        _ = ((|R| : ℝ) : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (τD : ℂ)) *
              Complex.exp ((α : ℂ) * Complex.I)) := by
            rw [hpolar]; ring
        _ = ((|R| : ℝ) : ℂ) * (-1) := by rw [hmul]
        _ = (R : ℂ) := by rw [habs]; push_cast; ring
  · -- (c2) Exact complex Hopf curve for `R > 1`
    intro R k hR
    dsimp only
    have hR2 : 0 < R ^ 2 - 1 := by nlinarith
    set ω : ℝ := Real.sqrt (R ^ 2 - 1)
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hR2
    have hω_ne : ω ≠ 0 := ne_of_gt hω_pos
    have habs : |R| = R := abs_of_pos (by linarith)
    have habs_gt1 : 1 < |R| := by linarith
    set α : ℝ := Real.arccos (1 / R)
    set τD : ℝ := (2 * Real.pi - α + 2 * (k : ℝ) * Real.pi) / ω
    refine ⟨hω_pos, ?_, ?_⟩
    · intro hk
      subst hk
      have hα_le : α ≤ Real.pi := Real.arccos_le_pi _
      have hnum : 0 < 2 * Real.pi - α + 2 * ((0 : ℤ) : ℝ) * Real.pi := by
        simp only [Int.cast_zero, mul_zero, zero_mul, add_zero]
        linarith [Real.pi_pos]
      exact div_pos hnum hω_pos
    · have hpolar := one_add_sqrt_I_polar R habs_gt1
      dsimp only at hpolar
      rw [habs] at hpolar
      have hωτ : ω * τD = 2 * Real.pi - α + 2 * (k : ℝ) * Real.pi := by
        change ω * ((2 * Real.pi - α + 2 * (k : ℝ) * Real.pi) / ω) = _
        field_simp [hω_ne]
      have hmul : Complex.exp (Complex.I * (ω : ℂ) * (τD : ℂ)) *
          Complex.exp ((α : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have harg : Complex.I * (ω : ℂ) * (τD : ℂ) + (α : ℂ) * Complex.I =
            ((k + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have h1 : Complex.I * (ω : ℂ) * (τD : ℂ) = ((ω * τD : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [h1, hωτ]
          push_cast
          ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      calc Complex.exp (Complex.I * (ω : ℂ) * (τD : ℂ)) * (Complex.I * (ω : ℂ) + 1)
          = Complex.exp (Complex.I * (ω : ℂ) * (τD : ℂ)) * ((1 : ℂ) + (ω : ℂ) * Complex.I) := by ring
        _ = (R : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (τD : ℂ)) *
              Complex.exp ((α : ℂ) * Complex.I)) := by
            rw [hpolar]; ring
        _ = (R : ℂ) := by rw [hmul, mul_one]
  · -- (d1) Logistic input value and derivative at `x = 0`
    intro I0 s
    refine ⟨?_, ?_⟩
    · unfold logisticInput
      simp only [mul_zero, Real.exp_zero]
      ring
    · unfold logisticInput
      have hlin : HasDerivAt (fun x : ℝ => -s * x) (-s) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-s)
      have hexp : HasDerivAt (fun x : ℝ => Real.exp (-s * x)) (-s) 0 := by
        simpa using hlin.exp
      have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp (-s * x)) (-s) 0 := by
        simpa using hexp.const_add (1 : ℝ)
      have hinv : HasDerivAt (fun x : ℝ => (1 + Real.exp (-s * x))⁻¹) (-(-s) / (1 + Real.exp (-s * 0)) ^ 2) 0 :=
        hden.inv (by norm_num)
      have h1m : HasDerivAt (fun x : ℝ => 1 - 1 / (1 + Real.exp (-s * x)))
          (0 - (-(-s) / (1 + Real.exp (-s * 0)) ^ 2)) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hinv
        refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
        change 1 - 1 / (1 + Real.exp (-s * x)) = 1 - (1 + Real.exp (-s * x))⁻¹
        rw [one_div]
      have hmul := h1m.const_mul I0
      have hval : I0 * (0 - (-(-s) / (1 + Real.exp (-s * 0)) ^ 2)) = -(s * I0) / 4 := by
        simp only [mul_zero, Real.exp_zero]
        ring
      rw [← hval]
      exact hmul
  · -- (d2) Logistic front Hopf interval `I₀ ∈ (-4 J₀ / s, -8 J₀ / s)`
    intro J0 s I0 hJ0 hs hI0
    have hs_ne : s ≠ 0 := ne_of_gt hs
    constructor
    · rintro ⟨hpos, hlt⟩
      have h1 : J0 < -(J0 - -(s * I0) / 4) := by
        have := (div_lt_iff₀ hpos).mp hlt
        linarith
      refine ⟨?_, ?_⟩
      · rw [div_lt_iff₀ hs]; linarith
      · rw [lt_div_iff₀ hs]; linarith
    · rintro ⟨hlo, hhi⟩
      have hlo' : -4 * J0 < I0 * s := (div_lt_iff₀ hs).mp hlo
      have hhi' : I0 * s < -8 * J0 := (lt_div_iff₀ hs).mp hhi
      have hpos : 0 < J0 - -(s * I0) / 4 := by linarith
      refine ⟨hpos, ?_⟩
      rw [div_lt_iff₀ hpos]
      linarith

private lemma gaussianInput_hasDerivAt (I0 σ x : ℝ) :
    HasDerivAt (gaussianInput I0 σ) (gaussianInputDeriv I0 σ x) x := by
  unfold gaussianInput gaussianInputDeriv
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have harg : HasDerivAt (fun t : ℝ => -(t ^ 2) / σ ^ 2) (-(2 * x) / σ ^ 2) x :=
    (hsq.neg).div_const (σ ^ 2)
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / σ ^ 2))
      (Real.exp (-(x ^ 2) / σ ^ 2) * (-(2 * x) / σ ^ 2)) x :=
    harg.exp
  have hmul := hexp.const_mul I0
  have hder : I0 * (Real.exp (-(x ^ 2) / σ ^ 2) * (-(2 * x) / σ ^ 2)) =
      -(2 * x * I0 / σ ^ 2) * Real.exp (-(x ^ 2) / σ ^ 2) := by ring
  rw [← hder]
  exact hmul

theorem solution_1d_pulse_slope_and_breather_slosher_errata_audit :
    Target1DPulseSlopeAndBreatherSlosherErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a1) Exact 1D pulse edge derivative & difference from line 59
    intro J1 W I0 σ a hσ ha hI0 hW
    have hplus : HasDerivAt (fun x : ℝ => W (x + a)) (J1 (2 * a)) a := by
      have hadd : HasDerivAt (fun x : ℝ => x + a) 1 a := (hasDerivAt_id a).add_const a
      have hc := HasDerivAt.comp (h := fun x : ℝ => x + a) a (hW (a + a)) hadd
      have h2a : |a + a| = 2 * a := by
        rw [show a + a = 2 * a by ring, abs_of_pos (by linarith)]
      simpa [Function.comp_def, h2a] using hc
    have hminus : HasDerivAt (fun x : ℝ => W (x - a)) (J1 0) a := by
      have hsub : HasDerivAt (fun x : ℝ => x - a) 1 a := (hasDerivAt_id a).sub_const a
      have hc := HasDerivAt.comp (h := fun x : ℝ => x - a) a (hW (a - a)) hsub
      simpa [Function.comp_def] using hc
    have hI := gaussianInput_hasDerivAt I0 σ a
    refine ⟨(hplus.sub hminus).add hI, ?_, ?_⟩
    · unfold pulseSlopeAbsTrue pulseSlopeAbsPrinted gaussianInputDeriv
      ring
    · have hdiff : pulseSlopeAbsTrue (J1 0) (J1 (2 * a)) I0 σ a -
          pulseSlopeAbsPrinted (J1 0) (J1 (2 * a)) I0 σ a =
          (4 * a * I0 / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2) := by
        unfold pulseSlopeAbsTrue pulseSlopeAbsPrinted gaussianInputDeriv
        ring
      have hpos : 0 < (4 * a * I0 / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2) := by positivity
      linarith
  · -- (a2) Explicit sign-reversal witness for line 59
    unfold pulseSlopeAbsPrinted pulseSlopeAbsTrue gaussianInputDeriv
    have hexp_pos : 0 < Real.exp (-((1 / 2 : ℝ) ^ 2) / (3 / 2) ^ 2) := Real.exp_pos _
    have hexp_ge : (8 / 9 : ℝ) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2) / (3 / 2) ^ 2) := by
      have h := Real.add_one_le_exp (-((1 / 2 : ℝ) ^ 2) / (3 / 2) ^ 2)
      linarith
    constructor <;> nlinarith
  · -- (b1) Exact breather & slosher laws and refutation of lines 199–200 & 210
    intro J0 J2a I0 σ a hσ ha hI0 hUpos
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    have ha_ne : a ≠ 0 := ne_of_gt ha
    have hexp_pos : 0 < Real.exp (-(a ^ 2) / σ ^ 2) := Real.exp_pos _
    have hIderiv_neg : gaussianInputDeriv I0 σ a < 0 := by
      unfold gaussianInputDeriv
      have h1 : 0 < 2 * a * I0 / σ ^ 2 := by positivity
      nlinarith
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Breather iff `I0 < breatherCutoffTrue J0 σ a`
      rw [div_lt_iff₀ hUpos]
      unfold pulseSlopeAbsTrue breatherCutoffTrue gaussianInputDeriv
      have hcancel : (J0 + J2a < -1 * (J0 - J2a - -(2 * a * I0 / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2))) ↔
          (2 * a * I0 / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2) < -2 * J0 := by
        constructor <;> intro h <;> linarith
      rw [hcancel]
      have hfac_pos : 0 < (2 * a / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2) := by positivity
      have hmul_eq : (2 * a * I0 / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2) =
          I0 * ((2 * a / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2)) := by ring
      have hcut_eq : -J0 * (σ ^ 2 / a) * Real.exp (a ^ 2 / σ ^ 2) *
          ((2 * a / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2)) = -2 * J0 := by
        have hexp1 : Real.exp (a ^ 2 / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2) = 1 := by
          rw [← Real.exp_add]
          have : a ^ 2 / σ ^ 2 + -(a ^ 2) / σ ^ 2 = 0 := by ring
          rw [this, Real.exp_zero]
        have hmul1 : -J0 * (σ ^ 2 / a) * Real.exp (a ^ 2 / σ ^ 2) *
            ((2 * a / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2)) =
            (-J0 * (σ ^ 2 / a) * (2 * a / σ ^ 2)) *
              (Real.exp (a ^ 2 / σ ^ 2) * Real.exp (-(a ^ 2) / σ ^ 2)) := by ring
        rw [hmul1, hexp1, mul_one]
        field_simp [hσ_ne, ha_ne]
      rw [hmul_eq, ← hcut_eq]
      exact mul_lt_mul_iff_left₀ hfac_pos
    · -- Slosher iff `-I'(a) < 2(J2a - J0)`
      rw [div_lt_iff₀ hUpos]
      unfold pulseSlopeAbsTrue
      constructor <;> intro h <;> linarith
    · -- Always `(J0 - J2a) / Uabs < 1`
      rw [div_lt_iff₀ hUpos]
      unfold pulseSlopeAbsTrue
      linarith
    · -- Line 199 audit: `J0 < 0 < J2a → printed < 0 < true`
      intro hJ0 hJ2a
      unfold breatherCutoffPrinted breatherCutoffTrue
      have hpos_fac : 0 < (σ ^ 2 / a) * Real.exp (a ^ 2 / σ ^ 2) := by positivity
      constructor <;> nlinarith
    · -- Line 210 audit: `J0 < J2a → I'(a) ≤ 2(J2a - J0)` trivially
      intro hlt
      linarith
  · -- (b2) Concrete line 210 false-positive witness
    dsimp only
    unfold pulseSlopeAbsTrue gaussianInputDeriv
    have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (-((1 / 2 : ℝ) ^ 2) / 1 ^ 2) := by
      have h := Real.add_one_le_exp (-((1 / 2 : ℝ) ^ 2) / 1 ^ 2)
      linarith
    have hUpos : 0 < (-1 / 8 : ℝ) - 1 / 8 - -(2 * (1 / 2) * 2 / 1 ^ 2) * Real.exp (-((1 / 2) ^ 2) / 1 ^ 2) := by
      nlinarith
    refine ⟨by nlinarith, hUpos, ?_⟩
    rw [abs_div, abs_of_pos hUpos, div_lt_one hUpos]
    have habs : |(-1 / 8 : ℝ) - 1 / 8| = 1 / 4 := by norm_num
    rw [habs]
    nlinarith
  · -- (c) Propagation-delay denominator audit (`Pulse.tex` line 214)
    intro J0 J2a ω a c F hJ2a hcond
    have hJ2a_c : (J2a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ2a
    have hnorm_sq : ‖(J0 : ℂ) - F‖ ^ 2 = |J2a| ^ 2 := by
      have h := congr_arg (fun z : ℂ => ‖z‖) hcond
      rw [norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp] at h
      have hre : (-((4 * ω * a / c : ℝ) : ℂ) * Complex.I).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one] at h
      exact h
    have hnorm_num : ‖(J0 : ℂ) - F‖ = |J2a| := by
      nlinarith [norm_nonneg ((J0 : ℂ) - F), abs_nonneg J2a]
    have habs_ne : |J2a| ≠ 0 := abs_ne_zero.mpr hJ2a
    have h1 : ‖((J0 : ℂ) - F) / (J2a : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hnorm_num, div_self habs_ne]
    have h2 : ‖((J0 : ℂ) - F) / ((J2a : ℂ) ^ 2)‖ = 1 / |J2a| := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, hnorm_num]
      field_simp [habs_ne]
    refine ⟨h1, h2, ?_⟩
    intro hne1
    rw [h2]
    intro heq
    apply hne1
    exact ((div_eq_one_iff_eq habs_ne).mp heq).symm
  · -- (d1) 1D Gaussian missing factor `1/2` (`Pulse.tex` line 42)
    intro σ a hσ _ha
    have hσ_ne : σ ≠ 0 := ne_of_gt hσ
    rw [intervalIntegral.integral_const_mul]
    have hsub : (∫ x in (0 : ℝ)..(2 * a), Real.exp (-(x ^ 2) / σ ^ 2)) =
        σ * ∫ u in (0 : ℝ)..(2 * a / σ), Real.exp (-(u ^ 2)) := by
      have hrew : (fun x : ℝ => Real.exp (-(x ^ 2) / σ ^ 2)) =
          (fun x : ℝ => Real.exp (-((x / σ) ^ 2))) := by
        ext x; congr 1; field_simp [hσ_ne]
      rw [hrew]
      have hc := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := 2 * a)
        (f := fun u : ℝ => Real.exp (-(u ^ 2))) hσ_ne
      simpa [zero_div, smul_eq_mul] using hc
    rw [hsub]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
    field_simp [hσ_ne, hpi_ne]
  · -- (d2) 2D angular Jacobian missing factor `2` (`Pulse.tex` line 292)
    intro c0 a Uabs hc0 ha hUabs
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    have heq : (a / Uabs) * ((2 * Real.pi - 0) * c0) = 2 * ((a / Uabs) * ((Real.pi - 0) * c0)) := by ring
    refine ⟨heq, ?_⟩
    intro hbad
    have hprod : (a / Uabs) * (Real.pi * c0) = 0 := by linarith [heq]
    have hnz : (a / Uabs) * (Real.pi * c0) ≠ 0 :=
      mul_ne_zero (div_ne_zero (ne_of_gt ha) (ne_of_gt hUabs))
        (mul_ne_zero (ne_of_gt Real.pi_pos) hc0)
    exact hnz hprod

private lemma transversePsi_hasDerivAt (we wi se si r : ℝ) :
    HasDerivAt (transversePsi we wi se si) (transversePsiDeriv we wi se si r) r := by
  unfold transversePsi transversePsiDeriv
  have h1 : HasDerivAt (fun x : ℝ => -(se ^ 2 * x ^ 2) / 4) (-(se ^ 2 * (2 * r)) / 4) r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    exact ((hsq.const_mul (se ^ 2)).neg).div_const 4
  have h2 : HasDerivAt (fun x : ℝ => -(si ^ 2 * x ^ 2) / 4) (-(si ^ 2 * (2 * r)) / 4) r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
    exact ((hsq.const_mul (si ^ 2)).neg).div_const 4
  have ht1 := h1.exp.const_mul (we / se)
  have ht2 := h2.exp.const_mul (wi / si)
  have hdiff := (ht1.sub ht2).div_const (we / se - wi / si)
  by_cases hse : se = 0
  · subst hse
    by_cases hsi : si = 0
    · subst hsi
      have hder : ((we / 0 * (Real.exp (-(0 ^ 2 * r ^ 2) / 4) * (-(0 ^ 2 * (2 * r)) / 4)) -
          wi / 0 * (Real.exp (-(0 ^ 2 * r ^ 2) / 4) * (-(0 ^ 2 * (2 * r)) / 4))) / (we / 0 - wi / 0)) =
          (-(we * 0 * r / 2) * Real.exp (-(0 ^ 2 * r ^ 2) / 4) +
            (wi * 0 * r / 2) * Real.exp (-(0 ^ 2 * r ^ 2) / 4)) / (we / 0 - wi / 0) := by simp
      rw [← hder]; exact hdiff
    · have hder : ((we / 0 * (Real.exp (-(0 ^ 2 * r ^ 2) / 4) * (-(0 ^ 2 * (2 * r)) / 4)) -
          wi / si * (Real.exp (-(si ^ 2 * r ^ 2) / 4) * (-(si ^ 2 * (2 * r)) / 4))) / (we / 0 - wi / si)) =
          (-(we * 0 * r / 2) * Real.exp (-(0 ^ 2 * r ^ 2) / 4) +
            (wi * si * r / 2) * Real.exp (-(si ^ 2 * r ^ 2) / 4)) / (we / 0 - wi / si) := by
        simp only [div_zero, zero_mul, zero_sub]
        field_simp [hsi]
        ring
      rw [← hder]; exact hdiff
  · by_cases hsi : si = 0
    · subst hsi
      have hder : ((we / se * (Real.exp (-(se ^ 2 * r ^ 2) / 4) * (-(se ^ 2 * (2 * r)) / 4)) -
          wi / 0 * (Real.exp (-(0 ^ 2 * r ^ 2) / 4) * (-(0 ^ 2 * (2 * r)) / 4))) / (we / se - wi / 0)) =
          (-(we * se * r / 2) * Real.exp (-(se ^ 2 * r ^ 2) / 4) +
            (wi * 0 * r / 2) * Real.exp (-(0 ^ 2 * r ^ 2) / 4)) / (we / se - wi / 0) := by
        simp only [div_zero, zero_mul, sub_zero]
        field_simp [hse]
        ring
      rw [← hder]; exact hdiff
    · have hder : ((we / se * (Real.exp (-(se ^ 2 * r ^ 2) / 4) * (-(se ^ 2 * (2 * r)) / 4)) -
          wi / si * (Real.exp (-(si ^ 2 * r ^ 2) / 4) * (-(si ^ 2 * (2 * r)) / 4))) / (we / se - wi / si)) =
          (-(we * se * r / 2) * Real.exp (-(se ^ 2 * r ^ 2) / 4) +
            (wi * si * r / 2) * Real.exp (-(si ^ 2 * r ^ 2) / 4)) / (we / se - wi / si) := by
        have hA : we / se * (Real.exp (-(se ^ 2 * r ^ 2) / 4) * (-(se ^ 2 * (2 * r)) / 4)) =
            -(we * se * r / 2) * Real.exp (-(se ^ 2 * r ^ 2) / 4) := by
          field_simp [hse]; ring
        have hB : wi / si * (Real.exp (-(si ^ 2 * r ^ 2) / 4) * (-(si ^ 2 * (2 * r)) / 4)) =
            -(wi * si * r / 2) * Real.exp (-(si ^ 2 * r ^ 2) / 4) := by
          field_simp [hsi]; ring
        rw [hA, hB]
        ring
      rw [← hder]; exact hdiff

theorem solution_transverse_front_instability_and_line180_audit :
    TargetTransverseFrontInstabilityAndLine180Audit := by
  refine ⟨?_, ?_, ?_⟩
  · -- (a) Boundary value, derivative, decay at infinity
    intro we wi se si _hwe _hwi hse hsi hne
    have hden_ne : we / se - wi / si ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨?_, fun r => transversePsi_hasDerivAt we wi se si r, ?_⟩
    · unfold transversePsi
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero,
        zero_div, Real.exp_zero, mul_one]
      exact div_self hden_ne
    · have hexp0 : ∀ s : ℝ, 0 < s →
          Tendsto (fun r : ℝ => Real.exp (-(s ^ 2 * r ^ 2) / 4)) atTop (𝓝 0) := by
        intro s hs
        have hsq_top : Tendsto (fun r : ℝ => r ^ 2) atTop atTop :=
          tendsto_atTop_atTop.mpr fun b =>
            ⟨max b 1, fun x hx => by nlinarith [le_max_left b 1, le_max_right b 1]⟩
        have hbot : Tendsto (fun r : ℝ => -(s ^ 2 * r ^ 2) / 4) atTop atBot := by
          have hc : -(s ^ 2) / 4 < 0 := by
            have : 0 < s ^ 2 := sq_pos_of_pos hs
            linarith
          have h := Tendsto.const_mul_atTop_of_neg hc hsq_top
          refine h.congr fun r => by ring
        exact Real.tendsto_exp_atBot.comp hbot
      have ht1 := (hexp0 se hse).const_mul (we / se)
      have ht2 := (hexp0 si hsi).const_mul (wi / si)
      have hsub : Tendsto (fun r : ℝ =>
          ((we / se) * Real.exp (-(se ^ 2 * r ^ 2) / 4) -
            (wi / si) * Real.exp (-(si ^ 2 * r ^ 2) / 4)) / (we / se - wi / si)) atTop (𝓝 0) := by
        simpa using (ht1.sub ht2).div_const (we / se - wi / si)
      exact hsub
  · -- (b) Inverse Mexican hat global extrema
    intro we wi se si hwe hwi hsi hlt hJ0
    dsimp only
    have hse : 0 < se := lt_trans hsi hlt
    have hden_pos : 0 < we / se - wi / si := by linarith
    have hse_ne : se ≠ 0 := ne_of_gt hse
    have hsi_ne : si ≠ 0 := ne_of_gt hsi
    have hdiff_sq : 0 < se ^ 2 - si ^ 2 := by nlinarith
    have hratio_gt1 : 1 < (we * se) / (wi * si) := by
      rw [one_lt_div (mul_pos hwi hsi)]
      have h1 : wi * se < we * si := by
        have := (div_lt_div_iff₀ hsi hse).mp hJ0
        linarith
      have h2 : wi * si * si < wi * se * se := by nlinarith
      have h3 : we * si * si < we * se * se := by nlinarith
      nlinarith
    have hlog_pos : 0 < Real.log ((we * se) / (wi * si)) := Real.log_pos hratio_gt1
    set rStar : ℝ := transverseCriticalWavenumber we wi se si
    have hrStar_sq : rStar ^ 2 = (4 / (se ^ 2 - si ^ 2)) * Real.log ((we * se) / (wi * si)) := by
      unfold rStar transverseCriticalWavenumber
      exact Real.sq_sqrt (by positivity)
    have hrStar_pos : 0 < rStar := by
      unfold rStar transverseCriticalWavenumber
      exact Real.sqrt_pos.mpr (by positivity)
    -- Sign characterization of `transversePsiDeriv` for `r > 0`
    have hderiv_sign : ∀ r : ℝ, 0 < r →
        (transversePsiDeriv we wi se si r < 0 ↔ r < rStar) ∧
        (0 < transversePsiDeriv we wi se si r ↔ rStar < r) ∧
        (transversePsiDeriv we wi se si r = 0 ↔ r = rStar) := by
      intro r hr
      unfold transversePsiDeriv
      have hfac : 0 < (wi * si * r / 2) * Real.exp (-(se ^ 2 * r ^ 2) / 4) := by positivity
      have hexp_split : Real.exp (-(si ^ 2 * r ^ 2) / 4) =
          Real.exp ((se ^ 2 - si ^ 2) * r ^ 2 / 4) * Real.exp (-(se ^ 2 * r ^ 2) / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      have hnum_eq : -(we * se * r / 2) * Real.exp (-(se ^ 2 * r ^ 2) / 4) +
          (wi * si * r / 2) * Real.exp (-(si ^ 2 * r ^ 2) / 4) =
          ((wi * si * r / 2) * Real.exp (-(se ^ 2 * r ^ 2) / 4)) *
            (Real.exp ((se ^ 2 - si ^ 2) * r ^ 2 / 4) - (we * se) / (wi * si)) := by
        rw [hexp_split]
        field_simp [ne_of_gt hwi, hsi_ne]
        ring
      have hcrit_eq : Real.exp ((se ^ 2 - si ^ 2) * rStar ^ 2 / 4) = (we * se) / (wi * si) := by
        rw [hrStar_sq]
        have harg : (se ^ 2 - si ^ 2) * (4 / (se ^ 2 - si ^ 2) * Real.log ((we * se) / (wi * si))) / 4 =
            Real.log ((we * se) / (wi * si)) := by
          field_simp [ne_of_gt hdiff_sq]
        rw [harg, Real.exp_log (div_pos (mul_pos hwe hse) (mul_pos hwi hsi))]
      have hlt_exp : Real.exp ((se ^ 2 - si ^ 2) * r ^ 2 / 4) < (we * se) / (wi * si) ↔ r < rStar := by
        rw [← hcrit_eq, Real.exp_lt_exp,
          div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4),
          mul_lt_mul_iff_right₀ hdiff_sq]
        constructor <;> intro h <;> nlinarith [hr, hrStar_pos]
      have hgt_exp : (we * se) / (wi * si) < Real.exp ((se ^ 2 - si ^ 2) * r ^ 2 / 4) ↔ rStar < r := by
        rw [← hcrit_eq, Real.exp_lt_exp,
          div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4),
          mul_lt_mul_iff_right₀ hdiff_sq]
        constructor <;> intro h <;> nlinarith [hr, hrStar_pos]
      have heq_exp : Real.exp ((se ^ 2 - si ^ 2) * r ^ 2 / 4) = (we * se) / (wi * si) ↔ r = rStar := by
        rw [← hcrit_eq, Real.exp_eq_exp]
        constructor
        · intro h
          have h1 : (se ^ 2 - si ^ 2) * r ^ 2 = (se ^ 2 - si ^ 2) * rStar ^ 2 := by linarith
          have hsq : r ^ 2 = rStar ^ 2 := mul_left_cancel₀ (ne_of_gt hdiff_sq) h1
          nlinarith [hr, hrStar_pos]
        · intro h; rw [h]
      rw [hnum_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [div_neg_iff]
        constructor
        · rintro (⟨_, hneg⟩ | ⟨hnum, _⟩)
          · exact absurd hden_pos (not_lt.mpr (le_of_lt hneg))
          · have hsub_neg : Real.exp ((se ^ 2 - si ^ 2) * r ^ 2 / 4) - (we * se) / (wi * si) < 0 :=
              neg_of_mul_neg_right hnum (le_of_lt hfac)
            exact hlt_exp.mp (sub_neg.mp hsub_neg)
        · intro h
          right
          exact ⟨mul_neg_of_pos_of_neg hfac (sub_neg.mpr (hlt_exp.mpr h)), hden_pos⟩
      · rw [div_pos_iff]
        constructor
        · rintro (⟨hnum, _⟩ | ⟨_, hneg⟩)
          · have hsub_pos : 0 < Real.exp ((se ^ 2 - si ^ 2) * r ^ 2 / 4) - (we * se) / (wi * si) :=
              pos_of_mul_pos_right hnum (le_of_lt hfac)
            exact hgt_exp.mp (sub_pos.mp hsub_pos)
          · exact absurd hden_pos (not_lt.mpr (le_of_lt hneg))
        · intro h
          left
          exact ⟨mul_pos hfac (sub_pos.mpr (hgt_exp.mpr h)), hden_pos⟩
      · rw [div_eq_zero_iff]
        constructor
        · intro h
          rcases h with h0 | hden0
          · have hsub := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hfac)
            exact heq_exp.mp (sub_eq_zero.mp hsub)
          · exact absurd hden0 (ne_of_gt hden_pos)
        · intro h
          left
          rw [heq_exp.mpr h, sub_self, mul_zero]
    have hderiv_zero : transversePsiDeriv we wi se si rStar = 0 :=
      (hderiv_sign rStar hrStar_pos).2.2.mpr rfl
    refine ⟨?_, hrStar_pos, hderiv_zero,
      fun r hr => (hderiv_sign r hr).1,
      fun r hr => (hderiv_sign r hr).2.1, ?_, ?_⟩
    · -- `∀ r > 0, Ψ(r) < 1`
      intro r hr
      unfold transversePsi
      rw [div_lt_one hden_pos]
      have hexp_lt : Real.exp (-(se ^ 2 * r ^ 2) / 4) < Real.exp (-(si ^ 2 * r ^ 2) / 4) := by
        apply Real.exp_lt_exp.mpr
        nlinarith [sq_pos_of_pos hr]
      have hexp_lt1 : Real.exp (-(si ^ 2 * r ^ 2) / 4) < 1 := by
        rw [Real.exp_lt_one_iff]
        have : 0 < si ^ 2 * r ^ 2 := mul_pos (sq_pos_of_pos hsi) (sq_pos_of_pos hr)
        linarith
      have h1 : (we / se) * Real.exp (-(se ^ 2 * r ^ 2) / 4) <
          (we / se) * Real.exp (-(si ^ 2 * r ^ 2) / 4) :=
        mul_lt_mul_of_pos_left hexp_lt (div_pos hwe hse)
      nlinarith
    · -- Global minimum on `[0, ∞)` via antitone on `[0, rStar]` and monotone on `[rStar, ∞)`
      have hcont : Continuous (transversePsi we wi se si) :=
        continuous_iff_continuousAt.mpr fun x => (transversePsi_hasDerivAt we wi se si x).continuousAt
      have hanti : AntitoneOn (transversePsi we wi se si) (Set.Icc 0 rStar) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 rStar) hcont.continuousOn
        · exact fun x _ => (transversePsi_hasDerivAt we wi se si x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(transversePsi_hasDerivAt we wi se si x).deriv]
          exact le_of_lt ((hderiv_sign x hx.1).1.mpr hx.2)
      have hmono : MonotoneOn (transversePsi we wi se si) (Set.Ici rStar) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici rStar) hcont.continuousOn
        · exact fun x _ => (transversePsi_hasDerivAt we wi se si x).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          rw [(transversePsi_hasDerivAt we wi se si x).deriv]
          exact le_of_lt ((hderiv_sign x (lt_trans hrStar_pos hx)).2.1.mpr hx)
      intro r hr
      rcases le_or_gt r rStar with hle | hgt
      · exact hanti ⟨hr, hle⟩ ⟨le_of_lt hrStar_pos, le_rfl⟩ hle
      · exact hmono (Set.mem_Ici.mpr le_rfl) (le_of_lt hgt) (le_of_lt hgt)
    · -- `Ψ(rStar) < 0`
      unfold transversePsi
      rw [div_neg_iff]
      right
      refine ⟨?_, hden_pos⟩
      have hcrit_eq : Real.exp ((se ^ 2 - si ^ 2) * rStar ^ 2 / 4) = (we * se) / (wi * si) := by
        rw [hrStar_sq]
        have harg : (se ^ 2 - si ^ 2) * (4 / (se ^ 2 - si ^ 2) * Real.log ((we * se) / (wi * si))) / 4 =
            Real.log ((we * se) / (wi * si)) := by
          field_simp [ne_of_gt hdiff_sq]
        rw [harg, Real.exp_log (div_pos (mul_pos hwe hse) (mul_pos hwi hsi))]
      have hexp_rel : (we * se) * Real.exp (-(se ^ 2 * rStar ^ 2) / 4) =
          (wi * si) * Real.exp (-(si ^ 2 * rStar ^ 2) / 4) := by
        have hsplit : Real.exp (-(si ^ 2 * rStar ^ 2) / 4) =
            Real.exp ((se ^ 2 - si ^ 2) * rStar ^ 2 / 4) * Real.exp (-(se ^ 2 * rStar ^ 2) / 4) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit, hcrit_eq]
        field_simp [ne_of_gt hwi, hsi_ne]
      have hrew : (we / se) * Real.exp (-(se ^ 2 * rStar ^ 2) / 4) =
          (si ^ 2 / se ^ 2) * ((wi / si) * Real.exp (-(si ^ 2 * rStar ^ 2) / 4)) := by
        have h1 : (we / se) * Real.exp (-(se ^ 2 * rStar ^ 2) / 4) =
            (1 / se ^ 2) * ((we * se) * Real.exp (-(se ^ 2 * rStar ^ 2) / 4)) := by
          field_simp [hse_ne]
        rw [h1, hexp_rel]
        field_simp [hse_ne, hsi_ne]
      rw [hrew]
      have hterm_pos : 0 < (wi / si) * Real.exp (-(si ^ 2 * rStar ^ 2) / 4) := by positivity
      have hrat_lt1 : si ^ 2 / se ^ 2 < 1 := by
        rw [div_lt_one (sq_pos_of_pos hse)]
        nlinarith
      nlinarith
  · -- (c) Published Erratum Audit of `Front.tex` line 180
    refine ⟨by norm_num, ?_⟩
    unfold transversePsi
    have he1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 ^ 2 * 1 ^ 2) / 4) := by
      have h := Real.add_one_le_exp (-(1 ^ 2 * 1 ^ 2 : ℝ) / 4)
      linarith
    have he2 : Real.exp (-(2 ^ 2 * 1 ^ 2) / 4) < 1 / 2 := by
      have hsimp : -(2 ^ 2 * (1 : ℝ) ^ 2) / 4 = -1 := by norm_num
      rw [hsimp, Real.exp_neg]
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : (Real.exp 1)⁻¹ < (2 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he
      linarith
    have hval : ((1 / 1) * Real.exp (-(1 ^ 2 * 1 ^ 2) / 4) -
        (1 / 2) * Real.exp (-(2 ^ 2 * 1 ^ 2) / 4)) / (1 / 1 - 1 / 2) =
        2 * Real.exp (-(1 ^ 2 * 1 ^ 2) / 4) - Real.exp (-(2 ^ 2 * 1 ^ 2) / 4) := by ring
    rw [hval]
    linarith

theorem solution_nonmonotonous_front_factorization_and_mode2_audit :
    TargetNonMonotonousFrontFactorizationAndMode2Audit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m1 m2 m3 m4 m5
    unfold detCentro
    ring
  · intro G γ1 γ2 J0 J1 J2 E1
    unfold detCentro
    ring
  · intro J0 J1 J2 hpos
    rw [one_div_mul_eq_div, div_lt_iff₀ hpos]
    constructor <;> intro h <;> linarith
  · intro J0 J1 J2 h1 h2
    have halpha : nmAlphaInf J0 J1 J2 = 1 + nmBetaInf J0 J1 J2 := by
      unfold nmAlphaInf nmBetaInf
      set d1 : ℝ := J0 + J2 - J1
      set d2 : ℝ := J0 - 2 * J1
      have hd1 : d1 ≠ 0 := h1
      have hd2 : d2 ≠ 0 := h2
      field_simp [hd1, hd2]
      dsimp only [d1, d2]
      ring
    refine ⟨halpha, ?_, ?_, ?_⟩
    · intro G
      rw [halpha]
      push_cast
      ring
    · rw [halpha]
      ring
    · rw [halpha]
      have : (1 + nmBetaInf J0 J1 J2) ^ 2 - 4 * nmBetaInf J0 J1 J2 =
          (1 - nmBetaInf J0 J1 J2) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
  · intro J0 J1 J2 u v h1 h2
    dsimp only
    set γ1 : ℝ := 1 / (J0 + J2 - J1)
    set γ2 : ℝ := 1 / (J0 - 2 * J1)
    have hγ1_ne : γ1 ≠ 0 := one_div_ne_zero h1
    have hγ2_ne : γ2 ≠ 0 := one_div_ne_zero h2
    have hrow1 : (1 - γ1 * J0 - γ1 * J2) * u - γ2 * J1 * v = -J1 * (γ1 * u + γ2 * v) := by
      unfold γ1 γ2
      set d1 : ℝ := J0 + J2 - J1
      set d2 : ℝ := J0 - 2 * J1
      have hd1 : d1 ≠ 0 := h1
      have hd2 : d2 ≠ 0 := h2
      field_simp [hd1, hd2]
      dsimp only [d1, d2]
      ring
    have hrow2 : -2 * γ1 * J1 * u + (1 - γ2 * J0) * v = -2 * J1 * (γ1 * u + γ2 * v) := by
      unfold γ1 γ2
      set d1 : ℝ := J0 + J2 - J1
      set d2 : ℝ := J0 - 2 * J1
      have hd1 : d1 ≠ 0 := h1
      have hd2 : d2 ≠ 0 := h2
      field_simp [hd1, hd2]
      dsimp only [d1, d2]
      ring
    refine ⟨hrow1, hrow2, ?_, ?_, ?_⟩
    · intro hker
      rw [hrow1, hrow2, hker]
      constructor <;> ring
    · intro hJ1 hu hmode2
      have hres : (1 - γ1 * J0 - γ1 * J2) * u - γ2 * J1 * v = -3 * γ1 * J1 * u := by
        rw [hrow1, hmode2]; ring
      refine ⟨hres, ?_⟩
      rw [hres]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hγ1_ne) hJ1) hu
    · intro hJ1 hJ12 hu hmode2
      have hv_eq : v = 2 * γ1 / γ2 * u := by
        field_simp [hγ2_ne]
        linarith
      have hres : -2 * γ1 * J1 * u + (nmBetaInf J0 J1 J2 - γ2 * J0) * v =
          -2 * γ1 ^ 2 * J1 * (J1 + J2) * u := by
        rw [hv_eq]
        unfold nmBetaInf γ1 γ2
        set d1 : ℝ := J0 + J2 - J1
        set d2 : ℝ := J0 - 2 * J1
        have hd1 : d1 ≠ 0 := h1
        have hd2 : d2 ≠ 0 := h2
        field_simp [hd1, hd2]
        dsimp only [d1, d2]
        ring
      refine ⟨hres, ?_⟩
      rw [hres]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hγ1_ne)) hJ1) hJ12) hu

end BioProblems.Proofs.PulsatileDelayedNeuralFieldBumps
