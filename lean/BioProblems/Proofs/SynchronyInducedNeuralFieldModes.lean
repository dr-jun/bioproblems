import BioProblems.Statements.SynchronyInducedNeuralFieldModes

/-!
# Formal Proofs for Synchrony-Induced Modes of Oscillation in QIF Neural Fields

Complete machine-verified Lean 4.33.1 + Mathlib proofs of all 5 analytical theorem suites and
the verbatim conjugate-sign erratum in `Eq. (B13)` (`ring4.tex` L1866-L1881) for
Esnaola-Acebes, Roxin, Avitabile, and Montbrio (2017, *Phys. Rev. E* 96:052407, `arXiv:1708.08672`).
-/

namespace BioProblems.SynchronyInducedNeuralFieldModes

noncomputable section

/-! ### Suite 1: Dimensionless QIF-NFM Homogeneous Quartic & Explicit `j_0 = 0` Root (`Eqs. eq:rshs-quartic, eq:rshs-j00`) -/

theorem solution_qif_nfm_shs_quartic_and_explicit_root :
    (∀ piVal etaTilde j0 r v : ℝ, 0 < piVal → 0 < r →
      qifRDot piVal r v = 0 →
      (qifVDot piVal etaTilde j0 r v = 0 ↔ shsQuartic piVal etaTilde j0 r = 0)) ∧
    (∀ piVal etaTilde : ℝ, 0 < piVal →
      0 < rStarJ0Zero piVal etaTilde ∧
      shsQuartic piVal etaTilde 0 (rStarJ0Zero piVal etaTilde) = 0) := by
  refine ⟨?_, ?_⟩
  · intro piVal etaTilde j0 r v hpi hr hrd
    unfold qifRDot at hrd
    have hpi0 : piVal ≠ 0 := ne_of_gt hpi
    have hr0 : r ≠ 0 := ne_of_gt hr
    have hv : v = -(1 / (2 * piVal * r)) := by
      have hmul := congrArg (fun x => piVal * x) hrd
      have : piVal * (1 / piVal + 2 * v * r) = 1 + 2 * piVal * r * v := by
        rw [mul_add, mul_one_div_cancel hpi0]; ring
      rw [← neg_div, eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hpi0) hr0)]
      linarith
    unfold qifVDot shsQuartic
    rw [hv]
    have hrel : (-(1 / (2 * piVal * r))) ^ 2 + etaTilde - piVal ^ 2 * r ^ 2 + j0 * r =
        -(shsQuartic piVal etaTilde j0 r) / r ^ 2 := by
      unfold shsQuartic
      field_simp [hpi0, hr0]
      ring
    unfold shsQuartic at hrel
    rw [hrel, neg_div, neg_eq_zero, div_eq_zero_iff]
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
    exact ⟨fun h => h.resolve_right hr2, fun h => Or.inl h⟩
  · intro piVal etaTilde hpi
    unfold rStarJ0Zero shsQuartic
    have hsq1 : etaTilde < Real.sqrt (etaTilde ^ 2 + 1) := by
      have h1 : etaTilde ^ 2 < etaTilde ^ 2 + 1 := by linarith
      have h2 : |etaTilde| < Real.sqrt (etaTilde ^ 2 + 1) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
      exact lt_of_le_of_lt (le_abs_self etaTilde) h2
    have hrad : 0 < etaTilde + Real.sqrt (etaTilde ^ 2 + 1) := by
      have h1 : -etaTilde < Real.sqrt (etaTilde ^ 2 + 1) := by
        have : |-etaTilde| < Real.sqrt (etaTilde ^ 2 + 1) := by
          rw [abs_neg, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
        exact lt_of_le_of_lt (le_abs_self _) this
      linarith
    have hden : 0 < piVal * Real.sqrt 2 := mul_pos hpi (Real.sqrt_pos.mpr (by norm_num))
    refine ⟨div_pos (Real.sqrt_pos.mpr hrad) hden, ?_⟩
    set S := Real.sqrt (etaTilde ^ 2 + 1)
    have hS2 : S ^ 2 = etaTilde ^ 2 + 1 := Real.sq_sqrt (by positivity)
    set R := Real.sqrt (etaTilde + S)
    have hR2 : R ^ 2 = etaTilde + S := Real.sq_sqrt (le_of_lt hrad)
    have h2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpi0 : piVal ≠ 0 := ne_of_gt hpi
    have h20 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hpow2 : (R / (piVal * Real.sqrt 2)) ^ 2 = (etaTilde + S) / (2 * piVal ^ 2) := by
      rw [div_pow, mul_pow, hR2, h2sq]; ring
    have hpow4 : (R / (piVal * Real.sqrt 2)) ^ 4 = (etaTilde + S) ^ 2 / (4 * piVal ^ 4) := by
      have : (R / (piVal * Real.sqrt 2)) ^ 4 = ((R / (piVal * Real.sqrt 2)) ^ 2) ^ 2 := by ring
      rw [this, hpow2, div_pow]; ring
    rw [hpow4, hpow2]
    have hnum : (etaTilde + S) ^ 2 - 2 * etaTilde * (etaTilde + S) - 1 = 0 := by nlinarith
    have hpi2 : piVal ^ 2 ≠ 0 := pow_ne_zero 2 hpi0
    have hpi4 : piVal ^ 4 ≠ 0 := pow_ne_zero 4 hpi0
    calc piVal ^ 2 * ((etaTilde + S) ^ 2 / (4 * piVal ^ 4)) - 0 * (R / (piVal * Real.sqrt 2)) ^ 3 -
          etaTilde * ((etaTilde + S) / (2 * piVal ^ 2)) - 1 / (4 * piVal ^ 2)
        = ((etaTilde + S) ^ 2 - 2 * etaTilde * (etaTilde + S) - 1) / (4 * piVal ^ 2) := by
            field_simp [hpi0, hpi2, hpi4]; ring
      _ = 0 := by rw [hnum, zero_div]

/-! ### Suite 2: `2x2` Spatial Mode Characteristic Polynomial & Oscillatory Threshold (`Eqs. eq:jacobian, eq:mu0, Jc`) -/

theorem solution_2x2_jacobian_eigenvalues_and_oscillation_threshold :
    -- Exact equivalence of `det(mu I - L_*)` with the squared-discriminant form
    (∀ piVal rStar vStar jK mu : ℝ,
      (mu - 2 * vStar) * (mu - 2 * vStar) - 2 * rStar * (jK - 2 * piVal ^ 2 * rStar) =
        modeCharPoly piVal rStar vStar jK mu) ∧
    -- Oscillatory (negative discriminant) regime iff `jK < jOsc = 2 pi^2 r_*`
    (∀ piVal rStar jK : ℝ, 0 < rStar →
      (2 * rStar * (jK - 2 * piVal ^ 2 * rStar) < 0 ↔ jK < jOsc piVal rStar)) ∧
    -- Real eigenvalues `mu_{K+-}` satisfy `modeCharPoly = 0` whenever `jOsc <= jK`
    (∀ piVal rStar vStar jK sgn : ℝ, 0 < piVal → 0 < rStar → jOsc piVal rStar ≤ jK → sgn ^ 2 = 1 →
      modeCharPoly piVal rStar vStar jK
        (2 * vStar + sgn * (2 * piVal * rStar * Real.sqrt (jK / (2 * piVal ^ 2 * rStar) - 1))) = 0) := by
  refine ⟨fun _ _ _ _ _ => by unfold modeCharPoly; ring, ?_, ?_⟩
  · intro piVal rStar jK hr
    unfold jOsc
    constructor <;> intro h <;> nlinarith
  · intro piVal rStar vStar jK sgn hpi hr hge hsgn
    unfold modeCharPoly
    unfold jOsc at hge
    have hden : 0 < 2 * piVal ^ 2 * rStar := by positivity
    have hnn : 0 ≤ jK / (2 * piVal ^ 2 * rStar) - 1 := by
      have : 1 ≤ jK / (2 * piVal ^ 2 * rStar) := (one_le_div hden).mpr hge
      linarith
    have hsq : (Real.sqrt (jK / (2 * piVal ^ 2 * rStar) - 1)) ^ 2 = jK / (2 * piVal ^ 2 * rStar) - 1 :=
      Real.sq_sqrt hnn
    have hden0 : 2 * piVal ^ 2 * rStar ≠ 0 := ne_of_gt hden
    have hcalc : (2 * vStar + sgn * (2 * piVal * rStar * Real.sqrt (jK / (2 * piVal ^ 2 * rStar) - 1)) - 2 * vStar) ^ 2 =
        sgn ^ 2 * (4 * piVal ^ 2 * rStar ^ 2) * (Real.sqrt (jK / (2 * piVal ^ 2 * rStar) - 1)) ^ 2 := by ring
    rw [hcalc, hsgn, one_mul, hsq]
    have hmul : 4 * piVal ^ 2 * rStar ^ 2 * (jK / (2 * piVal ^ 2 * rStar) - 1) =
        2 * rStar * (jK - 2 * piVal ^ 2 * rStar) := by
      have : 4 * piVal ^ 2 * rStar ^ 2 = (2 * rStar) * (2 * piVal ^ 2 * rStar) := by ring
      rw [this, mul_assoc, mul_sub, mul_div_cancel₀ jK hden0, mul_one]
    linarith

/-! ### Suite 3: Turing Bifurcation Threshold Exact Formula & Strict Hierarchy `0 < jOsc < jTuring` (`Eqs. Jc, JT`) -/

theorem solution_turing_bifurcation_threshold_strict_order :
    -- Zero-eigenvalue Turing bifurcation `modeCharPoly ... 0 = 0` at `v_* = -1 / (2 pi r_*)` holds iff `jK = jTuring`
    (∀ piVal rStar jK : ℝ, 0 < piVal → 0 < rStar →
      (modeCharPoly piVal rStar (-(1 / (2 * piVal * rStar))) jK 0 = 0 ↔ jK = jTuring piVal rStar)) ∧
    -- Strict physiological hierarchy: Turing threshold strictly exceeds oscillatory boundary (`0 < jOsc < jTuring`)
    (∀ piVal rStar : ℝ, 0 < piVal → 0 < rStar →
      0 < jOsc piVal rStar ∧ jOsc piVal rStar < jTuring piVal rStar) := by
  refine ⟨?_, ?_⟩
  · intro piVal rStar jK hpi hr
    unfold modeCharPoly jTuring
    have hpi0 : piVal ≠ 0 := ne_of_gt hpi
    have hr0 : rStar ≠ 0 := ne_of_gt hr
    have hrel : (0 - 2 * -(1 / (2 * piVal * rStar))) ^ 2 - 2 * rStar * (jK - 2 * piVal ^ 2 * rStar) =
        2 * rStar * ((2 * piVal ^ 2 * rStar + 1 / (2 * piVal ^ 2 * rStar ^ 3)) - jK) := by
      field_simp [hpi0, hr0]
      ring
    rw [hrel, mul_eq_zero]
    have h2r : 2 * rStar ≠ 0 := by positivity
    constructor
    · rintro (h0 | h1)
      · exact absurd h0 h2r
      · linarith
    · intro heq; right; linarith
  · intro piVal rStar hpi hr
    unfold jOsc jTuring
    exact ⟨by positivity, by linarith [show 0 < 1 / (2 * piVal ^ 2 * rStar ^ 3) by positivity]⟩

/-! ### Suite 4: `4x4` E-I Jacobian Symmetric Mode Reduction & Critical Biorthogonality (`Eqs. eq:linear_ei, eq:cr_eigenmode, eq:lne`) -/

theorem solution_4x4_ei_jacobian_mode_decoupling :
    -- Symmetric E-I perturbation `(a, b, a, b)` decouples into the exact effective `2x2` Jacobian with net coupling `jKe - jKi`!
    (∀ piVal rStar vStar jKe jKi a b : ℂ,
      eiJacAction piVal rStar vStar jKe jKi a b a b =
        (2 * vStar * a + 2 * rStar * b,
         (jKe - jKi - 2 * piVal ^ 2 * rStar) * a + 2 * vStar * b,
         2 * vStar * a + 2 * rStar * b,
         (jKe - jKi - 2 * piVal ^ 2 * rStar) * a + 2 * vStar * b)) ∧
    -- Critical left/right eigenvector normalization `u_c^dagger . u_c = pi * ((-v_*) r_* + r_* (-v_*)) = 1` (`L1922, L1941`)
    (∀ piVal rStar vStar : ℝ, 0 < piVal → qifRDot piVal rStar vStar = 0 →
      piVal * ((-vStar) * rStar + rStar * (-vStar)) = 1) := by
  refine ⟨fun _ _ _ _ _ _ _ => by unfold eiJacAction; ext <;> ring, ?_⟩
  intro piVal rStar vStar hpi hrd
  unfold qifRDot at hrd
  have hpi0 : piVal ≠ 0 := ne_of_gt hpi
  have hmul := congrArg (fun x => piVal * x) hrd
  have h1 : piVal * (1 / piVal + 2 * vStar * rStar) = 1 + 2 * piVal * vStar * rStar := by
    rw [mul_add, mul_one_div_cancel hpi0]; ring
  linarith

/-! ### Suite 5: Verbatim Published Erratum in `Eq. (B13)` (`L1866-L1881` Conjugate-Sign Mismatch of `u_{K perp}`) -/

theorem solution_verbatim_erratum_orthogonal_eigenvector_conjugate_sign :
    -- Evaluating `L_EI` on printed `u_{K perp} = (I * jKi, pi * jKi, I * jKe, pi * jKe)` (`L1866-L1872`)
    -- gives EXACT eigenvalue `conj(mu_perp) = 2 v_* - I * 2 pi r_*` (NOT printed `mu_perp = 2 v_* + I * 2 pi r_*` of `L1880`)!
    (∀ piVal rStar vStar jKe jKi : ℂ,
      let muConj : ℂ := 2 * vStar - Complex.I * 2 * piVal * rStar
      eiJacAction piVal rStar vStar jKe jKi
        (Complex.I * jKi) (piVal * jKi) (Complex.I * jKe) (piVal * jKe) =
        (muConj * (Complex.I * jKi), muConj * (piVal * jKi),
         muConj * (Complex.I * jKe), muConj * (piVal * jKe))) ∧
    -- Concrete discrepancy against printed `mu_perp = 2 v_* + I * 2 pi r_*` on component 1:
    -- `LHS_1 - mu_perp * (I * jKi) = 4 * piVal * rStar * jKi != 0` whenever `piVal, rStar, jKi != 0`!
    (∀ piVal rStar vStar jKe jKi : ℂ,
      let muPrinted : ℂ := 2 * vStar + Complex.I * 2 * piVal * rStar
      (eiJacAction piVal rStar vStar jKe jKi
        (Complex.I * jKi) (piVal * jKi) (Complex.I * jKe) (piVal * jKe)).1 -
        muPrinted * (Complex.I * jKi) = 4 * piVal * rStar * jKi) := by
  refine ⟨?_, ?_⟩
  · intro piVal rStar vStar jKe jKi
    dsimp only
    unfold eiJacAction
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · linear_combination (2 * piVal * rStar * jKi) * hI2
    · ring
    · linear_combination (2 * piVal * rStar * jKe) * hI2
    · ring
  · intro piVal rStar vStar jKe jKi
    dsimp only
    unfold eiJacAction
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-2 * piVal * rStar * jKi) * hI2

end

end BioProblems.SynchronyInducedNeuralFieldModes
