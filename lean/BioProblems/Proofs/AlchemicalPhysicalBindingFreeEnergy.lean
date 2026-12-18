import BioProblems.Statements.AlchemicalPhysicalBindingFreeEnergy
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Formal Proofs for Alchemical (DDM) vs. Physical Pathway (PMF) Absolute Binding Free Energy

Machine-verified Lean 4.33.1 + Mathlib proofs for all 7 theorem suites analyzing and auditing
N. Deng, D. Cui, B. W. Zhang, J. Xia, J. Cruz & R. Levy (2018),
*Comparing Alchemical and Physical Pathway Methods for Computing the Absolute Binding Free Energy
of Charged Ligands*, *Phys. Chem. Chem. Phys.* 20(25):17081–17092, PMC6061996, PMID:29896599,
DOI:10.1039/c8cp01524d:

1. `solution_ddm_cycle_exactness_and_volume_invariance`
2. `solution_harmonic_gaussian_restraints_and_monotonicity`
3. `solution_pmf_ddm_path_independence_and_triple_gauge_invariance`
4. `solution_woo_roux_equivalence_and_curvature_correction`
5. `solution_finite_size_electrostatic_scaling_and_cancellation`
6. `solution_errata_zwanzig_boltzmann_gaussian_and_dimensions`
7. `solution_hiv1_integrase_tables_audit_and_erratum6`
-/

namespace BioProblems.AlchemicalPhysicalBindingFreeEnergy

noncomputable section

open MeasureTheory Real Set Filter

/-! ### Private Helper Lemmas: Real Gaussian Integrals, Fourier Curvature & Discrete Cauchy–Schwarz -/

/-- Exact shifted 1D Gaussian integral `int_{-inf}^{inf} exp(-b (x - x0)^2) dx = sqrt(pi / b)`. -/
private lemma gauss_1d_shifted_aux (b x0 : ℝ) :
    ∫ x : ℝ, Real.exp (-b * (x - x0) ^ 2) = Real.sqrt (Real.pi / b) := by
  have h1 : (∫ x : ℝ, Real.exp (-b * (x - x0) ^ 2)) = ∫ x : ℝ, Real.exp (-b * x ^ 2) :=
    integral_sub_right_eq_self (fun x => Real.exp (-b * x ^ 2)) x0
  rw [h1, integral_gaussian]

/-- Exact 3D spherical radial Gaussian integral:
    `4 pi int_0^inf r^2 exp(-b r^2) dr = (pi / b)^(3/2)` for all `b > 0`. -/
private lemma gauss_radial_3d_aux {b : ℝ} (hb : 0 < b) :
    4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-b * r ^ 2) =
      (Real.pi / b) ^ ((3 : ℝ) / 2) := by
  have hbne : b ≠ 0 := ne_of_gt hb
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -(2 * b)⁻¹ * x * Real.exp (-b * x ^ 2))
        (r ^ 2 * Real.exp (-b * r ^ 2) - (2 * b)⁻¹ * Real.exp (-b * r ^ 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -(2 * b)⁻¹ * x) (-(2 * b)⁻¹ * 1) r :=
      (hasDerivAt_id r).const_mul _
    have h2 : HasDerivAt (fun x : ℝ => -b * x ^ 2) (-b * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (-b)
    have h3 : HasDerivAt (fun x : ℝ => Real.exp (-b * x ^ 2))
        (Real.exp (-b * r ^ 2) * (-b * (2 * r))) r := h2.exp
    refine (h1.mul h3).congr_deriv ?_
    have h2b : (2 * b) ≠ 0 := by positivity
    field_simp [hbne, h2b]
    ring
  have hint1 : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-b * r ^ 2)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (show (-1 : ℝ) < (2 : ℝ) by norm_num)
    refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp
  have hint2 : IntegrableOn (fun r : ℝ => (2 * b)⁻¹ * Real.exp (-b * r ^ 2)) (Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_mul_sq_iff).2 hb).const_mul _
  have htend : Tendsto (fun x : ℝ => -(2 * b)⁻¹ * x * Real.exp (-b * x ^ 2)) atTop (nhds 0) := by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (1 : ℝ)
    have he : Tendsto (fun x : ℝ => Real.exp (-(1 / 2) * x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h0 : Tendsto (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-b * x ^ 2)) atTop (nhds 0) := by
      have hm := ho.tendsto_div_nhds_zero.mul he
      rw [mul_zero] at hm
      refine hm.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      exact div_mul_cancel₀ _ (ne_of_gt (Real.exp_pos _))
    have h1 : Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) atTop (nhds 0) := by
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      simp [Real.rpow_one]
    simpa [mul_assoc] using h1.const_mul (-(2 * b)⁻¹)
  have hzero : ∫ r in Ioi (0 : ℝ),
      (r ^ 2 * Real.exp (-b * r ^ 2) - (2 * b)⁻¹ * Real.exp (-b * r ^ 2)) = 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) htend
    simpa using h
  rw [integral_sub hint1 hint2] at hzero
  have hEq : ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-b * r ^ 2) =
      (2 * b)⁻¹ * ∫ r in Ioi (0 : ℝ), Real.exp (-b * r ^ 2) := by
    rw [← integral_const_mul]
    linarith
  rw [hEq, integral_gaussian_Ioi]
  have hpow : (Real.pi / b) ^ ((3 : ℝ) / 2) = (Real.pi / b) * Real.sqrt (Real.pi / b) := by
    rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (div_pos Real.pi_pos hb),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hpow]
  field_simp [hbne]
  ring

/-- Exact Fourier–Gaussian curvature integral:
    `int_{-inf}^{inf} sin(theta0 + u) exp(-b u^2) du = sin(theta0) sqrt(pi / b) exp(-1 / (4 b))`. -/
private lemma gauss_sin_curvature_aux {b : ℝ} (hb : 0 < b) (theta0 : ℝ) :
    ∫ u : ℝ, Real.sin (theta0 + u) * Real.exp (-b * u ^ 2) =
      Real.sin theta0 * Real.sqrt (Real.pi / b) * Real.exp (-(1 / (4 * b))) := by
  have hbC : (0 : ℝ) < (b : ℂ).re := by simpa using hb
  have hF := fourierIntegral_gaussian hbC (1 : ℂ)
  have hre := congr_arg Complex.re hF
  have hcos : ∫ u : ℝ, Real.cos u * Real.exp (-b * u ^ 2) =
      Real.sqrt (Real.pi / b) * Real.exp (-(1 / (4 * b))) := by
    have hint : Integrable (fun u : ℝ =>
        Complex.exp (Complex.I * (1 : ℂ) * u) * Complex.exp (-(b : ℂ) * u ^ 2)) := by
      have hq := integrable_cexp_quadratic hbC (Complex.I * (1 : ℂ)) 0
      refine hq.congr (ae_of_all _ fun u => ?_)
      dsimp only
      rw [← Complex.exp_add]
      congr 1
      ring
    have h1 : (∫ u : ℝ, Complex.exp (Complex.I * (1 : ℂ) * u) * Complex.exp (-(b : ℂ) * u ^ 2)).re =
        ∫ u : ℝ, (Complex.exp (Complex.I * (1 : ℂ) * u) * Complex.exp (-(b : ℂ) * u ^ 2)).re :=
      (Complex.reCLM.integral_comp_comm hint).symm
    rw [h1] at hre
    have hlhs : (fun u : ℝ => (Complex.exp (Complex.I * (1 : ℂ) * u) *
        Complex.exp (-(b : ℂ) * u ^ 2)).re) =
        (fun u : ℝ => Real.cos u * Real.exp (-b * u ^ 2)) := by
      ext u
      have harg : Complex.I * (1 : ℂ) * (u : ℂ) = (u : ℂ) * Complex.I := by ring
      have harg2 : -(b : ℂ) * (u : ℂ) ^ 2 = ((-b * u ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [harg, harg2, Complex.exp_mul_I, ← Complex.ofReal_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      simp [Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    rw [hlhs] at hre
    rw [hre]
    have hrhs1 : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, Real.sqrt_eq_rpow,
        Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hb.le)]
      norm_num
    have hrhs2 : Complex.exp (-(1 : ℂ) ^ 2 / (4 * (b : ℂ))) =
        ((Real.exp (-(1 / (4 * b))) : ℝ) : ℂ) := by
      rw [show (-(1 : ℂ) ^ 2 / (4 * (b : ℂ))) = ((-(1 / (4 * b)) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    rw [hrhs1, hrhs2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsin : ∫ u : ℝ, Real.sin u * Real.exp (-b * u ^ 2) = 0 := by
    have hodd : ∀ u : ℝ, Real.sin (-u) * Real.exp (-b * (-u) ^ 2) =
        -(Real.sin u * Real.exp (-b * u ^ 2)) := by
      intro u
      simp [Real.sin_neg]
    have hneg := integral_neg_eq_self (fun u : ℝ => Real.sin u * Real.exp (-b * u ^ 2)) volume
    have h2 : (∫ u : ℝ, Real.sin (-u) * Real.exp (-b * (-u) ^ 2)) =
        -(∫ u : ℝ, Real.sin u * Real.exp (-b * u ^ 2)) := by
      simp_rw [hodd, integral_neg]
    linarith
  have hdecomp : (fun u : ℝ => Real.sin (theta0 + u) * Real.exp (-b * u ^ 2)) =
      (fun u : ℝ => (Real.sin theta0 * (Real.cos u * Real.exp (-b * u ^ 2))) +
        (Real.cos theta0 * (Real.sin u * Real.exp (-b * u ^ 2)))) := by
    ext u
    rw [Real.sin_add]
    ring
  rw [hdecomp]
  have hint_cos : Integrable (fun u : ℝ => Real.cos u * Real.exp (-b * u ^ 2)) := by
    refine (integrable_exp_neg_mul_sq hb).mono' ?_ ?_
    · exact (Real.continuous_cos.mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one u)
  have hint_sin : Integrable (fun u : ℝ => Real.sin u * Real.exp (-b * u ^ 2)) := by
    refine (integrable_exp_neg_mul_sq hb).mono' ?_ ?_
    · exact (Real.continuous_sin.mul (Real.continuous_exp.comp (by fun_prop))).aestronglyMeasurable
    · filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one u)
  rw [integral_add (hint_cos.const_mul _) (hint_sin.const_mul _),
    integral_const_mul, integral_const_mul, hcos, hsin]
  ring

/-- Exact discrete algebraic Cauchy–Schwarz defect identity for reciprocal positive variables:
    `2 * ((sum w_i a_i) * (sum w_j a_j^-1) - 1) = sum_i sum_j w_i w_j (a_i - a_j)^2 / (a_i a_j)`
    whenever `sum w_i = 1` and `a_i > 0`. -/
private lemma discrete_reciprocal_cauchy_schwarz {n : ℕ} (w a : Fin n → ℝ)
    (hsum : ∑ i : Fin n, w i = 1) (ha : ∀ i, 0 < a i) :
    2 * ((∑ i : Fin n, w i * a i) * (∑ j : Fin n, w j * (a j)⁻¹) - 1) =
      ∑ i : Fin n, ∑ j : Fin n, w i * w j * (a i - a j) ^ 2 / (a i * a j) := by
  have h1 : (1 : ℝ) = (∑ i : Fin n, w i) * (∑ j : Fin n, w j) := by rw [hsum, mul_one]
  have hterm : ∀ i j : Fin n,
      w i * w j * (a i - a j) ^ 2 / (a i * a j) =
        (w i * a i) * (w j * (a j)⁻¹) + (w i * (a i)⁻¹) * (w j * a j) - 2 * (w i * w j) := by
    intro i j
    have hai : a i ≠ 0 := ne_of_gt (ha i)
    have haj : a j ≠ 0 := ne_of_gt (ha j)
    field_simp [hai, haj]
    ring
  simp_rw [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hsum]
  ring

/-- Helper: strict positivity of `r^2 * exp(-b * r^2)` integral on any nontrivial interval `(a, c]`
    with `0 ≤ a < c`. -/
private lemma integral_Ioc_r2_exp_pos {b a c : ℝ} (ha : 0 ≤ a) (hac : a < c) :
    0 < ∫ r in Ioc a c, r ^ 2 * Real.exp (-b * r ^ 2) := by
  have hcont : ContinuousOn (fun r : ℝ => r ^ 2 * Real.exp (-b * r ^ 2)) (Icc a c) :=
    ((continuous_pow 2).mul (Real.continuous_exp.comp (by fun_prop))).continuousOn
  have hnn : ∀ r ∈ Ioc a c, 0 ≤ r ^ 2 * Real.exp (-b * r ^ 2) := fun r _ => by positivity
  have hmid_mem : (a + c) / 2 ∈ Icc a c := ⟨by linarith, by linarith⟩
  have hmid_pos : 0 < ((a + c) / 2) ^ 2 * Real.exp (-b * ((a + c) / 2) ^ 2) := by
    have hm : 0 < (a + c) / 2 := by linarith
    positivity
  have hint := intervalIntegral.integral_pos hac hcont hnn ⟨(a + c) / 2, hmid_mem, hmid_pos⟩
  rwa [intervalIntegral.integral_of_le hac.le] at hint

/-! ### Suite 1: DDM Thermodynamic Cycle Exactness, Restraint Independence & Volume Invariance -/

/-- **Theorem 1 (DDM Cycle Exactness, Restraint Independence, Eq. 5 Volume Cancellation &
    Coulomb/LJ Decomposition — Eqs. 1–5, 15–16)**:
    1. Exact telescoping identity: `dG_bind_DDM p z = dG_bind_exact p z.Z_RL z.Z_0 z.Z_R z.Z_L`.
    2. Exact restraint independence: any two DDM intermediate partition-function sets sharing
       `(Z_RL, Z_0, Z_R, Z_L)` yield identical `dG_bind_DDM`.
    3. Exact Eq. (5) cancellation of BOTH box volume `V` and site-volume prefactor `V_site`:
       under the ideal-gas ratios `Z_{R,N...L_gas}^{V_site} / Z_{R,N+L_gas}^{V_site} = J_site / V_site`
       and `Z_{R,N+L_gas}^{V_site} / (Z_{R,N} Z_{L_gas}) = V_site / V`, both `dG_restr_gas_exact`
       and `dG_restr_gas_eq5_expanded` collapse to `dG_restr_gas_analytical p J_site = -k_B T ln(J_site / V_0)`,
       independent of `V` and `V_site`.
    4. Exact standard-state volume transformation law: replacing `V_0` by `V_0'` shifts
       `dG_bind_exact` by `+k_B T ln(V_0' / V_0)`.
    5. Exact alchemical Coulomb + Lennard-Jones decomposition (Eqs. 15–16). -/
theorem solution_ddm_cycle_exactness_and_volume_invariance
    (p : ThermoParams) (z z' : DDMPartitionFuncs)
    (hRL : z'.Z_RL = z.Z_RL) (h0 : z'.Z_0 = z.Z_0)
    (hR : z'.Z_R = z.Z_R) (hL : z'.Z_L = z.Z_L)
    (V_site J_site V0' : ℝ) (hVs : 0 < V_site) (hJs : 0 < J_site) (hV0' : 0 < V0')
    (hratio1 : z.Z_RL_gas_restr / z.Z_RL_gas_site = J_site / V_site)
    (hratio2 : z.Z_RL_gas_site / (z.Z_R * z.Z_L_gas) = V_site / p.V)
    (dG_rb dG_cb dG_lb dG_ck dG_lk dG_rg : ℝ) :
    dG_bind_DDM p z = dG_bind_exact p z.Z_RL z.Z_0 z.Z_R z.Z_L ∧
    dG_bind_DDM p z' = dG_bind_DDM p z ∧
    dG_restr_gas_exact p z = dG_restr_gas_eq5_expanded p V_site J_site ∧
    dG_restr_gas_eq5_expanded p V_site J_site = dG_restr_gas_analytical p J_site ∧
    dG_bind_exact ⟨p.kBT, p.V, V0', p.hkBT, p.hV, hV0'⟩ z.Z_RL z.Z_0 z.Z_R z.Z_L -
      dG_bind_exact p z.Z_RL z.Z_0 z.Z_R z.Z_L = p.kBT * Real.log (V0' / p.V0) ∧
    (-dG_rb - (dG_cb + dG_lb) + dG_rg + (dG_ck + dG_lk) =
      dG_bind_DDM_decomp dG_rb dG_cb dG_lb dG_ck dG_lk dG_rg) := by
  have hDDM_eq : ∀ u : DDMPartitionFuncs,
      dG_bind_DDM p u = dG_bind_exact p u.Z_RL u.Z_0 u.Z_R u.Z_L := by
    intro u
    unfold dG_bind_DDM dG_restr_bound dG_decoupl_bound dG_restr_gas_exact dG_decoupl_bulk
      dG_bind_exact
    have hV : 0 < p.V := p.hV
    have hV0 : 0 < p.V0 := p.hV0
    have h1 := u.hZ_RL
    have h2 := u.hZ_0
    have h3 := u.hZ_R
    have h4 := u.hZ_L
    have h5 := u.hZ_RL_restr
    have h6 := u.hZ_RL_gas_restr
    have h7 := u.hZ_RL_gas_site
    have h8 := u.hZ_L_gas
    have hlog1 : Real.log (u.Z_RL / u.Z_RL_restr) = Real.log u.Z_RL - Real.log u.Z_RL_restr :=
      Real.log_div (ne_of_gt h1) (ne_of_gt h5)
    have hlog2 : Real.log (u.Z_RL_restr / u.Z_RL_gas_restr) =
        Real.log u.Z_RL_restr - Real.log u.Z_RL_gas_restr :=
      Real.log_div (ne_of_gt h5) (ne_of_gt h6)
    have hlog3 : Real.log ((p.V / p.V0) * (u.Z_RL_gas_restr / u.Z_RL_gas_site) *
        (u.Z_RL_gas_site / (u.Z_R * u.Z_L_gas))) =
        Real.log p.V - Real.log p.V0 + Real.log u.Z_RL_gas_restr -
          Real.log u.Z_R - Real.log u.Z_L_gas := by
      have ha : (p.V / p.V0) * (u.Z_RL_gas_restr / u.Z_RL_gas_site) *
          (u.Z_RL_gas_site / (u.Z_R * u.Z_L_gas)) =
          (p.V * u.Z_RL_gas_restr) / (p.V0 * (u.Z_R * u.Z_L_gas)) := by
        field_simp [ne_of_gt hV0, ne_of_gt h7, ne_of_gt h3, ne_of_gt h8]
      rw [ha, Real.log_div (by positivity) (by positivity),
        Real.log_mul (ne_of_gt hV) (ne_of_gt h6),
        Real.log_mul (ne_of_gt hV0) (by positivity),
        Real.log_mul (ne_of_gt h3) (ne_of_gt h8)]
      ring
    have hlog4 : Real.log ((u.Z_L_gas * u.Z_0) / u.Z_L) =
        Real.log u.Z_L_gas + Real.log u.Z_0 - Real.log u.Z_L := by
      rw [Real.log_div (by positivity) (ne_of_gt h4), Real.log_mul (ne_of_gt h8) (ne_of_gt h2)]
    have hlog5 : Real.log ((p.V / p.V0) * ((u.Z_RL * u.Z_0) / (u.Z_R * u.Z_L))) =
        Real.log p.V - Real.log p.V0 + Real.log u.Z_RL + Real.log u.Z_0 -
          Real.log u.Z_R - Real.log u.Z_L := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_div (ne_of_gt hV) (ne_of_gt hV0),
        Real.log_div (by positivity) (by positivity),
        Real.log_mul (ne_of_gt h1) (ne_of_gt h2),
        Real.log_mul (ne_of_gt h3) (ne_of_gt h4)]
      ring
    rw [hlog1, hlog2, hlog3, hlog4, hlog5]
    ring
  refine ⟨hDDM_eq z, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hDDM_eq z', hDDM_eq z, hRL, h0, hR, hL]
  · unfold dG_restr_gas_exact dG_restr_gas_eq5_expanded
    rw [hratio1, hratio2,
      Real.log_mul (mul_pos (div_pos p.hV p.hV0) (div_pos hJs hVs)).ne' (div_pos hVs p.hV).ne',
      Real.log_mul (div_pos p.hV p.hV0).ne' (div_pos hJs hVs).ne']
    ring
  · unfold dG_restr_gas_eq5_expanded dG_restr_gas_analytical
    rw [Real.log_div (ne_of_gt p.hV) (ne_of_gt p.hV0),
      Real.log_div (ne_of_gt hJs) (ne_of_gt hVs),
      Real.log_div (ne_of_gt hVs) (ne_of_gt p.hV),
      Real.log_div (ne_of_gt hJs) (ne_of_gt p.hV0)]
    ring
  · unfold dG_bind_exact
    have hposZ : 0 < (z.Z_RL * z.Z_0) / (z.Z_R * z.Z_L) :=
      div_pos (mul_pos z.hZ_RL z.hZ_0) (mul_pos z.hZ_R z.hZ_L)
    rw [Real.log_mul (div_pos p.hV hV0').ne' hposZ.ne',
      Real.log_mul (div_pos p.hV p.hV0).ne' hposZ.ne',
      Real.log_div p.hV.ne' hV0'.ne',
      Real.log_div p.hV.ne' p.hV0.ne',
      Real.log_div hV0'.ne' p.hV0.ne']
    ring
  · unfold dG_bind_DDM_decomp
    ring

/-! ### Suite 2: Analytical 1D/3D/6-DOF Harmonic Gaussian Restraints, Truncation & Monotonicity -/

/-- **Theorem 2 (Exact 1D/3D Gaussian Restraint Integrals, Flat-Bottom Truncation & Monotonicity
    — Eqs. 5–6, 10.2–10.3, 11)**:
    1. Exact 1D Gaussian integral: `gauss1DIntegral kBT k x0 = sqrt(2 pi kBT / k)`.
    2. Exact 3D spherical harmonic restraint integral (Eq. 6):
       `sphericalHarmonicIntegral kBT kr = harmonicEffectiveVolume kBT kr = (2 pi kBT / kr)^(3/2)`.
    3. Exact flat-bottom spherical truncation bounds: for any `R > 0`,
       `0 < sphericalFlatBottomIntegral kBT kr R < sphericalHarmonicIntegral kBT kr`, so truncating
       `V_site` to radius `R` strictly increases `Delta G_restr^gas` by exact positive excess
       `kBT * ln(J_inf / J_site(R)) > 0`; and `R1 < R2` strictly increases `J_site(R)` (lowering
       `Delta G_restr^gas`).
    4. Exact `HasDerivAt` and strict monotonicity of `Delta G_restr,harm^gas(k_r)` in `k_r`:
       derivative `3 kBT / (2 k_r) > 0`.
    5. Exact `HasDerivAt` sensitivities of 6-DOF Boresch `Delta G_restr^bulk` (Eq. 11) in `k_r`
       (`+kBT / (2 k_r) > 0`) and in bulk reference radius `r*` (`-2 kBT / r* < 0`), plus strict
       monotonicity in `k_r` and strict anti-monotonicity in `r*`. -/
theorem solution_harmonic_gaussian_restraints_and_monotonicity
    (p : ThermoParams) (q : PMFRestraintParams) (x0 R1 R2 kr1 kr2 r1 r2 : ℝ)
    (hR1 : 0 < R1) (hR12 : R1 < R2)
    (hkr1 : 0 < kr1) (hkr12 : kr1 < kr2)
    (hr1 : 0 < r1) (hr12 : r1 < r2) :
    gauss1DIntegral p.kBT q.kr x0 = Real.sqrt (2 * Real.pi * p.kBT / q.kr) ∧
    sphericalHarmonicIntegral p.kBT q.kr = harmonicEffectiveVolume p.kBT q.kr ∧
    (0 < sphericalFlatBottomIntegral p.kBT q.kr R1 ∧
      sphericalFlatBottomIntegral p.kBT q.kr R1 < sphericalFlatBottomIntegral p.kBT q.kr R2 ∧
      sphericalFlatBottomIntegral p.kBT q.kr R2 < sphericalHarmonicIntegral p.kBT q.kr ∧
      dG_restr_gas_harmonic p.kBT p.V0 q.kr <
        dG_restr_gas_analytical p (sphericalFlatBottomIntegral p.kBT q.kr R1)) ∧
    HasDerivAt (fun k : ℝ => dG_restr_gas_harmonic p.kBT p.V0 k)
      ((3 * p.kBT) / (2 * q.kr)) q.kr ∧
    dG_restr_gas_harmonic p.kBT p.V0 kr1 < dG_restr_gas_harmonic p.kBT p.V0 kr2 ∧
    HasDerivAt (fun k : ℝ => -p.kBT * Real.log (
      (C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
        (8 * Real.pi ^ 2 *
          Real.sqrt (k * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))))
      (p.kBT / (2 * q.kr)) q.kr ∧
    HasDerivAt (fun r : ℝ => -p.kBT * Real.log (
      (C0 p * r ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
        (8 * Real.pi ^ 2 *
          Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))))
      (-(2 * p.kBT / q.rStar)) q.rStar ∧
    (dG_restr_bulk p { q with kr := kr1, hkr := hkr1 } <
      dG_restr_bulk p { q with kr := kr2, hkr := lt_trans hkr1 hkr12 } ∧
     dG_restr_bulk p { q with rStar := r2, hrStar := lt_trans hr1 hr12 } <
      dG_restr_bulk p { q with rStar := r1, hrStar := hr1 }) := by
  have hkBT : 0 < p.kBT := p.hkBT
  have hkr : 0 < q.kr := q.hkr
  have hb : 0 < q.kr / (2 * p.kBT) := by positivity
  have hdiv_eq : Real.pi / (q.kr / (2 * p.kBT)) = 2 * Real.pi * p.kBT / q.kr := by
    field_simp [hkBT.ne', hkr.ne']
  have h1d : gauss1DIntegral p.kBT q.kr x0 = Real.sqrt (2 * Real.pi * p.kBT / q.kr) := by
    unfold gauss1DIntegral
    rw [gauss_1d_shifted_aux, hdiv_eq]
  have h3d : sphericalHarmonicIntegral p.kBT q.kr = harmonicEffectiveVolume p.kBT q.kr := by
    unfold sphericalHarmonicIntegral harmonicEffectiveVolume
    rw [gauss_radial_3d_aux hb, hdiv_eq]
  -- Truncation monotonicity & strict upper bound
  have hint_full : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-(q.kr / (2 * p.kBT)) * r ^ 2))
      (Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq hb (show (-1 : ℝ) < (2 : ℝ) by norm_num)
    refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp
  have hfb1_pos : 0 < sphericalFlatBottomIntegral p.kBT q.kr R1 := by
    unfold sphericalFlatBottomIntegral
    exact mul_pos (by positivity) (integral_Ioc_r2_exp_pos le_rfl hR1)
  have hfb12 : sphericalFlatBottomIntegral p.kBT q.kr R1 <
      sphericalFlatBottomIntegral p.kBT q.kr R2 := by
    unfold sphericalFlatBottomIntegral
    have hsplit : Ioc (0 : ℝ) R2 = Ioc (0 : ℝ) R1 ∪ Ioc R1 R2 :=
      (Set.Ioc_union_Ioc_eq_Ioc hR1.le hR12.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) R1) (Ioc R1 R2) :=
      Set.Ioc_disjoint_Ioc_of_le le_rfl
    have hi1 : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-(q.kr / (2 * p.kBT)) * r ^ 2))
        (Ioc (0 : ℝ) R1) := hint_full.mono_set Set.Ioc_subset_Ioi_self
    have hi2 : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-(q.kr / (2 * p.kBT)) * r ^ 2))
        (Ioc R1 R2) := hint_full.mono_set (fun x hx => lt_trans hR1 hx.1)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
    have hpos_tail := integral_Ioc_r2_exp_pos (b := q.kr / (2 * p.kBT)) hR1.le hR12
    nlinarith [Real.pi_pos]
  have hfb2_lt : sphericalFlatBottomIntegral p.kBT q.kr R2 <
      sphericalHarmonicIntegral p.kBT q.kr := by
    unfold sphericalFlatBottomIntegral sphericalHarmonicIntegral
    have hR2 : 0 < R2 := lt_trans hR1 hR12
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) R2 ∪ Ioi R2 :=
      (Set.Ioc_union_Ioi_eq_Ioi hR2.le).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) R2) (Ioi R2) :=
      Set.disjoint_left.mpr (fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2)
    have hi1 : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-(q.kr / (2 * p.kBT)) * r ^ 2))
        (Ioc (0 : ℝ) R2) := hint_full.mono_set Set.Ioc_subset_Ioi_self
    have hi2 : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-(q.kr / (2 * p.kBT)) * r ^ 2))
        (Ioi R2) := hint_full.mono_set (fun x hx => lt_trans hR2 hx)
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hi1 hi2]
    have htail_ge : ∫ r in Ioc R2 (R2 + 1), r ^ 2 * Real.exp (-(q.kr / (2 * p.kBT)) * r ^ 2) ≤
        ∫ r in Ioi R2, r ^ 2 * Real.exp (-(q.kr / (2 * p.kBT)) * r ^ 2) := by
      refine setIntegral_mono_set hi2 ?_ (Eventually.of_forall (fun x hx => hx.1))
      exact Eventually.of_forall (fun r => by positivity)
    have htail_pos : 0 < ∫ r in Ioc R2 (R2 + 1), r ^ 2 * Real.exp (-(q.kr / (2 * p.kBT)) * r ^ 2) :=
      integral_Ioc_r2_exp_pos hR2.le (by linarith)
    nlinarith [Real.pi_pos]
  have htrunc_dG : dG_restr_gas_harmonic p.kBT p.V0 q.kr <
      dG_restr_gas_analytical p (sphericalFlatBottomIntegral p.kBT q.kr R1) := by
    unfold dG_restr_gas_harmonic dG_restr_gas_analytical
    rw [← h3d]
    have hlt : sphericalFlatBottomIntegral p.kBT q.kr R1 / p.V0 <
        sphericalHarmonicIntegral p.kBT q.kr / p.V0 :=
      div_lt_div_of_pos_right (lt_trans hfb12 hfb2_lt) p.hV0
    have hlog := Real.log_lt_log (div_pos hfb1_pos p.hV0) hlt
    nlinarith
  -- Derivative & monotonicity of dG_restr_gas_harmonic in kr
  have hdG_gas_eq : ∀ k : ℝ, 0 < k →
      dG_restr_gas_harmonic p.kBT p.V0 k =
        (3 / 2 : ℝ) * p.kBT * Real.log k -
          p.kBT * Real.log ((2 * Real.pi * p.kBT) ^ ((3 : ℝ) / 2) / p.V0) := by
    intro k hk
    unfold dG_restr_gas_harmonic harmonicEffectiveVolume
    have hpos1 : 0 < 2 * Real.pi * p.kBT := by positivity
    rw [Real.div_rpow hpos1.le hk.le,
      Real.log_div (by positivity) p.hV0.ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) p.hV0.ne',
      Real.log_rpow hk]
    ring
  have hderiv_gas : HasDerivAt (fun k : ℝ => dG_restr_gas_harmonic p.kBT p.V0 k)
      ((3 * p.kBT) / (2 * q.kr)) q.kr := by
    have hlin : HasDerivAt (fun k : ℝ => (3 / 2 : ℝ) * p.kBT * Real.log k -
        p.kBT * Real.log ((2 * Real.pi * p.kBT) ^ ((3 : ℝ) / 2) / p.V0))
        ((3 / 2 : ℝ) * p.kBT * q.kr⁻¹ - 0) q.kr :=
      ((Real.hasDerivAt_log hkr.ne').const_mul _).sub (hasDerivAt_const _ _)
    have hcongr : (fun k : ℝ => dG_restr_gas_harmonic p.kBT p.V0 k) =ᶠ[nhds q.kr]
        (fun k : ℝ => (3 / 2 : ℝ) * p.kBT * Real.log k -
          p.kBT * Real.log ((2 * Real.pi * p.kBT) ^ ((3 : ℝ) / 2) / p.V0)) := by
      filter_upwards [eventually_gt_nhds hkr] with k hk using hdG_gas_eq k hk
    refine (hlin.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [sub_zero, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hmono_gas : dG_restr_gas_harmonic p.kBT p.V0 kr1 < dG_restr_gas_harmonic p.kBT p.V0 kr2 := by
    rw [hdG_gas_eq kr1 hkr1, hdG_gas_eq kr2 (lt_trans hkr1 hkr12)]
    have hlog := Real.log_lt_log hkr1 hkr12
    nlinarith
  -- Derivative & monotonicity of 6-DOF dG_restr_bulk in kr and rStar
  have hsin1 : 0 < Real.sin q.theta0 := Real.sin_pos_of_pos_of_lt_pi q.htheta0_lo q.htheta0_hi
  have hsin2 : 0 < Real.sin q.Theta0 := Real.sin_pos_of_pos_of_lt_pi q.hTheta0_lo q.hTheta0_hi
  have hC0 : 0 < C0 p := div_pos one_pos p.hV0
  have hK5 : 0 < q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler :=
    mul_pos (mul_pos (mul_pos (mul_pos q.hkThetaPolar q.hkPhiPolar) q.hkThetaEuler)
      q.hkPhiEuler) q.hkPsiEuler
  let N_base := C0 p * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3
  have hN_base : 0 < N_base := by
    dsimp only [N_base]
    positivity
  have hbulk_split : ∀ (k r : ℝ), 0 < k → 0 < r →
      -p.kBT * Real.log (
        (C0 p * r ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
          (8 * Real.pi ^ 2 *
            Real.sqrt (k * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))) =
        (p.kBT / 2) * Real.log k - 2 * p.kBT * Real.log r -
          p.kBT * Real.log (N_base / (8 * Real.pi ^ 2 *
            Real.sqrt (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))) := by
    intro k r hk hr
    have hnum : C0 p * r ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3 =
        r ^ 2 * N_base := by dsimp only [N_base]; ring
    have hprod : k * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler =
        k * (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler) := by ring
    rw [hnum, hprod, Real.sqrt_mul hk.le]
    generalize hNb : N_base = Nb at hN_base ⊢
    generalize hK5v : q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler = K5 at hK5 ⊢
    have hden_pos : 0 < 8 * Real.pi ^ 2 * Real.sqrt K5 := by positivity
    rw [Real.log_div (mul_pos (pow_pos hr 2) hN_base).ne'
        (mul_pos (by positivity : (0 : ℝ) < 8 * Real.pi ^ 2)
          (mul_pos (Real.sqrt_pos.mpr hk) (Real.sqrt_pos.mpr hK5))).ne',
      Real.log_mul (pow_pos hr 2).ne' hN_base.ne',
      Real.log_pow,
      Real.log_mul (by positivity : (0 : ℝ) < 8 * Real.pi ^ 2).ne'
        (mul_pos (Real.sqrt_pos.mpr hk) (Real.sqrt_pos.mpr hK5)).ne',
      Real.log_mul (Real.sqrt_pos.mpr hk).ne' (Real.sqrt_pos.mpr hK5).ne',
      Real.log_sqrt hk.le,
      Real.log_div hN_base.ne' hden_pos.ne',
      Real.log_mul (by positivity : (0 : ℝ) < 8 * Real.pi ^ 2).ne' (Real.sqrt_pos.mpr hK5).ne']
    push_cast
    ring
  have hderiv_bulk_kr : HasDerivAt (fun k : ℝ => -p.kBT * Real.log (
      (C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
        (8 * Real.pi ^ 2 *
          Real.sqrt (k * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))))
      (p.kBT / (2 * q.kr)) q.kr := by
    have hlin : HasDerivAt (fun k : ℝ => (p.kBT / 2) * Real.log k - 2 * p.kBT * Real.log q.rStar -
        p.kBT * Real.log (N_base / (8 * Real.pi ^ 2 *
          Real.sqrt (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))))
        (((p.kBT / 2) * q.kr⁻¹ - 0) - 0) q.kr :=
      (((Real.hasDerivAt_log hkr.ne').const_mul _).sub (hasDerivAt_const _ _)).sub
        (hasDerivAt_const _ _)
    have hcongr : (fun k : ℝ => -p.kBT * Real.log (
      (C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
        (8 * Real.pi ^ 2 *
          Real.sqrt (k * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)))) =ᶠ[nhds q.kr]
        (fun k : ℝ => (p.kBT / 2) * Real.log k - 2 * p.kBT * Real.log q.rStar -
          p.kBT * Real.log (N_base / (8 * Real.pi ^ 2 *
            Real.sqrt (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)))) := by
      filter_upwards [eventually_gt_nhds hkr] with k hk using hbulk_split k q.rStar hk q.hrStar
    refine (hlin.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [sub_zero, sub_zero, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  have hderiv_bulk_r : HasDerivAt (fun r : ℝ => -p.kBT * Real.log (
      (C0 p * r ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
        (8 * Real.pi ^ 2 *
          Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))))
      (-(2 * p.kBT / q.rStar)) q.rStar := by
    have hlin : HasDerivAt (fun r : ℝ => (p.kBT / 2) * Real.log q.kr - 2 * p.kBT * Real.log r -
        p.kBT * Real.log (N_base / (8 * Real.pi ^ 2 *
          Real.sqrt (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))))
        ((0 - (2 * p.kBT) * q.rStar⁻¹) - 0) q.rStar :=
      ((hasDerivAt_const _ _).sub ((Real.hasDerivAt_log q.hrStar.ne').const_mul _)).sub
        (hasDerivAt_const _ _)
    have hcongr : (fun r : ℝ => -p.kBT * Real.log (
      (C0 p * r ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
        (8 * Real.pi ^ 2 *
          Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)))) =ᶠ[nhds q.rStar]
        (fun r : ℝ => (p.kBT / 2) * Real.log q.kr - 2 * p.kBT * Real.log r -
          p.kBT * Real.log (N_base / (8 * Real.pi ^ 2 *
            Real.sqrt (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)))) := by
      filter_upwards [eventually_gt_nhds q.hrStar] with r hr using hbulk_split q.kr r hkr hr
    refine (hlin.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [sub_zero, zero_sub, div_eq_mul_inv]
  have hmono_bulk_kr : dG_restr_bulk p { q with kr := kr1, hkr := hkr1 } <
      dG_restr_bulk p { q with kr := kr2, hkr := lt_trans hkr1 hkr12 } := by
    unfold dG_restr_bulk
    dsimp only
    rw [hbulk_split kr1 q.rStar hkr1 q.hrStar,
      hbulk_split kr2 q.rStar (lt_trans hkr1 hkr12) q.hrStar]
    have hlog := Real.log_lt_log hkr1 hkr12
    nlinarith
  have hanti_bulk_r : dG_restr_bulk p { q with rStar := r2, hrStar := lt_trans hr1 hr12 } <
      dG_restr_bulk p { q with rStar := r1, hrStar := hr1 } := by
    unfold dG_restr_bulk
    dsimp only
    rw [hbulk_split q.kr r1 hkr hr1, hbulk_split q.kr r2 hkr (lt_trans hr1 hr12)]
    have hlog := Real.log_lt_log hr1 hr12
    nlinarith
  exact ⟨h1d, h3d, ⟨hfb1_pos, hfb12, hfb2_lt, htrunc_dG⟩, hderiv_gas, hmono_gas,
    hderiv_bulk_kr, hderiv_bulk_r, ⟨hmono_bulk_kr, hanti_bulk_r⟩⟩

/-! ### Suite 3: Alchemical–Physical Path Independence & Triple Gauge Invariance of Eq. (11) -/

/-- **Theorem 3 (Path Independence `Delta G°_PMF = Delta G°_DDM = Delta G°_exact`, Box-Volume
    Cancellation & Triple Gauge Invariance of Eq. 11 — Eqs. 7–11)**:
    1. Under dilute single-box transfer `Z_{R,N} Z_{L,N} = Z_{R+L,N} Z_{0,N}` (Eqs. 7–8) with
       `m.Z_RL = z.Z_RL`, `Z_{0,N}` and all intermediate restrained partition functions cancel,
       proving exact alchemical–physical path independence:
       `dG_bind_PMF_exact p m = dG_bind_DDM p z = dG_bind_exact p z.Z_RL z.Z_0 z.Z_R z.Z_L`.
    2. Exact box-volume `V` cancellation between `V / V_0` and Eq. (10.3):
       `-k_B T ln((V / V_0) * pmfBulkPartitionRatio p q) = dG_restr_bulk p q`.
    3. Exact equivalence of the shifted and split forms of Eq. (11) when `I* = exp(w(r*)/(k_B T)) * I_0`.
    4. **Gauge Invariance 1 (Radial Force Constant `k_r` Cancellation)**:
       `dG_bind_PMF_eq11 p q dG_ang_bound IStar = dG_bind_PMF_kr_eliminated p q dG_ang_bound IStar`,
       so Eq. (11) is identically independent of `k_r > 0`.
    5. **Gauge Invariance 2 (PMF Zero-Point Shift `w(r) -> w(r) + c`)**:
       shifting `w(r*) -> w(r*) + c` and `I_0 -> exp(-c / (k_B T)) * I_0` leaves Eq. (11) invariant.
    6. **Gauge Invariance 3 (Bulk Reference Radius `r*` Invariance)**:
       when `w(r*) = w_0 - k_B T ln(r*^2)` in isotropic bulk, Eq. (11) takes the exact same value
       for any two bulk reference distances `r1, r2 > 0`. -/
theorem solution_pmf_ddm_path_independence_and_triple_gauge_invariance
    (p : ThermoParams) (z : DDMPartitionFuncs) (m : PMFPartitionFuncs)
    (q : PMFRestraintParams) (dG_ang_bound I0 w_rStar w0 c r1 r2 : ℝ)
    (hRL : m.Z_RL = z.Z_RL)
    (htransfer : z.Z_R * z.Z_L = m.Z_R_plus_L * z.Z_0)
    (hI0 : 0 < I0) (hr1 : 0 < r1) (hr2 : 0 < r2) :
    (dG_bind_PMF_exact p m = dG_bind_DDM p z ∧
      dG_bind_PMF_exact p m = dG_bind_exact p z.Z_RL z.Z_0 z.Z_R z.Z_L) ∧
    -p.kBT * Real.log ((p.V / p.V0) * pmfBulkPartitionRatio p q) = dG_restr_bulk p q ∧
    dG_bind_PMF_eq11 p q dG_ang_bound (Real.exp (w_rStar / p.kBT) * I0) =
      dG_bind_PMF_eq11_split p q dG_ang_bound w_rStar I0 ∧
    dG_bind_PMF_eq11 p q dG_ang_bound I0 = dG_bind_PMF_kr_eliminated p q dG_ang_bound I0 ∧
    dG_bind_PMF_eq11_split p q dG_ang_bound (w_rStar + c) (Real.exp (-c / p.kBT) * I0) =
      dG_bind_PMF_eq11_split p q dG_ang_bound w_rStar I0 ∧
    dG_bind_PMF_eq11_split p { q with rStar := r1, hrStar := hr1 } dG_ang_bound
        (w0 - p.kBT * Real.log (r1 ^ 2)) I0 =
      dG_bind_PMF_eq11_split p { q with rStar := r2, hrStar := hr2 } dG_ang_bound
        (w0 - p.kBT * Real.log (r2 ^ 2)) I0 := by
  have hkBT : 0 < p.kBT := p.hkBT
  -- 1. Path independence
  have hPMF_exact : dG_bind_PMF_exact p m = dG_bind_exact p z.Z_RL z.Z_0 z.Z_R z.Z_L := by
    unfold dG_bind_PMF_exact dG_bind_exact
    rw [Real.log_div m.hZ_RL.ne' m.hZ_RL_ang.ne',
      Real.log_div m.hZ_RL_ang.ne' m.hZ_R_plus_L_6.ne',
      Real.log_mul (div_pos p.hV p.hV0).ne' (div_pos m.hZ_R_plus_L_6 m.hZ_R_plus_L).ne',
      Real.log_div m.hZ_R_plus_L_6.ne' m.hZ_R_plus_L.ne',
      Real.log_mul (div_pos p.hV p.hV0).ne'
        (div_pos (mul_pos z.hZ_RL z.hZ_0) (mul_pos z.hZ_R z.hZ_L)).ne',
      htransfer,
      show (z.Z_RL * z.Z_0) / (m.Z_R_plus_L * z.Z_0) = z.Z_RL / m.Z_R_plus_L by
        field_simp [z.hZ_0.ne', m.hZ_R_plus_L.ne'],
      Real.log_div z.hZ_RL.ne' m.hZ_R_plus_L.ne', hRL]
    ring
  have hDDM_eq : dG_bind_DDM p z = dG_bind_exact p z.Z_RL z.Z_0 z.Z_R z.Z_L := by
    unfold dG_bind_DDM dG_restr_bound dG_decoupl_bound dG_restr_gas_exact dG_decoupl_bulk
      dG_bind_exact
    have ha : (p.V / p.V0) * (z.Z_RL_gas_restr / z.Z_RL_gas_site) *
        (z.Z_RL_gas_site / (z.Z_R * z.Z_L_gas)) =
        (p.V * z.Z_RL_gas_restr) / (p.V0 * (z.Z_R * z.Z_L_gas)) := by
      field_simp [p.hV0.ne', z.hZ_RL_gas_site.ne', z.hZ_R.ne', z.hZ_L_gas.ne']
    rw [Real.log_div z.hZ_RL.ne' z.hZ_RL_restr.ne',
      Real.log_div z.hZ_RL_restr.ne' z.hZ_RL_gas_restr.ne',
      ha, Real.log_div (mul_pos p.hV z.hZ_RL_gas_restr).ne'
        (mul_pos p.hV0 (mul_pos z.hZ_R z.hZ_L_gas)).ne',
      Real.log_mul p.hV.ne' z.hZ_RL_gas_restr.ne',
      Real.log_mul p.hV0.ne' (mul_pos z.hZ_R z.hZ_L_gas).ne',
      Real.log_mul z.hZ_R.ne' z.hZ_L_gas.ne',
      Real.log_div (mul_pos z.hZ_L_gas z.hZ_0).ne' z.hZ_L.ne',
      Real.log_mul z.hZ_L_gas.ne' z.hZ_0.ne',
      Real.log_mul (div_pos p.hV p.hV0).ne'
        (div_pos (mul_pos z.hZ_RL z.hZ_0) (mul_pos z.hZ_R z.hZ_L)).ne',
      Real.log_div p.hV.ne' p.hV0.ne',
      Real.log_div (mul_pos z.hZ_RL z.hZ_0).ne' (mul_pos z.hZ_R z.hZ_L).ne',
      Real.log_mul z.hZ_RL.ne' z.hZ_0.ne',
      Real.log_mul z.hZ_R.ne' z.hZ_L.ne']
    ring
  -- 2. Box volume V cancellation
  have hVcancel : -p.kBT * Real.log ((p.V / p.V0) * pmfBulkPartitionRatio p q) =
      dG_restr_bulk p q := by
    unfold pmfBulkPartitionRatio dG_restr_bulk C0
    congr 2
    field_simp [p.hV.ne', p.hV0.ne']
  -- 3. Split Eq. 11 equivalence
  have hsplit : dG_bind_PMF_eq11 p q dG_ang_bound (Real.exp (w_rStar / p.kBT) * I0) =
      dG_bind_PMF_eq11_split p q dG_ang_bound w_rStar I0 := by
    unfold dG_bind_PMF_eq11 dG_bind_PMF_eq11_split
    have hsq : 0 < Real.sqrt (2 * Real.pi * p.kBT / q.kr) :=
      Real.sqrt_pos.mpr (by have := q.hkr; positivity)
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (div_pos hI0 hsq).ne',
      Real.log_exp]
    field_simp [hkBT.ne']
    ring
  -- 4. Exact k_r elimination
  have hkr_elim : dG_bind_PMF_eq11 p q dG_ang_bound I0 =
      dG_bind_PMF_kr_eliminated p q dG_ang_bound I0 := by
    unfold dG_bind_PMF_eq11 dG_bind_PMF_kr_eliminated dG_restr_bulk
    have hsin1 : 0 < Real.sin q.theta0 := Real.sin_pos_of_pos_of_lt_pi q.htheta0_lo q.htheta0_hi
    have hsin2 : 0 < Real.sin q.Theta0 := Real.sin_pos_of_pos_of_lt_pi q.hTheta0_lo q.hTheta0_hi
    have hC0 : 0 < C0 p := div_pos one_pos p.hV0
    have h2piT : 0 < 2 * Real.pi * p.kBT := by positivity
    have hK5 : 0 < q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler :=
      mul_pos (mul_pos (mul_pos (mul_pos q.hkThetaPolar q.hkPhiPolar) q.hkThetaEuler)
        q.hkPhiEuler) q.hkPsiEuler
    have hprod6 : q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler =
        q.kr * (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler) := by ring
    have hpow52 : (2 * Real.pi * p.kBT) ^ ((5 : ℝ) / 2) =
        (2 * Real.pi * p.kBT) ^ 3 / Real.sqrt (2 * Real.pi * p.kBT) := by
      have hsq : Real.sqrt (2 * Real.pi * p.kBT) = (2 * Real.pi * p.kBT) ^ ((1 : ℝ) / 2) :=
        Real.sqrt_eq_rpow _
      rw [hsq, ← Real.rpow_natCast (2 * Real.pi * p.kBT) 3, ← Real.rpow_sub h2piT]
      norm_num
    have hcomb : (I0 / Real.sqrt (2 * Real.pi * p.kBT / q.kr)) *
        ((C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
          (8 * Real.pi ^ 2 *
            Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))) =
        (C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 *
          (2 * Real.pi * p.kBT) ^ ((5 : ℝ) / 2) * I0) /
          (8 * Real.pi ^ 2 *
            Real.sqrt (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)) := by
      rw [hprod6, Real.sqrt_mul q.hkr.le, Real.sqrt_div h2piT.le, hpow52]
      have hsqr : Real.sqrt q.kr ≠ 0 := (Real.sqrt_pos.mpr q.hkr).ne'
      have hsqT : Real.sqrt (2 * Real.pi * p.kBT) ≠ 0 := (Real.sqrt_pos.mpr h2piT).ne'
      have hsqK5 : Real.sqrt
          (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler) ≠ 0 :=
        (Real.sqrt_pos.mpr hK5).ne'
      field_simp [hsqr, hsqT, hsqK5, Real.pi_ne_zero]
    have hposA : 0 < I0 / Real.sqrt (2 * Real.pi * p.kBT / q.kr) :=
      div_pos hI0 (Real.sqrt_pos.mpr (div_pos h2piT q.hkr))
    have hposB : 0 < (C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 *
        (2 * Real.pi * p.kBT) ^ 3) /
        (8 * Real.pi ^ 2 *
          Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)) := by
      have h6 : 0 < q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler := by
        rw [hprod6]; exact mul_pos q.hkr hK5
      have hr : 0 < q.rStar := q.hrStar
      positivity
    rw [← hcomb, Real.log_mul hposA.ne' hposB.ne']
    ring
  -- 5. PMF additive zero-point gauge invariance
  have hshift : dG_bind_PMF_eq11_split p q dG_ang_bound (w_rStar + c) (Real.exp (-c / p.kBT) * I0) =
      dG_bind_PMF_eq11_split p q dG_ang_bound w_rStar I0 := by
    unfold dG_bind_PMF_eq11_split
    have hsq : 0 < Real.sqrt (2 * Real.pi * p.kBT / q.kr) :=
      Real.sqrt_pos.mpr (by have := q.hkr; positivity)
    rw [mul_div_assoc, Real.log_mul (Real.exp_pos _).ne' (div_pos hI0 hsq).ne', Real.log_exp]
    field_simp [hkBT.ne']
    ring
  -- 6. Bulk reference distance r* invariance
  have hrStar_inv : dG_bind_PMF_eq11_split p { q with rStar := r1, hrStar := hr1 } dG_ang_bound
        (w0 - p.kBT * Real.log (r1 ^ 2)) I0 =
      dG_bind_PMF_eq11_split p { q with rStar := r2, hrStar := hr2 } dG_ang_bound
        (w0 - p.kBT * Real.log (r2 ^ 2)) I0 := by
    unfold dG_bind_PMF_eq11_split dG_restr_bulk
    dsimp only
    have hsin1 : 0 < Real.sin q.theta0 := Real.sin_pos_of_pos_of_lt_pi q.htheta0_lo q.htheta0_hi
    have hsin2 : 0 < Real.sin q.Theta0 := Real.sin_pos_of_pos_of_lt_pi q.hTheta0_lo q.hTheta0_hi
    have hC0 : 0 < C0 p := div_pos one_pos p.hV0
    have hK6 : 0 < q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos q.hkr q.hkThetaPolar) q.hkPhiPolar)
        q.hkThetaEuler) q.hkPhiEuler) q.hkPsiEuler
    let R0 := (C0 p * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
      (8 * Real.pi ^ 2 *
        Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))
    have hR0 : 0 < R0 := by dsimp only [R0]; positivity
    have hfac : ∀ r : ℝ, 0 < r →
        (C0 p * r ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
          (8 * Real.pi ^ 2 *
            Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)) =
          r ^ 2 * R0 := by
      intro r _; dsimp only [R0]; ring
    rw [hfac r1 hr1, hfac r2 hr2,
      Real.log_mul (pow_pos hr1 2).ne' hR0.ne',
      Real.log_mul (pow_pos hr2 2).ne' hR0.ne']
    ring
  exact ⟨⟨by rw [hPMF_exact, hDDM_eq], hPMF_exact⟩, hVcancel, hsplit, hkr_elim, hshift, hrStar_inv⟩

/-! ### Suite 4: Exact Comparison with Woo & Roux (2005) & Spherical Curvature Correction -/

/-- **Theorem 4 (Exact Difference Identity vs. Woo & Roux, Stiff-Restraint Equivalence &
    Exact Fourier–Gaussian Curvature Shift — Eqs. 12–14.2)**:
    1. **General Difference Identity**: For ANY positive `IStar, J_a, J_o` with
       `dG_ang_bound = dG_o_site + dG_a_site`,
       `dG_bind_PMF_eq11 - dG_bind_WooRoux = k_B T ln(J_a / J_a^stiff) + k_B T ln(J_o / J_o^stiff)`.
    2. **Exact Stiff-Restraint Equivalence (Eqs. 13, 14, 14.1, 14.2)**: When `J_a = J_a^stiff`
       and `J_o = J_o^stiff`, `dG_bind_PMF_eq11 = dG_bind_WooRoux` identically.
    3. **Exact Spherical-Jacobian Curvature Integral**:
       `sinGaussianCurvatureIntegral kBT k theta0 = sin(theta0) sqrt(2 pi kBT / k) exp(-kBT / (2 k))`,
       strictly smaller than the stiff-restraint approximation `sin(theta0) sqrt(2 pi kBT / k)`.
    4. **Exact Curvature Shift Corollary**: Using the exact curvature-adjusted integrals
       `J_a = J_a^stiff * exp(-kBT / (2 k_theta))` and `J_o = J_o^stiff * exp(-kBT / (2 k_Theta))`
       gives `dG_bind_PMF_eq11 - dG_bind_WooRoux = -(kBT^2 / 2) * (1 / k_theta + 1 / k_Theta) < 0`. -/
theorem solution_woo_roux_equivalence_and_curvature_correction
    (p : ThermoParams) (q : PMFRestraintParams)
    (dG_o_site dG_a_site IStar J_a J_o : ℝ)
    (hIStar : 0 < IStar) (hJa : 0 < J_a) (hJo : 0 < J_o) :
    dG_bind_PMF_eq11 p q (dG_o_site + dG_a_site) IStar -
      dG_bind_WooRoux p q dG_o_site dG_a_site IStar J_a J_o =
      p.kBT * Real.log (J_a / Ja_stiff p q) + p.kBT * Real.log (J_o / Jo_stiff p q) ∧
    dG_bind_PMF_eq11 p q (dG_o_site + dG_a_site) IStar =
      dG_bind_WooRoux p q dG_o_site dG_a_site IStar (Ja_stiff p q) (Jo_stiff p q) ∧
    (sinGaussianCurvatureIntegral p.kBT q.kThetaPolar q.theta0 =
      Real.sin q.theta0 * Real.sqrt (2 * Real.pi * p.kBT / q.kThetaPolar) *
        Real.exp (-(p.kBT / (2 * q.kThetaPolar))) ∧
     sinGaussianCurvatureIntegral p.kBT q.kThetaPolar q.theta0 <
      Real.sin q.theta0 * Real.sqrt (2 * Real.pi * p.kBT / q.kThetaPolar)) ∧
    (dG_bind_PMF_eq11 p q (dG_o_site + dG_a_site) IStar -
      dG_bind_WooRoux p q dG_o_site dG_a_site IStar
        (Ja_stiff p q * Real.exp (-(p.kBT / (2 * q.kThetaPolar))))
        (Jo_stiff p q * Real.exp (-(p.kBT / (2 * q.kThetaEuler)))) =
        -(p.kBT ^ 2 / 2) * (1 / q.kThetaPolar + 1 / q.kThetaEuler) ∧
     -(p.kBT ^ 2 / 2) * (1 / q.kThetaPolar + 1 / q.kThetaEuler) < 0) := by
  have hkBT : 0 < p.kBT := p.hkBT
  have hsin1 : 0 < Real.sin q.theta0 := Real.sin_pos_of_pos_of_lt_pi q.htheta0_lo q.htheta0_hi
  have hsin2 : 0 < Real.sin q.Theta0 := Real.sin_pos_of_pos_of_lt_pi q.hTheta0_lo q.hTheta0_hi
  have hC0 : 0 < C0 p := div_pos one_pos p.hV0
  have h2piT : 0 < 2 * Real.pi * p.kBT := by positivity
  have hJa_stiff : 0 < Ja_stiff p q := by
    unfold Ja_stiff
    have := q.hkThetaPolar; have := q.hkPhiPolar
    positivity
  have hJo_stiff : 0 < Jo_stiff p q := by
    unfold Jo_stiff
    have := q.hkThetaEuler; have := q.hkPhiEuler; have := q.hkPsiEuler
    positivity
  -- Core algebraic factorization connecting Eq. (11) to Woo & Roux Eq. (12)
  have hdiff : ∀ (ja jo : ℝ), 0 < ja → 0 < jo →
      dG_bind_PMF_eq11 p q (dG_o_site + dG_a_site) IStar -
        dG_bind_WooRoux p q dG_o_site dG_a_site IStar ja jo =
        p.kBT * Real.log (ja / Ja_stiff p q) + p.kBT * Real.log (jo / Jo_stiff p q) := by
    intro ja jo hja hjo
    -- First eliminate kr using the exact identity
    have hK5 : 0 < q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler :=
      mul_pos (mul_pos (mul_pos (mul_pos q.hkThetaPolar q.hkPhiPolar) q.hkThetaEuler)
        q.hkPhiEuler) q.hkPsiEuler
    have hprod6 : q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler =
        q.kr * (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler) := by ring
    have hpow52 : (2 * Real.pi * p.kBT) ^ ((5 : ℝ) / 2) =
        (2 * Real.pi * p.kBT) * (2 * Real.pi * p.kBT) ^ ((3 : ℝ) / 2) := by
      rw [show ((5 : ℝ) / 2) = 1 + ((3 : ℝ) / 2) by norm_num, Real.rpow_add h2piT, Real.rpow_one]
    have hpow52' : (2 * Real.pi * p.kBT) ^ ((5 : ℝ) / 2) =
        (2 * Real.pi * p.kBT) ^ 3 / Real.sqrt (2 * Real.pi * p.kBT) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi * p.kBT) 3, ← Real.rpow_sub h2piT]
      norm_num
    have hprod_stiff : (C0 p * q.rStar ^ 2 * Ja_stiff p q * IStar) * (Jo_stiff p q / (8 * Real.pi ^ 2)) =
        (IStar / Real.sqrt (2 * Real.pi * p.kBT / q.kr)) *
          ((C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
            (8 * Real.pi ^ 2 *
              Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))) := by
      unfold Ja_stiff Jo_stiff
      rw [hprod6, Real.sqrt_mul q.hkr.le, Real.sqrt_div h2piT.le]
      have hsq2 : Real.sqrt (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler) =
          Real.sqrt (q.kThetaPolar * q.kPhiPolar) *
            Real.sqrt (q.kThetaEuler * q.kPhiEuler * q.kPsiEuler) := by
        rw [← Real.sqrt_mul (mul_pos q.hkThetaPolar q.hkPhiPolar).le]
        congr 1; ring
      rw [hsq2]
      have h3 : (2 * Real.pi * p.kBT) ^ 3 / Real.sqrt (2 * Real.pi * p.kBT) =
          (2 * Real.pi * p.kBT) * (2 * Real.pi * p.kBT) ^ ((3 : ℝ) / 2) := by
        rw [← hpow52', hpow52]
      have hsqT : Real.sqrt (2 * Real.pi * p.kBT) ≠ 0 := (Real.sqrt_pos.mpr h2piT).ne'
      have hsqr : Real.sqrt q.kr ≠ 0 := (Real.sqrt_pos.mpr q.hkr).ne'
      have hsqA : Real.sqrt (q.kThetaPolar * q.kPhiPolar) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos q.hkThetaPolar q.hkPhiPolar)).ne'
      have hsqO : Real.sqrt (q.kThetaEuler * q.kPhiEuler * q.kPsiEuler) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos (mul_pos q.hkThetaEuler q.hkPhiEuler) q.hkPsiEuler)).ne'
      calc (C0 p * q.rStar ^ 2 * (Real.sin q.theta0 * (2 * Real.pi * p.kBT) /
              Real.sqrt (q.kThetaPolar * q.kPhiPolar)) * IStar) *
            (Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ ((3 : ℝ) / 2) /
              Real.sqrt (q.kThetaEuler * q.kPhiEuler * q.kPsiEuler) / (8 * Real.pi ^ 2))
          = (C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 *
              ((2 * Real.pi * p.kBT) * (2 * Real.pi * p.kBT) ^ ((3 : ℝ) / 2)) * IStar) /
              (8 * Real.pi ^ 2 * Real.sqrt (q.kThetaPolar * q.kPhiPolar) *
                Real.sqrt (q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)) := by
            field_simp [hsqA, hsqO, Real.pi_ne_zero]
        _ = (C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 *
              ((2 * Real.pi * p.kBT) ^ 3 / Real.sqrt (2 * Real.pi * p.kBT)) * IStar) /
              (8 * Real.pi ^ 2 * Real.sqrt (q.kThetaPolar * q.kPhiPolar) *
                Real.sqrt (q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)) := by rw [← h3]
        _ = (IStar / (Real.sqrt (2 * Real.pi * p.kBT) / Real.sqrt q.kr)) *
              ((C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 *
                (2 * Real.pi * p.kBT) ^ 3) /
                (8 * Real.pi ^ 2 * (Real.sqrt q.kr * (Real.sqrt (q.kThetaPolar * q.kPhiPolar) *
                  Real.sqrt (q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))))) := by
            field_simp [hsqT, hsqr, hsqA, hsqO, Real.pi_ne_zero]
    unfold dG_bind_PMF_eq11 dG_restr_bulk dG_bind_WooRoux SStar_WR dG_o_bulk_WR
    have hpos1 : 0 < IStar / Real.sqrt (2 * Real.pi * p.kBT / q.kr) :=
      div_pos hIStar (Real.sqrt_pos.mpr (div_pos h2piT q.hkr))
    have hpos2 : 0 < (C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 *
        (2 * Real.pi * p.kBT) ^ 3) /
        (8 * Real.pi ^ 2 *
          Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)) := by
      have h6 : 0 < q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler := by
        rw [hprod6]; exact mul_pos q.hkr hK5
      have hr := q.hrStar
      positivity
    have hpos3 : 0 < C0 p * (q.rStar ^ 2 * Ja_stiff p q) * IStar := by
      have hr := q.hrStar; positivity
    have hpos4 : 0 < Jo_stiff p q / (8 * Real.pi ^ 2) := by positivity
    have hlog_eq := congr_arg Real.log hprod_stiff
    rw [Real.log_mul (by have hr := q.hrStar; positivity) hpos4.ne',
      Real.log_mul hpos1.ne' hpos2.ne'] at hlog_eq
    have hja_fac : C0 p * (q.rStar ^ 2 * ja) * IStar =
        (ja / Ja_stiff p q) * (C0 p * q.rStar ^ 2 * Ja_stiff p q * IStar) := by
      field_simp [hJa_stiff.ne']
    have hjo_fac : jo / (8 * Real.pi ^ 2) =
        (jo / Jo_stiff p q) * (Jo_stiff p q / (8 * Real.pi ^ 2)) := by
      field_simp [hJo_stiff.ne']
    rw [hja_fac, hjo_fac,
      Real.log_mul (div_pos hja hJa_stiff).ne' (by have hr := q.hrStar; positivity),
      Real.log_mul (div_pos hjo hJo_stiff).ne' hpos4.ne']
    have hkl := congr_arg (p.kBT * ·) hlog_eq
    linarith
  have hequiv : dG_bind_PMF_eq11 p q (dG_o_site + dG_a_site) IStar =
      dG_bind_WooRoux p q dG_o_site dG_a_site IStar (Ja_stiff p q) (Jo_stiff p q) := by
    have h := hdiff (Ja_stiff p q) (Jo_stiff p q) hJa_stiff hJo_stiff
    rw [div_self hJa_stiff.ne', div_self hJo_stiff.ne', Real.log_one] at h
    linarith
  -- Curvature integral
  have hcurv_eq : sinGaussianCurvatureIntegral p.kBT q.kThetaPolar q.theta0 =
      Real.sin q.theta0 * Real.sqrt (2 * Real.pi * p.kBT / q.kThetaPolar) *
        Real.exp (-(p.kBT / (2 * q.kThetaPolar))) := by
    unfold sinGaussianCurvatureIntegral
    have hb : 0 < q.kThetaPolar / (2 * p.kBT) := div_pos q.hkThetaPolar (by positivity)
    rw [gauss_sin_curvature_aux hb]
    have h1 : Real.pi / (q.kThetaPolar / (2 * p.kBT)) = 2 * Real.pi * p.kBT / q.kThetaPolar := by
      field_simp [hkBT.ne', q.hkThetaPolar.ne']
    have h2 : 1 / (4 * (q.kThetaPolar / (2 * p.kBT))) = p.kBT / (2 * q.kThetaPolar) := by
      field_simp [hkBT.ne', q.hkThetaPolar.ne']; ring
    rw [h1, h2]
  have hcurv_lt : sinGaussianCurvatureIntegral p.kBT q.kThetaPolar q.theta0 <
      Real.sin q.theta0 * Real.sqrt (2 * Real.pi * p.kBT / q.kThetaPolar) := by
    rw [hcurv_eq]
    have hexp : Real.exp (-(p.kBT / (2 * q.kThetaPolar))) < 1 := by
      rw [Real.exp_lt_one_iff]
      have : 0 < p.kBT / (2 * q.kThetaPolar) := div_pos hkBT (by have := q.hkThetaPolar; positivity)
      linarith
    have hpre : 0 < Real.sin q.theta0 * Real.sqrt (2 * Real.pi * p.kBT / q.kThetaPolar) :=
      mul_pos hsin1 (Real.sqrt_pos.mpr (div_pos h2piT q.hkThetaPolar))
    nlinarith
  -- Curvature shift corollary
  have hshift_curv : dG_bind_PMF_eq11 p q (dG_o_site + dG_a_site) IStar -
      dG_bind_WooRoux p q dG_o_site dG_a_site IStar
        (Ja_stiff p q * Real.exp (-(p.kBT / (2 * q.kThetaPolar))))
        (Jo_stiff p q * Real.exp (-(p.kBT / (2 * q.kThetaEuler)))) =
      -(p.kBT ^ 2 / 2) * (1 / q.kThetaPolar + 1 / q.kThetaEuler) := by
    rw [hdiff _ _ (mul_pos hJa_stiff (Real.exp_pos _)) (mul_pos hJo_stiff (Real.exp_pos _)),
      mul_div_cancel_left₀ _ hJa_stiff.ne', mul_div_cancel_left₀ _ hJo_stiff.ne',
      Real.log_exp, Real.log_exp]
    field_simp [q.hkThetaPolar.ne', q.hkThetaEuler.ne']
    ring
  have hshift_neg : -(p.kBT ^ 2 / 2) * (1 / q.kThetaPolar + 1 / q.kThetaEuler) < 0 := by
    have h1 : 0 < p.kBT ^ 2 / 2 := by positivity
    have h2 : 0 < 1 / q.kThetaPolar + 1 / q.kThetaEuler :=
      add_pos (one_div_pos.mpr q.hkThetaPolar) (one_div_pos.mpr q.hkThetaEuler)
    nlinarith
  exact ⟨hdiff J_a J_o hJa hJo, hequiv, ⟨hcurv_eq, hcurv_lt⟩, ⟨hshift_curv, hshift_neg⟩⟩

/-! ### Suite 5: Rocklin Periodic-Box Electrostatic Finite-Size Scaling & Cancellation (Eq. 17) -/

/-- **Theorem 5 (Electrostatic Finite-Size Corrections, `O(1/L)` & `O(1/L^3)` Scaling and
    Neutral-Difference Cancellation — Eq. 17, Rocklin et al. 2013 Ref. 19)**:
    1. **Exact neutral-ligand vanishing**: when `Q_L = 0`, all four finite-size terms and their
       sum `dG_elec_corr_finite_size` vanish identically.
    2. **Exact `O(1/L)` cancellation in neutral-receptor equal-box binding**: when `Q_R = 0` and
       `L_comp = L_bulk = L`, `ddG_NET e L L = 0`, leaving pure `O(1/L^3)` scaling.
    3. **Exact equal-box `(A1/L + A3/L^3)` decomposition** with leading coefficient
       `A1 = -(xi_EW / (4 pi eps_0 eps_S)) * (Q_R * Q_L)`.
    4. **Opposite-sign NET vs. USV & exact cancellation radius**: whenever `(Q_host + Q_L)^2 - Q_host^2 != 0`,
       `dG_NET_box` and `dG_USV_box` have strictly opposite signs and cancel iff
       `R_I^2 = (3 * (-xi_EW) / (4 pi (eps_S - 1))) * L^2`.
    5. **Strictly negative discrete-solvent correction for anionic ligands** (`Q_L < 0`,
       `V_prot / L_comp^3 > V_lig / L_bulk^3`), explaining Table 3's `-1.9` to `-2.0 kcal/mol`.
    6. **Exact thermodynamic limit**: `dG_elec_corr_finite_size e L L -> 0` as `L -> +inf`. -/
theorem solution_finite_size_electrostatic_scaling_and_cancellation
    (e : FiniteSizeElecParams) (L_comp L_bulk L R_I Q_host : ℝ)
    (hL : 0 < L)
    (hQsq : (Q_host + e.Q_L) ^ 2 - Q_host ^ 2 ≠ 0) (hRI : 0 < R_I) :
    dG_elec_corr_finite_size { e with Q_L := 0 } L_comp L_bulk = 0 ∧
    ddG_NET { e with Q_R := 0 } L L = 0 ∧
    dG_elec_corr_finite_size e L L =
      (-(e.xiEW / (4 * Real.pi * e.eps0 * e.epsS)) * (e.Q_R * e.Q_L)) / L +
      (-(1 / (6 * e.eps0)) * (1 - 1 / e.epsS) *
          (e.R_comp ^ 2 * ((e.Q_R + e.Q_L) ^ 2 - e.Q_R ^ 2) - e.R_bulk ^ 2 * e.Q_L ^ 2) +
        (e.gammaS * e.Q_L * e.rhoW / (6 * e.eps0)) * (e.V_prot - e.V_lig) +
        e.Q_L * (e.I_RIP_comp - e.I_RIP_bulk)) / L ^ 3 ∧
    (dG_NET_box e Q_host e.Q_L L * dG_USV_box e Q_host e.Q_L R_I L < 0 ∧
     (dG_NET_box e Q_host e.Q_L L + dG_USV_box e Q_host e.Q_L R_I L = 0 ↔
       R_I ^ 2 = (3 * (-e.xiEW)) / (4 * Real.pi * (e.epsS - 1)) * L ^ 2)) ∧
    (e.Q_L < 0 → e.V_lig / L_bulk ^ 3 < e.V_prot / L_comp ^ 3 →
      ddG_DSC e L_comp L_bulk < 0) ∧
    Tendsto (fun x : ℝ => dG_elec_corr_finite_size e x x) atTop (nhds 0) := by
  have heps0 : 0 < e.eps0 := e.heps0
  have hepsS : 1 < e.epsS := e.hepsS
  have hepsS_pos : 0 < e.epsS := lt_trans zero_lt_one hepsS
  have hxi_pos : 0 < -e.xiEW := by linarith [e.hxiEW]
  -- 1. Neutral ligand vanishing
  have hneutral : dG_elec_corr_finite_size { e with Q_L := 0 } L_comp L_bulk = 0 := by
    unfold dG_elec_corr_finite_size ddG_NET ddG_USV ddG_DSC ddG_RIP dG_NET_box dG_USV_box
    simp
  -- 2. Neutral receptor O(1/L) cancellation
  have hQR0 : ddG_NET { e with Q_R := 0 } L L = 0 := by
    unfold ddG_NET dG_NET_box
    simp
  -- 3. Equal-box A1/L + A3/L^3 decomposition
  have hdecomp : ∀ x : ℝ, x ≠ 0 →
      dG_elec_corr_finite_size e x x =
        (-(e.xiEW / (4 * Real.pi * e.eps0 * e.epsS)) * (e.Q_R * e.Q_L)) / x +
        (-(1 / (6 * e.eps0)) * (1 - 1 / e.epsS) *
            (e.R_comp ^ 2 * ((e.Q_R + e.Q_L) ^ 2 - e.Q_R ^ 2) - e.R_bulk ^ 2 * e.Q_L ^ 2) +
          (e.gammaS * e.Q_L * e.rhoW / (6 * e.eps0)) * (e.V_prot - e.V_lig) +
          e.Q_L * (e.I_RIP_comp - e.I_RIP_bulk)) / x ^ 3 := by
    intro x hx
    unfold dG_elec_corr_finite_size ddG_NET ddG_USV ddG_DSC ddG_RIP dG_NET_box dG_USV_box
    field_simp [hx, heps0.ne', hepsS_pos.ne', Real.pi_ne_zero]
    ring
  -- 4. Opposite signs and exact cancellation radius
  have hopp : dG_NET_box e Q_host e.Q_L L * dG_USV_box e Q_host e.Q_L R_I L < 0 := by
    unfold dG_NET_box dG_USV_box
    have hfac1 : 0 < -(e.xiEW / (8 * Real.pi * e.eps0 * e.epsS)) := by
      have hden : 0 < 8 * Real.pi * e.eps0 * e.epsS := by positivity
      have : e.xiEW / (8 * Real.pi * e.eps0 * e.epsS) < 0 := div_neg_of_neg_of_pos e.hxiEW hden
      linarith
    have hfac2 : 0 < (1 / (6 * e.eps0)) * (1 - 1 / e.epsS) * R_I ^ 2 := by
      have h1 : 0 < 1 - 1 / e.epsS := by
        rw [sub_pos, div_lt_one hepsS_pos]
        exact hepsS
      positivity
    have hsq : 0 < ((Q_host + e.Q_L) ^ 2 - Q_host ^ 2) ^ 2 := sq_pos_of_ne_zero hQsq
    have hprod : (-(e.xiEW / (8 * Real.pi * e.eps0 * e.epsS)) *
        ((Q_host + e.Q_L) ^ 2 - Q_host ^ 2) / L) *
        (-(1 / (6 * e.eps0)) * (1 - 1 / e.epsS) * R_I ^ 2 *
          ((Q_host + e.Q_L) ^ 2 - Q_host ^ 2) / L ^ 3) =
        -((-(e.xiEW / (8 * Real.pi * e.eps0 * e.epsS))) *
          ((1 / (6 * e.eps0)) * (1 - 1 / e.epsS) * R_I ^ 2) *
          ((Q_host + e.Q_L) ^ 2 - Q_host ^ 2) ^ 2 / L ^ 4) := by ring
    rw [hprod]
    have hpos : 0 < (-(e.xiEW / (8 * Real.pi * e.eps0 * e.epsS))) *
        ((1 / (6 * e.eps0)) * (1 - 1 / e.epsS) * R_I ^ 2) *
        ((Q_host + e.Q_L) ^ 2 - Q_host ^ 2) ^ 2 / L ^ 4 := by positivity
    linarith
  have hcancel_rad : dG_NET_box e Q_host e.Q_L L + dG_USV_box e Q_host e.Q_L R_I L = 0 ↔
      R_I ^ 2 = (3 * (-e.xiEW)) / (4 * Real.pi * (e.epsS - 1)) * L ^ 2 := by
    unfold dG_NET_box dG_USV_box
    have heps_sub : e.epsS - 1 ≠ 0 := by linarith
    have hsum : -(e.xiEW / (8 * Real.pi * e.eps0 * e.epsS)) *
        ((Q_host + e.Q_L) ^ 2 - Q_host ^ 2) / L +
        -(1 / (6 * e.eps0)) * (1 - 1 / e.epsS) * R_I ^ 2 *
          ((Q_host + e.Q_L) ^ 2 - Q_host ^ 2) / L ^ 3 =
        ((Q_host + e.Q_L) ^ 2 - Q_host ^ 2) / (24 * Real.pi * e.eps0 * e.epsS * L ^ 3) *
          (3 * (-e.xiEW) * L ^ 2 - 4 * Real.pi * (e.epsS - 1) * R_I ^ 2) := by
      field_simp [heps0.ne', hepsS_pos.ne', hL.ne', Real.pi_ne_zero]
      ring
    rw [hsum]
    have hpre_ne : ((Q_host + e.Q_L) ^ 2 - Q_host ^ 2) /
        (24 * Real.pi * e.eps0 * e.epsS * L ^ 3) ≠ 0 := by
      refine div_ne_zero hQsq ?_
      positivity
    rw [mul_eq_zero]
    constructor
    · intro h
      have h0 : 3 * (-e.xiEW) * L ^ 2 - 4 * Real.pi * (e.epsS - 1) * R_I ^ 2 = 0 :=
        h.resolve_left hpre_ne
      field_simp [Real.pi_ne_zero, heps_sub]
      linarith
    · intro h
      right
      have h' : 4 * Real.pi * (e.epsS - 1) * R_I ^ 2 = 3 * (-e.xiEW) * L ^ 2 := by
        rw [h]
        field_simp [Real.pi_ne_zero, heps_sub]
      linarith
  -- 5. Negative DSC for anionic ligands
  have hdsc_neg : e.Q_L < 0 → e.V_lig / L_bulk ^ 3 < e.V_prot / L_comp ^ 3 →
      ddG_DSC e L_comp L_bulk < 0 := by
    intro hQL hVdom
    unfold ddG_DSC
    have h1 : e.gammaS * e.Q_L * e.rhoW / (6 * e.eps0) < 0 := by
      have hnum : e.gammaS * e.Q_L * e.rhoW < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg e.hgammaS hQL) e.hrhoW
      exact div_neg_of_neg_of_pos hnum (by positivity)
    have h2 : 0 < e.V_prot / L_comp ^ 3 - e.V_lig / L_bulk ^ 3 := sub_pos.mpr hVdom
    exact mul_neg_of_neg_of_pos h1 h2
  -- 6. Thermodynamic limit L -> +inf
  have htend : Tendsto (fun x : ℝ => dG_elec_corr_finite_size e x x) atTop (nhds 0) := by
    let A1 := -(e.xiEW / (4 * Real.pi * e.eps0 * e.epsS)) * (e.Q_R * e.Q_L)
    let A3 := -(1 / (6 * e.eps0)) * (1 - 1 / e.epsS) *
        (e.R_comp ^ 2 * ((e.Q_R + e.Q_L) ^ 2 - e.Q_R ^ 2) - e.R_bulk ^ 2 * e.Q_L ^ 2) +
      (e.gammaS * e.Q_L * e.rhoW / (6 * e.eps0)) * (e.V_prot - e.V_lig) +
      e.Q_L * (e.I_RIP_comp - e.I_RIP_bulk)
    have ht1 : Tendsto (fun x : ℝ => A1 / x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have ht3 : Tendsto (fun x : ℝ => A3 / x ^ 3) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
    have ht : Tendsto (fun x : ℝ => A1 / x + A3 / x ^ 3) atTop (nhds 0) := by
      simpa using ht1.add ht3
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (hdecomp x hx.ne').symm
  exact ⟨hneutral, hQR0, hdecomp L hL.ne', ⟨hopp, hcancel_rad⟩, hdsc_neg, htend⟩

/-! ### Suite 6: Formal Audit & Repairs of Verbatim Published Errata 1–5 (`PMC6061996.xml`) -/

/-- **Theorem 6 (Formal Audit of Verbatim Published Errata 1–5 in `PMC6061996.xml`)**:
    1. **Erratum 1 (`M34`, Zwanzig formula after Eq. 4.4)**:
       (a) Exact forward (`lambda=0`) and reverse (`lambda=1`) Zwanzig identities coincide:
           `zwanzigForward kBT w U = zwanzigReverse kBT w U`;
       (b) For nonnegative restraint `U >= 0`, `0 <= zwanzigForward kBT w U`;
       (c) Applying the printed `+k_B T ln <exp(+U/(k_B T))>` to the stated `lambda_restr = 0`
           unrestrained ensemble satisfies `zwanzigForward <= zwanzigPublishedWrongOnLambda0`, with
           **strict overestimation** whenever `U` is non-constant across positive-weight states.
    2. **Erratum 2 (`FD9`/`M40`, Eq. 5 missing `=` sign)**:
       The verbatim middle sum equals `2 * dG_restr_gas_analytical p J_site`, strictly disagreeing
       with `dG_restr_gas_analytical p J_site` whenever `J_site != V_0`.
    3. **Erratum 3 (`FD20`/`M91`, Eq. 10.2.6 missing minus sign in `exp(+H/(k_B T))`)**:
       `eq10_2_6_boltzmannRatio kBT H = exp(2 H / kBT) > 1` for every `H > 0`.
    4. **Erratum 4 (`M138`, missing `1/2` in inline Gaussian integral before Eq. 14.1)**:
       `gauss1DPrintedNoHalf kBT k x0 = sqrt(pi kBT / k)`, off from `gauss1DIntegral` by an exact
       factor of `sqrt 2` per DOF, creating an exact 5-DOF free-energy bias `(5/2) kBT ln 2 > 0`.
    5. **Erratum 5 (`M143`, angular force constants `kJ rad^-1 mol^-1`)**:
       Both harmonic potential homogeneity and Eq. (11) dimensionlessness uniquely force `a_k = -2`
       (`kJ rad^-2 mol^-1`), whereas printed `a_k = -1` leaves angle exponent `+1` in `U_theta` and
       `-5/2` inside Eq. (11)'s logarithm. -/
theorem solution_errata_zwanzig_boltzmann_gaussian_and_dimensions
    (p : ThermoParams) (z : DDMPartitionFuncs)
    {n : ℕ} (w U : Fin n → ℝ) (i0 j0 : Fin n)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i : Fin n, w i = 1)
    (hU_nonneg : ∀ i, 0 ≤ U i) (hU_nonconst : U i0 ≠ U j0)
    (V_site J_site H k x0 : ℝ) (hVs : 0 < V_site) (hJs : 0 < J_site) (hJs_ne : J_site ≠ p.V0)
    (hratio1 : z.Z_RL_gas_restr / z.Z_RL_gas_site = J_site / V_site)
    (hratio2 : z.Z_RL_gas_site / (z.Z_R * z.Z_L_gas) = V_site / p.V)
    (hH : 0 < H) (hk : 0 < k) (a_k : ℚ) :
    (zwanzigForward p.kBT w U = zwanzigReverse p.kBT w U ∧
     0 ≤ zwanzigForward p.kBT w U ∧
     zwanzigForward p.kBT w U < zwanzigPublishedWrongOnLambda0 p.kBT w U) ∧
    (dG_restr_gas_eq5_printed p z V_site J_site = 2 * dG_restr_gas_analytical p J_site ∧
     dG_restr_gas_eq5_printed p z V_site J_site ≠ dG_restr_gas_analytical p J_site) ∧
    (eq10_2_6_boltzmannRatio p.kBT H = Real.exp (2 * H / p.kBT) ∧
     1 < eq10_2_6_boltzmannRatio p.kBT H) ∧
    (gauss1DPrintedNoHalf p.kBT k x0 = Real.sqrt (Real.pi * p.kBT / k) ∧
     gauss1DIntegral p.kBT k x0 / gauss1DPrintedNoHalf p.kBT k x0 = Real.sqrt 2 ∧
     -p.kBT * Real.log ((1 / Real.sqrt 2) ^ 5) = (5 / 2 : ℝ) * p.kBT * Real.log 2 ∧
     0 < (5 / 2 : ℝ) * p.kBT * Real.log 2) ∧
    ((harmonicAnglePotentialDim a_k = ⟨1, 0, 0⟩ ↔ a_k = -2) ∧
     (eq11LogArgDim a_k = ⟨0, 0, 0⟩ ↔ a_k = -2) ∧
     harmonicAnglePotentialDim (-1) = ⟨1, 0, 1⟩ ∧
     eq11LogArgDim (-1) = ⟨0, 0, -(5 / 2)⟩) := by
  have hkBT : 0 < p.kBT := p.hkBT
  -- Erratum 1: Zwanzig forward = reverse, nonnegativity, and strict Cauchy–Schwarz bias
  have hZ_pos : 0 < ∑ i : Fin n, w i * Real.exp (-U i / p.kBT) := by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * Real.exp (-U i / p.kBT) :=
      fun i _ => mul_nonneg (hw_pos i).le (Real.exp_pos _).le
    exact Finset.sum_pos' hnn ⟨i0, Finset.mem_univ i0, mul_pos (hw_pos i0) (Real.exp_pos _)⟩
  have hZp_pos : 0 < ∑ i : Fin n, w i * Real.exp (U i / p.kBT) := by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ w i * Real.exp (U i / p.kBT) :=
      fun i _ => mul_nonneg (hw_pos i).le (Real.exp_pos _).le
    exact Finset.sum_pos' hnn ⟨i0, Finset.mem_univ i0, mul_pos (hw_pos i0) (Real.exp_pos _)⟩
  have hzw_eq : zwanzigForward p.kBT w U = zwanzigReverse p.kBT w U := by
    unfold zwanzigForward zwanzigReverse
    dsimp only
    have hsum_simp : ∑ i : Fin n,
        (w i * Real.exp (-U i / p.kBT) / (∑ j : Fin n, w j * Real.exp (-U j / p.kBT))) *
          Real.exp (U i / p.kBT) =
        (∑ j : Fin n, w j * Real.exp (-U j / p.kBT))⁻¹ := by
      have hterm : ∀ i : Fin n,
          (w i * Real.exp (-U i / p.kBT) / (∑ j : Fin n, w j * Real.exp (-U j / p.kBT))) *
            Real.exp (U i / p.kBT) =
          w i * (∑ j : Fin n, w j * Real.exp (-U j / p.kBT))⁻¹ := by
        intro i
        have hexp : Real.exp (-U i / p.kBT) * Real.exp (U i / p.kBT) = 1 := by
          rw [← Real.exp_add]
          have : -U i / p.kBT + U i / p.kBT = 0 := by ring
          rw [this, Real.exp_zero]
        rw [div_eq_mul_inv]
        calc w i * Real.exp (-U i / p.kBT) * (∑ j : Fin n, w j * Real.exp (-U j / p.kBT))⁻¹ *
              Real.exp (U i / p.kBT)
            = w i * (Real.exp (-U i / p.kBT) * Real.exp (U i / p.kBT)) *
                (∑ j : Fin n, w j * Real.exp (-U j / p.kBT))⁻¹ := by ring
          _ = w i * (∑ j : Fin n, w j * Real.exp (-U j / p.kBT))⁻¹ := by rw [hexp, mul_one]
      simp_rw [hterm, ← Finset.sum_mul, hw_sum, one_mul]
    rw [hsum_simp, Real.log_inv]
    ring
  have hzw_nonneg : 0 ≤ zwanzigForward p.kBT w U := by
    unfold zwanzigForward
    have hle1 : ∑ i : Fin n, w i * Real.exp (-U i / p.kBT) ≤ 1 := by
      calc ∑ i : Fin n, w i * Real.exp (-U i / p.kBT)
          ≤ ∑ i : Fin n, w i * 1 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            refine mul_le_mul_of_nonneg_left ?_ (hw_pos i).le
            rw [Real.exp_le_one_iff]
            exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hU_nonneg i)) hkBT.le
        _ = 1 := by simp [hw_sum]
    have hlog : Real.log (∑ i : Fin n, w i * Real.exp (-U i / p.kBT)) ≤ 0 :=
      Real.log_nonpos hZ_pos.le hle1
    nlinarith
  have hzw_strict : zwanzigForward p.kBT w U < zwanzigPublishedWrongOnLambda0 p.kBT w U := by
    unfold zwanzigForward zwanzigPublishedWrongOnLambda0
    let a : Fin n → ℝ := fun i => Real.exp (U i / p.kBT)
    have ha_pos : ∀ i, 0 < a i := fun i => Real.exp_pos _
    have ha_inv : ∀ i, (a i)⁻¹ = Real.exp (-U i / p.kBT) := by
      intro i; dsimp only [a]; rw [← Real.exp_neg, neg_div]
    have hcs := discrete_reciprocal_cauchy_schwarz w a hw_sum ha_pos
    have hdouble_pos : 0 < ∑ i : Fin n, ∑ j : Fin n,
        w i * w j * (a i - a j) ^ 2 / (a i * a j) := by
      have houter_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ ∑ j : Fin n, w i * w j * (a i - a j) ^ 2 / (a i * a j) := by
        intro i _
        exact Finset.sum_nonneg (fun j _ => by
          have := hw_pos i; have := hw_pos j; have := ha_pos i; have := ha_pos j
          positivity)
      refine Finset.sum_pos' houter_nn ⟨i0, Finset.mem_univ i0, ?_⟩
      refine Finset.sum_pos' (fun j _ => by
          have := hw_pos i0; have := hw_pos j; have := ha_pos i0; have := ha_pos j
          positivity) ⟨j0, Finset.mem_univ j0, ?_⟩
      have hne : a i0 ≠ a j0 := by
        intro heq
        have harg := Real.exp_injective heq
        have : U i0 = U j0 := by
          have := congr_arg (· * p.kBT) harg
          field_simp [hkBT.ne'] at this
          linarith
        exact hU_nonconst this
      have hsq : 0 < (a i0 - a j0) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      have := hw_pos i0; have := hw_pos j0; have := ha_pos i0; have := ha_pos j0
      positivity
    have hprod_gt1 : 1 < (∑ i : Fin n, w i * Real.exp (U i / p.kBT)) *
        (∑ j : Fin n, w j * Real.exp (-U j / p.kBT)) := by
      have : 1 < (∑ i : Fin n, w i * a i) * (∑ j : Fin n, w j * (a j)⁻¹) := by linarith
      simpa only [a, ha_inv] using this
    have hlog_pos : 0 < Real.log ((∑ i : Fin n, w i * Real.exp (U i / p.kBT)) *
        (∑ j : Fin n, w j * Real.exp (-U j / p.kBT))) := Real.log_pos hprod_gt1
    rw [Real.log_mul hZp_pos.ne' hZ_pos.ne'] at hlog_pos
    nlinarith
  -- Erratum 2: Eq. (5) missing '=' sign
  have heq5_eq : dG_restr_gas_eq5_printed p z V_site J_site =
      2 * dG_restr_gas_analytical p J_site := by
    unfold dG_restr_gas_eq5_printed dG_restr_gas_exact dG_restr_gas_eq5_expanded
      dG_restr_gas_analytical
    rw [hratio1, hratio2,
      Real.log_mul (mul_pos (div_pos p.hV p.hV0) (div_pos hJs hVs)).ne' (div_pos hVs p.hV).ne',
      Real.log_mul (div_pos p.hV p.hV0).ne' (div_pos hJs hVs).ne',
      Real.log_div p.hV.ne' p.hV0.ne',
      Real.log_div hJs.ne' hVs.ne',
      Real.log_div hVs.ne' p.hV.ne',
      Real.log_div hJs.ne' p.hV0.ne']
    ring
  have heq5_ne : dG_restr_gas_eq5_printed p z V_site J_site ≠
      dG_restr_gas_analytical p J_site := by
    rw [heq5_eq]
    intro heq
    have hzero : dG_restr_gas_analytical p J_site = 0 := by linarith
    unfold dG_restr_gas_analytical at hzero
    have hlog0 : Real.log (J_site / p.V0) = 0 := by
      rcases mul_eq_zero.mp hzero with h1 | h2
      · linarith
      · exact h2
    have hdiv1 : J_site / p.V0 = 1 := by
      have := congr_arg Real.exp hlog0
      rwa [Real.exp_log (div_pos hJs p.hV0), Real.exp_zero] at this
    exact hJs_ne ((div_eq_one_iff_eq p.hV0.ne').mp hdiv1)
  -- Erratum 3: Eq. (10.2.6) positive Boltzmann exponent
  have hboltz_eq : eq10_2_6_boltzmannRatio p.kBT H = Real.exp (2 * H / p.kBT) := by
    unfold eq10_2_6_boltzmannRatio
    rw [← Real.exp_sub]
    congr 1
    ring
  have hboltz_gt : 1 < eq10_2_6_boltzmannRatio p.kBT H := by
    rw [hboltz_eq, Real.one_lt_exp_iff]
    positivity
  -- Erratum 4: Missing 1/2 in inline Gaussian M138
  have hnohalf : gauss1DPrintedNoHalf p.kBT k x0 = Real.sqrt (Real.pi * p.kBT / k) := by
    unfold gauss1DPrintedNoHalf
    rw [gauss_1d_shifted_aux]
    congr 1
    field_simp [hkBT.ne', hk.ne']
  have hgauss_ratio : gauss1DIntegral p.kBT k x0 / gauss1DPrintedNoHalf p.kBT k x0 = Real.sqrt 2 := by
    unfold gauss1DIntegral
    rw [gauss_1d_shifted_aux, hnohalf]
    have h1 : Real.pi / (k / (2 * p.kBT)) = 2 * (Real.pi * p.kBT / k) := by
      field_simp [hkBT.ne', hk.ne']
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : Real.sqrt (Real.pi * p.kBT / k) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq]
  have h5dof_bias : -p.kBT * Real.log ((1 / Real.sqrt 2) ^ 5) =
      (5 / 2 : ℝ) * p.kBT * Real.log 2 := by
    rw [Real.log_pow, one_div, Real.log_inv, Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring
  have h5dof_pos : 0 < (5 / 2 : ℝ) * p.kBT * Real.log 2 := by
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  -- Erratum 5: Angular force-constant dimensional exponent M143
  have hdim1 : harmonicAnglePotentialDim a_k = ⟨1, 0, 0⟩ ↔ a_k = -2 := by
    unfold harmonicAnglePotentialDim
    constructor
    · intro h
      have h3 := congr_arg DimExp.angle h
      dsimp only at h3
      linarith
    · intro h; subst h; norm_num
  have hdim2 : eq11LogArgDim a_k = ⟨0, 0, 0⟩ ↔ a_k = -2 := by
    unfold eq11LogArgDim
    constructor
    · intro h
      have h3 := congr_arg DimExp.angle h
      dsimp only at h3
      linarith
    · intro h; subst h; norm_num
  have hdim3 : harmonicAnglePotentialDim (-1) = ⟨1, 0, 1⟩ := by
    unfold harmonicAnglePotentialDim; norm_num
  have hdim4 : eq11LogArgDim (-1) = ⟨0, 0, -(5 / 2)⟩ := by
    unfold eq11LogArgDim; norm_num
  exact ⟨⟨hzw_eq, hzw_nonneg, hzw_strict⟩, ⟨heq5_eq, heq5_ne⟩, ⟨hboltz_eq, hboltz_gt⟩,
    ⟨hnohalf, hgauss_ratio, h5dof_bias, h5dof_pos⟩, ⟨hdim1, hdim2, hdim3, hdim4⟩⟩

/-! ### Suite 7: HIV-1 Integrase ALLINI Tables 1–3 Audit & Published Erratum 6 -/

/-- **Theorem 7 (HIV-1 Integrase ALLINI Tables 1–3 Closure, Electrostatic Compensation,
    Nonpolar Dominance, Affinity Rank-Order Audit & Published Erratum 6 — Eq. 17 & Tables 1–3)**:
    1. **Table 2 (PMF) exact component sums**: KF134 (`-7.0`), KF116 (`-7.56`, within `0.04` of
       reported `-7.6`), BI-224436 (`-13.65`, within `0.05` of reported `-13.7`).
    2. **Table 3 (DDM) exact closure under repaired Row 1 (`-Delta G_{decoupl-Coulomb}^{bound}`)**:
       KF134 (`-9.8` exact), KF116 (`-8.37`, within `0.03` of `-8.4`), BI-224436 (`-12.5` exact).
    3. **Published Erratum 6 (`FD36`/`M155` & `T3`/`M200`)**: taking Table 3 Row 1 literally as
       `+Delta G_{decoupl-Coulomb}^{bulk}` inflates `Delta G°_bind` by `211.46`, `359.30`, and
       `183.10 kcal/mol` for KF134, KF116, and BI-224436 respectively (`> 183 kcal/mol` error!).
    4. **Charged-ligand electrostatic desolvation cancellation & nonpolar LJ dominance**:
       `|DeltaDelta G_Coul| / Delta G_{decoupl-Coul}^{bulk} < 17/1000` (`> 98.3%` cancellation)
       and `|DeltaDelta G_LJ| > 8 * |DeltaDelta G_Coul|` for all three charged ALLINI ligands.
    5. **Table 1 affinity rank-order & unsigned-error audit**:
       PMF preserves strict experimental ordering (`BI-224436 < KF116 < KF134`) with unsigned
       errors `1.5, 2.3, 3.4 kcal/mol`, whereas DDM inverts KF134 vs. KF116 (`-9.8 < -8.4` despite
       `-9.9 < -5.5`) with exact Table 1 unsigned errors `4.3, 1.5, 2.2 kcal/mol` (exposing the
       minor `1.5` vs. printed `1.6 kcal/mol` rounding slip on KF116 in the Abstract/Results). -/
theorem solution_hiv1_integrase_tables_audit_and_erratum6 :
    (witnessTable2KF134.total = -(7 : ℝ) ∧
     witnessTable2KF116.total = -(756 / 100 : ℝ) ∧
     witnessTable2BI224436.total = -(1365 / 100 : ℝ)) ∧
    (witnessTable3KF134.totalRepaired = -(98 / 10 : ℝ) ∧
     witnessTable3KF116.totalRepaired = -(837 / 100 : ℝ) ∧
     witnessTable3BI224436.totalRepaired = -(125 / 10 : ℝ)) ∧
    (witnessTable3KF134.totalLiteralRow1Mislabel - witnessTable3KF134.totalRepaired = 21146 / 100 ∧
     witnessTable3KF116.totalLiteralRow1Mislabel - witnessTable3KF116.totalRepaired = 3593 / 10 ∧
     witnessTable3BI224436.totalLiteralRow1Mislabel - witnessTable3BI224436.totalRepaired = 1831 / 10) ∧
    (|witnessTable3KF134.ddG_coul| / witnessTable3KF134.dG_coul_bulk < 17 / 1000 ∧
     |witnessTable3KF116.ddG_coul| / witnessTable3KF116.dG_coul_bulk < 17 / 1000 ∧
     |witnessTable3BI224436.ddG_coul| / witnessTable3BI224436.dG_coul_bulk < 17 / 1000 ∧
     8 * |witnessTable3KF134.ddG_coul| < |witnessTable3KF134.ddG_lj| ∧
     8 * |witnessTable3KF116.ddG_coul| < |witnessTable3KF116.ddG_lj| ∧
     8 * |witnessTable3BI224436.ddG_coul| < |witnessTable3BI224436.ddG_lj|) ∧
    ((expBI224436 < expKF116 ∧ expKF116 < expKF134) ∧
     (witnessTable2BI224436.dG_bind_reported < witnessTable2KF116.dG_bind_reported ∧
      witnessTable2KF116.dG_bind_reported < witnessTable2KF134.dG_bind_reported) ∧
     (witnessTable3KF134.dG_bind_reported < witnessTable3KF116.dG_bind_reported) ∧
     (|witnessTable2KF134.dG_bind_reported - expKF134| = 15 / 10 ∧
      |witnessTable2KF116.dG_bind_reported - expKF116| = 23 / 10 ∧
      |witnessTable2BI224436.dG_bind_reported - expBI224436| = 34 / 10 ∧
      |witnessTable3KF134.dG_bind_reported - expKF134| = 43 / 10 ∧
      |witnessTable3KF116.dG_bind_reported - expKF116| = 15 / 10 ∧
      |witnessTable3BI224436.dG_bind_reported - expBI224436| = 22 / 10)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩ <;>
  · simp only [Table2Ligand.total, Table3Ligand.totalRepaired, Table3Ligand.totalLiteralRow1Mislabel,
      dG_bind_DDM_eq17_repaired, Table3Ligand.ddG_coul, Table3Ligand.ddG_lj,
      witnessTable2KF134, witnessTable2KF116, witnessTable2BI224436,
      witnessTable3KF134, witnessTable3KF116, witnessTable3BI224436,
      expKF134, expKF116, expBI224436]
    norm_num

end

end BioProblems.AlchemicalPhysicalBindingFreeEnergy
