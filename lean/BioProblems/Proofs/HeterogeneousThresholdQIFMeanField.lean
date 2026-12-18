import BioProblems.Statements.HeterogeneousThresholdQIFMeanField
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Formal Proofs for Macroscopic Dynamics of Neural Networks with Heterogeneous Spiking Thresholds

Machine-verified Lean 4.33.1 + Mathlib proofs for Gast, Solla & Kennedy (2022),
*arXiv:2209.03501* (*Phys. Rev. E* 107, 024306):
1. `solution_lorentzian_ansatz_continuity_and_residue_ode`: exact quadratic expansion,
   Lorentzian continuity-equation closure, asymptotic flux law `r = k x / (pi C)`, and
   upper-half-plane residue derivation of Eqs. (`eq:r_dot`, `eq:v_dot`).
2. `solution_steady_state_manifold_and_boundary_noninvariance`: exact firing-rate
   parameterization of the 4D equilibrium manifold, zero-rate characterization (`I = 0`),
   hyperpolarized non-invariance of `{r >= 0}`, and homogeneous rheobase f-I law.
3. `solution_jacobian_spectrum_and_fold_bifurcation_identity`: exact 2x2 fast `(r, v)`
   damped-focus spectrum, strict negative 4D divergence along all equilibria, and the exact
   4D fold-bifurcation determinant identity `det(J_4) = ((2 pi C k r + Dv k^2) / (pi C^3 tau_s tau_u)) * dI_eq/dr`.
4. `solution_table1_bistability_and_two_folds`: rigorous proof of 3 coexisting equilibria
   for all `I in [27, 40]` pA, an unstable middle-branch equilibrium (`det(J_4) < 0`), and
   at least 2 distinct fold bifurcations (`det(J_4) = 0`) on Table I (`tab:rs`) parameters.
5. `solution_single_neuron_ode_rate_and_Istar_equivalence`: exact adiabatic ODE solution
   (with `t - t_0` fix + counterexample for printed `eq:vi_sol`), exact firing-rate matching
   `r_infty(I*) = r_i(I) > r_infty(I)`, and unconditional strict monotonicity `dI*/dI > 0`.
6. `solution_erratum_Istar_continuity_dichotomy_and_jump_counterexample`: complete continuity
   dichotomy for Eq. (`eq:I_corr`) as `mu -> 0+` (`v_0 <= alpha/(2k) <= v_p` iff continuous)
   and exact strictly positive jump counterexample `7000 pi^2 / 361 > 190` pA on Table I
   with `v_0 = -45, v_p = 50`.
7. `solution_erratum_eq_v_dot_c_missing_k`: counterexample (`+720` pA error destroying rest
   on Table I) and corrected theorem for the missing factor `k` in Eq. (`eq:v_dot_c`).
8. `solution_erratum_truncated_lorentzian_phi_and_tail_mass`: empty-support counterexample
   for `phi = v_r < 0` (line 559) and exact FTC normalization & tail-mass monotonicity for
   `phi = vth_bar - v_r > 0`.
-/

namespace BioProblems.HeterogeneousThresholdQIFMeanField

open Filter Topology

/-- Helper: strict positivity of the steady-state denominator `Dv * k^2 / (pi * C) + 2 * k * r`
    for all `r >= 0`. -/
private lemma eqDenom_pos (P : IKMeanFieldParams) {r : ℝ} (hr : 0 ≤ r) :
    0 < P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 < P.Dv * P.k ^ 2 / (Real.pi * P.C) :=
    div_pos (mul_pos P.hDv (sq_pos_of_pos P.hk)) (mul_pos hpi P.hC)
  have h2 : 0 ≤ 2 * P.k * r := by nlinarith [P.hk, hr]
  linarith

/-- Helper: strict positivity of the cleared denominator `Dv * k + 2 * pi * C * r` for `r >= 0`. -/
private lemma eqDenomCleared_pos (P : IKMeanFieldParams) {r : ℝ} (hr : 0 ≤ r) :
    0 < P.Dv * P.k + 2 * Real.pi * P.C * r := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 < P.Dv * P.k := mul_pos P.hDv P.hk
  have h2 : 0 ≤ 2 * Real.pi * P.C * r := by have := P.hC; positivity
  linarith

/-- Helper: exact 4x4 determinant formula for the sparsity pattern of `mfJac4`. -/
private lemma det_mfJac4_formula (a00 a01 a03 a10 a11 a12 a13 a20 a21 a22 a30 a33 : ℝ) :
    (!![a00, a01, 0, a03;
        a10, a11, a12, a13;
        a20, a21, a22, 0;
        a30, 0, 0, a33] : Matrix (Fin 4) (Fin 4) ℝ).det =
      a00 * a11 * a22 * a33 - a00 * a12 * a21 * a33 - a01 * a10 * a22 * a33 +
      a01 * a12 * a20 * a33 + a01 * a13 * a22 * a30 - a03 * a11 * a22 * a30 +
      a03 * a12 * a21 * a30 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

/-- Helper: `HasDerivAt` of `eqV P` at any `r >= 0`, directly linked to `mfRdot` partials. -/
private lemma hasDerivAt_eqV (P : IKMeanFieldParams) {r : ℝ} (hr : 0 ≤ r) :
    ∃ v' : ℝ, HasDerivAt (eqV P) v' r ∧
      (P.k * (2 * eqV P r - P.vr - P.vth_bar) - P.g * eqS P r) / P.C +
        (P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r) / P.C * v' +
        (-P.g * r / P.C) * (P.tau_s * P.J) = 0 := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hCne : P.C ≠ 0 := ne_of_gt P.hC
  have hkne : P.k ≠ 0 := ne_of_gt P.hk
  have hDne : P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r ≠ 0 := ne_of_gt (eqDenom_pos P hr)
  set D2 : ℝ := P.Dv * P.k + 2 * Real.pi * P.C * r
  have hD2ne : D2 ≠ 0 := ne_of_gt (eqDenomCleared_pos P hr)
  set num : ℝ → ℝ := fun x => x * (P.k * (P.vth_bar - P.vr) + P.g * P.tau_s * P.J * x)
  set den : ℝ → ℝ := fun x => P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * x
  have hnum : HasDerivAt num (P.k * (P.vth_bar - P.vr) + 2 * P.g * P.tau_s * P.J * r) r := by
    have hlin : HasDerivAt (fun x : ℝ => P.k * (P.vth_bar - P.vr) + P.g * P.tau_s * P.J * x)
        (0 + P.g * P.tau_s * P.J * 1) r :=
      (hasDerivAt_const r _).fun_add ((hasDerivAt_id r).const_mul (P.g * P.tau_s * P.J))
    exact ((hasDerivAt_id r).fun_mul hlin).congr_deriv (by simp only [id_eq]; ring)
  have hden : HasDerivAt den (2 * P.k) r := by
    have h1 := (hasDerivAt_const r (P.Dv * P.k ^ 2 / (Real.pi * P.C))).fun_add
      ((hasDerivAt_id r).const_mul (2 * P.k))
    exact h1.congr_deriv (by ring)
  have hq := hnum.fun_div hden hDne
  have hV : HasDerivAt (eqV P)
      (((P.k * (P.vth_bar - P.vr) + 2 * P.g * P.tau_s * P.J * r) * den r -
        num r * (2 * P.k)) / (den r) ^ 2) r :=
    ((hasDerivAt_const r P.vr).fun_add hq).congr_deriv (by ring)
  refine ⟨_, hV, ?_⟩
  simp only [eqV, eqS, num, den]
  have hD_rew : P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r =
      P.k * D2 / (Real.pi * P.C) := by
    simp only [D2]
    field_simp [hpi, hCne]
  rw [hD_rew]
  field_simp [hpi, hCne, hkne, hD2ne]
  simp only [D2]
  ring

/-- Helper: `HasDerivAt` of `eqI P` at any `r >= 0`, directly linked to `mfJac4` rows. -/
private lemma hasDerivAt_eqI_system (P : IKMeanFieldParams) {r : ℝ} (hr : 0 ≤ r) :
    ∃ v' u' I' : ℝ,
      HasDerivAt (eqV P) v' r ∧
      HasDerivAt (eqU P) u' r ∧
      HasDerivAt (eqI P) I' r ∧
      (P.k * (2 * eqV P r - P.vr - P.vth_bar) - P.g * eqS P r) / P.C +
        (P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r) / P.C * v' +
        (-P.g * r / P.C) * (P.tau_s * P.J) = 0 ∧
      (-Real.pi * P.C * (P.Dv + 2 * Real.pi * P.C / P.k * r)) / P.C +
        (P.k * (2 * eqV P r - P.vr - P.vth_bar) - P.g * eqS P r) / P.C * v' +
        (-1 / P.C) * u' +
        (P.g * (P.E - eqV P r) / P.C) * (P.tau_s * P.J) +
        (1 / P.C) * I' = 0 ∧
      P.kappa + (P.b / P.tau_u) * v' + (-1 / P.tau_u) * u' = 0 := by
  obtain ⟨v', hV, hrow0⟩ := hasDerivAt_eqV P hr
  have hS : HasDerivAt (eqS P) (P.tau_s * P.J) r :=
    ((hasDerivAt_id r).const_mul (P.tau_s * P.J)).congr_deriv (by ring)
  have hU : HasDerivAt (eqU P) (P.b * v' + P.tau_u * P.kappa) r := by
    have h1 : HasDerivAt (fun x => P.b * (eqV P x - P.vr)) (P.b * v') r :=
      (hV.sub_const P.vr).const_mul P.b
    have h2 : HasDerivAt (fun x : ℝ => P.tau_u * P.kappa * x) (P.tau_u * P.kappa) r :=
      ((hasDerivAt_id r).const_mul (P.tau_u * P.kappa)).congr_deriv (by ring)
    exact h1.fun_add h2
  have hterm1 : HasDerivAt (fun x => P.k * eqV P x * (eqV P x - P.vr - P.vth_bar))
      (P.k * (2 * eqV P r - P.vr - P.vth_bar) * v') r :=
    ((hV.const_mul P.k).fun_mul ((hV.sub_const P.vr).sub_const P.vth_bar)).congr_deriv (by ring)
  have hterm2 : HasDerivAt (fun x => Real.pi * P.C * x * (P.Dv + Real.pi * P.C / P.k * x))
      (Real.pi * P.C * (P.Dv + 2 * Real.pi * P.C / P.k * r)) r := by
    have h1 : HasDerivAt (fun x : ℝ => Real.pi * P.C * x) (Real.pi * P.C) r :=
      ((hasDerivAt_id r).const_mul (Real.pi * P.C)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => P.Dv + Real.pi * P.C / P.k * x) (Real.pi * P.C / P.k) r :=
      ((hasDerivAt_const r P.Dv).fun_add
        ((hasDerivAt_id r).const_mul (Real.pi * P.C / P.k))).congr_deriv (by ring)
    exact (h1.fun_mul h2).congr_deriv (by ring)
  have hterm3 : HasDerivAt (fun x => P.g * eqS P x * (P.E - eqV P x))
      (P.g * (P.tau_s * P.J) * (P.E - eqV P r) - P.g * eqS P r * v') r :=
    ((hS.const_mul P.g).fun_mul ((hasDerivAt_const r P.E).fun_sub hV)).congr_deriv (by ring)
  have hinner := (((hterm1.fun_sub hterm2).add_const (P.k * P.vr * P.vth_bar)).fun_sub hU).fun_add hterm3
  have hI : HasDerivAt (eqI P)
      (-(P.k * (2 * eqV P r - P.vr - P.vth_bar) * v' -
        Real.pi * P.C * (P.Dv + 2 * Real.pi * P.C / P.k * r) -
        (P.b * v' + P.tau_u * P.kappa) +
        (P.g * (P.tau_s * P.J) * (P.E - eqV P r) - P.g * eqS P r * v'))) r :=
    hinner.fun_neg.congr_deriv (by ring)
  refine ⟨v', P.b * v' + P.tau_u * P.kappa, _, hV, hU, hI, hrow0, ?_, ?_⟩
  · have hCne : P.C ≠ 0 := ne_of_gt P.hC
    field_simp [hCne]
    ring
  · have htu : P.tau_u ≠ 0 := ne_of_gt P.htau_u
    field_simp [htu]
    ring

/-- Solution 1 (Eqs. `eq:vecfield_v`, `eq:rho_lorentzian`, `eq:rx`, `eq:z`, `eq:r_dot`, `eq:v_dot`):
    Complete verification of the Lorentzian ansatz mean-field derivation:
    (1) `singleNeuronPoly = k v^2 - alpha v + beta`;
    (2) Exact Lorentzian continuity equation closure: with `C * xdot = Re(complexZRhs)` and
        `C * ydot = Im(complexZRhs)`, the PDE residual `drho/dx * (C*xdot) + drho/dy * (C*ydot)
        + d/dv(C*Gv*rho)` vanishes identically for all `v` and `x > 0`;
    (3) Asymptotic firing-rate flux law (Eq. `eq:rx`):
        `lim_{v -> +infty} (G^v(v) * rho(v)) = k * x / (pi * C)`;
    (4) Upper-half-plane complex residue evaluation at `v_theta = vth_bar + i * Dv` with
        `z = (pi * C / k) * r + i * v` yields Eqs. (`eq:r_dot`) and (`eq:v_dot`) identically. -/
theorem solution_lorentzian_ansatz_continuity_and_residue_ode
    (P : IKMeanFieldParams) (vth u I s x y v r : ℝ) (hx : 0 < x) :
    singleNeuronPoly P.k P.vr vth u I P.g s P.E v =
      P.k * v ^ 2 - alphaCoeff P.k P.vr vth P.g s * v +
        betaCoeff P.k P.vr vth u I P.g s P.E ∧
    (let z0 : ℂ := ⟨x, y⟩
     let Cxdot : ℝ := (complexZRhs P.k P.vr u I P.g s P.E (vth : ℂ) z0).re
     let Cydot : ℝ := (complexZRhs P.k P.vr u I P.g s P.E (vth : ℂ) z0).im
     ∃ drho_dx drho_dy dflux_dv : ℝ,
       HasDerivAt (fun x' => lorentzianPDF x' y v) drho_dx x ∧
       HasDerivAt (fun y' => lorentzianPDF x y' v) drho_dy y ∧
       HasDerivAt (fun v' => singleNeuronPoly P.k P.vr vth u I P.g s P.E v' *
         lorentzianPDF x y v') dflux_dv v ∧
       drho_dx * Cxdot + drho_dy * Cydot + dflux_dv = 0) ∧
    Filter.Tendsto
      (fun v' => (singleNeuronPoly P.k P.vr vth u I P.g s P.E v' / P.C) * lorentzianPDF x y v')
      Filter.atTop (nhds (P.k * x / (Real.pi * P.C))) ∧
    (let vthPole : ℂ := ⟨P.vth_bar, P.Dv⟩
     let zMF : ℂ := ⟨Real.pi * P.C / P.k * r, v⟩
     let rhs : ℂ := complexZRhs P.k P.vr u I P.g s P.E vthPole zMF
     (P.k / (Real.pi * P.C)) * rhs.re = P.C * mfRdot P r v s ∧
     rhs.im = P.C * mfVdot P I r v u s) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hC : P.C ≠ 0 := ne_of_gt P.hC
  have hk : P.k ≠ 0 := ne_of_gt P.hk
  have hquad : ∀ v' : ℝ, singleNeuronPoly P.k P.vr vth u I P.g s P.E v' =
      P.k * v' ^ 2 - alphaCoeff P.k P.vr vth P.g s * v' +
        betaCoeff P.k P.vr vth u I P.g s P.E := by
    intro v'
    simp only [singleNeuronPoly, alphaCoeff, betaCoeff]
    ring
  refine ⟨hquad v, ?_, ?_, ?_⟩
  · -- Part (2): Exact Lorentzian continuity equation closure
    dsimp only
    set D : ℝ := (v - y) ^ 2 + x ^ 2
    have hDpos : 0 < D := by nlinarith [sq_nonneg (v - y), sq_pos_of_pos hx]
    have hDne : D ≠ 0 := ne_of_gt hDpos
    have hpiD : Real.pi * D ≠ 0 := mul_ne_zero hpi hDne
    have hdx : HasDerivAt (fun x' => lorentzianPDF x' y v)
        (((v - y) ^ 2 - x ^ 2) / (Real.pi * D ^ 2)) x := by
      have hden : HasDerivAt (fun x' : ℝ => Real.pi * ((v - y) ^ 2 + x' ^ 2))
          (Real.pi * (2 * x)) x := by
        have hsq : HasDerivAt (fun x' : ℝ => x' ^ 2) (2 * x) x :=
          (hasDerivAt_pow 2 x).congr_deriv (by ring)
        exact (((hasDerivAt_const x ((v - y) ^ 2)).fun_add hsq).const_mul Real.pi).congr_deriv (by ring)
      exact ((hasDerivAt_id x).fun_div hden hpiD).congr_deriv (by
        simp only [id_eq, D]; field_simp [hpi, hDne]; ring)
    have hdy : HasDerivAt (fun y' => lorentzianPDF x y' v)
        (2 * x * (v - y) / (Real.pi * D ^ 2)) y := by
      have hden : HasDerivAt (fun y' : ℝ => Real.pi * ((v - y') ^ 2 + x ^ 2))
          (Real.pi * (-2 * (v - y))) y := by
        have hsub : HasDerivAt (fun y' : ℝ => v - y') (-1) y :=
          ((hasDerivAt_const y v).fun_sub (hasDerivAt_id y)).congr_deriv (by ring)
        have hsq : HasDerivAt (fun y' : ℝ => (v - y') ^ 2) (2 * (v - y) * (-1)) y :=
          (hsub.fun_pow 2).congr_deriv (by ring)
        have hsum : HasDerivAt (fun y' : ℝ => (v - y') ^ 2 + x ^ 2) (-2 * (v - y)) y :=
          (hsq.add_const (x ^ 2)).congr_deriv (by ring)
        exact hsum.const_mul Real.pi
      exact ((hasDerivAt_const y x).fun_div hden hpiD).congr_deriv (by
        simp only [D]; field_simp [hpi, hDne]; ring)
    have hdv_rho : HasDerivAt (fun v' => lorentzianPDF x y v')
        (-2 * x * (v - y) / (Real.pi * D ^ 2)) v := by
      have hden : HasDerivAt (fun v' : ℝ => Real.pi * ((v' - y) ^ 2 + x ^ 2))
          (Real.pi * (2 * (v - y))) v := by
        have hsub : HasDerivAt (fun v' : ℝ => v' - y) 1 v :=
          (hasDerivAt_id v).sub_const y
        have hsq : HasDerivAt (fun v' : ℝ => (v' - y) ^ 2) (2 * (v - y)) v :=
          (hsub.fun_pow 2).congr_deriv (by ring)
        exact (hsq.add_const (x ^ 2)).const_mul Real.pi
      exact ((hasDerivAt_const v x).fun_div hden hpiD).congr_deriv (by
        simp only [D]; field_simp [hpi, hDne]; ring)
    have hdv_poly : HasDerivAt (fun v' => singleNeuronPoly P.k P.vr vth u I P.g s P.E v')
        (2 * P.k * v - alphaCoeff P.k P.vr vth P.g s) v := by
      have hfn : (fun v' => singleNeuronPoly P.k P.vr vth u I P.g s P.E v') =
          (fun v' => P.k * v' ^ 2 - alphaCoeff P.k P.vr vth P.g s * v' +
            betaCoeff P.k P.vr vth u I P.g s P.E) := funext hquad
      rw [hfn]
      have h1 : HasDerivAt (fun v' : ℝ => P.k * v' ^ 2) (2 * P.k * v) v :=
        ((hasDerivAt_pow 2 v).const_mul P.k).congr_deriv (by ring)
      have h2 : HasDerivAt (fun v' : ℝ => alphaCoeff P.k P.vr vth P.g s * v')
          (alphaCoeff P.k P.vr vth P.g s) v :=
        ((hasDerivAt_id v).const_mul (alphaCoeff P.k P.vr vth P.g s)).congr_deriv (by ring)
      exact (h1.fun_sub h2).add_const _
    have hdv_flux := hdv_poly.fun_mul hdv_rho
    refine ⟨_, _, _, hdx, hdy, hdv_flux, ?_⟩
    have hre : (complexZRhs P.k P.vr u I P.g s P.E (vth : ℂ) ⟨x, y⟩).re =
        2 * P.k * x * y - alphaCoeff P.k P.vr vth P.g s * x := by
      simp [complexZRhs, complexAlpha, complexBeta, alphaCoeff, sq]
      ring
    have him : (complexZRhs P.k P.vr u I P.g s P.E (vth : ℂ) ⟨x, y⟩).im =
        P.k * (y ^ 2 - x ^ 2) - alphaCoeff P.k P.vr vth P.g s * y +
          betaCoeff P.k P.vr vth u I P.g s P.E := by
      simp [complexZRhs, complexAlpha, complexBeta, alphaCoeff, betaCoeff, sq]
      ring
    rw [hre, him, hquad v]
    simp only [lorentzianPDF, D]
    field_simp [hpi, hDne]
    ring
  · -- Part (3): Asymptotic probability flux limit (Eq. `eq:rx`)
    set al := alphaCoeff P.k P.vr vth P.g s
    set be := betaCoeff P.k P.vr vth u I P.g s P.E
    have hinv : Tendsto (fun v' : ℝ => v'⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hnum : Tendsto (fun v' : ℝ => (P.k - al * v'⁻¹ + be * (v'⁻¹) ^ 2) * x) atTop
        (nhds (P.k * x)) := by
      have h1 : Tendsto (fun v' : ℝ => P.k - al * v'⁻¹ + be * (v'⁻¹) ^ 2) atTop
          (nhds (P.k - al * 0 + be * 0 ^ 2)) :=
        ((tendsto_const_nhds.sub (hinv.const_mul al)).add ((hinv.pow 2).const_mul be))
      simpa using h1.mul_const x
    have hden : Tendsto (fun v' : ℝ => Real.pi * P.C * ((1 - y * v'⁻¹) ^ 2 + (x * v'⁻¹) ^ 2))
        atTop (nhds (Real.pi * P.C)) := by
      have h1 : Tendsto (fun v' : ℝ => (1 - y * v'⁻¹) ^ 2 + (x * v'⁻¹) ^ 2) atTop
          (nhds ((1 - y * 0) ^ 2 + (x * 0) ^ 2)) :=
        ((tendsto_const_nhds.sub (hinv.const_mul y)).pow 2).add ((hinv.const_mul x).pow 2)
      simpa using h1.const_mul (Real.pi * P.C)
    have hdiv : Tendsto (fun v' : ℝ =>
        ((P.k - al * v'⁻¹ + be * (v'⁻¹) ^ 2) * x) /
          (Real.pi * P.C * ((1 - y * v'⁻¹) ^ 2 + (x * v'⁻¹) ^ 2)))
        atTop (nhds (P.k * x / (Real.pi * P.C))) := hnum.div hden (mul_ne_zero hpi hC)
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with v' hv'
    have hvne : v' ≠ 0 := ne_of_gt hv'
    rw [hquad v']
    simp only [lorentzianPDF, al, be]
    have hDne : (v' - y) ^ 2 + x ^ 2 ≠ 0 := by nlinarith [sq_nonneg (v' - y), sq_pos_of_pos hx]
    have hD2ne : (1 - y * v'⁻¹) ^ 2 + (x * v'⁻¹) ^ 2 ≠ 0 := by
      nlinarith [sq_nonneg (1 - y * v'⁻¹), sq_pos_of_pos (mul_pos hx (inv_pos.mpr hv'))]
    field_simp [hpi, hC, hvne, hDne, hD2ne]
  · -- Part (4): Upper-half-plane complex residue evaluation at v_theta = vth_bar + i * Dv
    dsimp only
    constructor
    · simp only [complexZRhs, complexAlpha, complexBeta, mfRdot, sq,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hpi, hC, hk]
      ring
    · simp only [complexZRhs, complexAlpha, complexBeta, mfVdot, sq,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      field_simp [hpi, hC, hk]
      ring

/-- Solution 2 (Eqs. `eq:r_dot`--`eq:s_dot`):
    Exact steady-state manifold characterization, zero-rate uniqueness, boundary non-invariance
    of `{r >= 0}`, and exact homogeneous (`Dv = 0, b = 0, s = 0`) Izhikevich quadratic f-I law:
    (1) For all `r >= 0`, `(r, eqV P r, eqU P r, eqS P r)` solves all 4 mean-field ODEs at `I = eqI P r`,
        and `r > 0 => eqV P r > P.vr`;
    (2) Zero-firing-rate equilibrium exists iff `I = 0`, uniquely at `(0, P.vr, 0, 0)`;
    (3) Whenever `v < P.vr`, `mfRdot P 0 v s < 0` (the nonnegative firing-rate half-space is NOT
        positively invariant under hyperpolarization when `Dv > 0`);
    (4) Homogeneous spiking branch (`Dv = 0, b = 0, s = 0`): `2 v = v_r + vth_bar` gives the exact
        Izhikevich rheobase relation `I = k (vth_bar - v_r)^2 / 4 + (pi^2 C^2 / k) r^2`. -/
theorem solution_steady_state_manifold_and_boundary_noninvariance
    (P : IKMeanFieldParams) (r : ℝ) (hr : 0 ≤ r) :
    (mfRdot P r (eqV P r) (eqS P r) = 0 ∧
     mfVdot P (eqI P r) r (eqV P r) (eqU P r) (eqS P r) = 0 ∧
     mfUdot P r (eqV P r) (eqU P r) = 0 ∧
     mfSdot P r (eqS P r) = 0 ∧
     (0 < r → P.vr < eqV P r)) ∧
    (∀ I v u s : ℝ,
      (mfRdot P 0 v s = 0 ∧ mfVdot P I 0 v u s = 0 ∧
       mfUdot P 0 v u = 0 ∧ mfSdot P 0 s = 0) ↔
      (I = 0 ∧ v = P.vr ∧ u = 0 ∧ s = 0)) ∧
    (∀ v s : ℝ, v < P.vr → mfRdot P 0 v s < 0) ∧
    (∀ I0 v0 : ℝ, v0 = (P.vr + P.vth_bar) / 2 →
      (P.k * v0 * (v0 - P.vr - P.vth_bar) - Real.pi * P.C * r * (Real.pi * P.C / P.k * r) +
        P.k * P.vr * P.vth_bar + I0 = 0 ↔
       I0 = P.k * (P.vth_bar - P.vr) ^ 2 / 4 + (Real.pi ^ 2 * P.C ^ 2 / P.k) * r ^ 2)) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hC : P.C ≠ 0 := ne_of_gt P.hC
  have hk : P.k ≠ 0 := ne_of_gt P.hk
  have htu : P.tau_u ≠ 0 := ne_of_gt P.htau_u
  have hts : P.tau_s ≠ 0 := ne_of_gt P.htau_s
  have hDpos : 0 < P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r := eqDenom_pos P hr
  set D2 : ℝ := P.Dv * P.k + 2 * Real.pi * P.C * r
  have hD2ne : D2 ≠ 0 := ne_of_gt (eqDenomCleared_pos P hr)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [mfRdot, eqV, eqS]
    have hD_rew : P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r =
        P.k * D2 / (Real.pi * P.C) := by
      simp only [D2]
      field_simp [hpi, hC]
    rw [hD_rew]
    field_simp [hpi, hC, hk, hD2ne]
    simp only [D2]
    ring
  · simp only [mfVdot, eqI]
    ring
  · simp only [mfUdot, eqU]
    ring
  · simp only [mfSdot, eqS]
    ring
  · intro hrpos
    simp only [eqV]
    have hgap : 0 < P.k * (P.vth_bar - P.vr) + P.g * P.tau_s * P.J * r := by
      have h1 : 0 < P.k * (P.vth_bar - P.vr) := mul_pos P.hk (sub_pos.mpr P.hvr_lt)
      have h2 : 0 ≤ P.g * P.tau_s * P.J * r := mul_nonneg P.hgJ hr
      linarith
    have hquot : 0 < r * (P.k * (P.vth_bar - P.vr) + P.g * P.tau_s * P.J * r) /
        (P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r) :=
      div_pos (mul_pos hrpos hgap) hDpos
    linarith
  · intro I v u s
    constructor
    · rintro ⟨hr0, hv0, hu0, hs0⟩
      have hv_eq : v = P.vr := by
        simp only [mfRdot, zero_mul, add_zero] at hr0
        have hcoef : 0 < P.Dv * P.k ^ 2 / (Real.pi * P.C) / P.C :=
          div_pos (div_pos (mul_pos P.hDv (sq_pos_of_pos P.hk)) (mul_pos Real.pi_pos P.hC)) P.hC
        have hmul : (P.Dv * P.k ^ 2 / (Real.pi * P.C) / P.C) * (v - P.vr) = 0 := by
          have : P.Dv * P.k ^ 2 / (Real.pi * P.C) * (v - P.vr) / P.C =
              P.Dv * P.k ^ 2 / (Real.pi * P.C) / P.C * (v - P.vr) := by ring
          linarith
        rcases mul_eq_zero.mp hmul with hbad | hsub
        · exact absurd hbad (ne_of_gt hcoef)
        · linarith
      have hs_eq : s = 0 := by
        simp only [mfSdot, mul_zero, add_zero] at hs0
        have : -s = 0 := (div_eq_zero_iff.mp hs0).resolve_right hts
        linarith
      have hu_eq : u = 0 := by
        simp only [mfUdot, hv_eq, sub_self, mul_zero, zero_sub, add_zero] at hu0
        have : -u = 0 := (div_eq_zero_iff.mp hu0).resolve_right htu
        linarith
      have hI_eq : I = 0 := by
        simp only [mfVdot, hv_eq, hu_eq, hs_eq, mul_zero, zero_mul, sub_zero, add_zero] at hv0
        have hnum : P.k * P.vr * (P.vr - P.vr - P.vth_bar) + P.k * P.vr * P.vth_bar + I = 0 := by
          have := (div_eq_zero_iff.mp hv0).resolve_right hC
          linarith
        linarith
      exact ⟨hI_eq, hv_eq, hu_eq, hs_eq⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      simp only [mfRdot, mfVdot, mfUdot, mfSdot]
      refine ⟨by ring, by ring, by ring, by ring⟩
  · intro v s hvlt
    simp only [mfRdot, zero_mul, add_zero]
    have hcoef : 0 < P.Dv * P.k ^ 2 / (Real.pi * P.C) :=
      div_pos (mul_pos P.hDv (sq_pos_of_pos P.hk)) (mul_pos Real.pi_pos P.hC)
    have hnum : P.Dv * P.k ^ 2 / (Real.pi * P.C) * (v - P.vr) < 0 :=
      mul_neg_of_pos_of_neg hcoef (sub_neg.mpr hvlt)
    exact div_neg_of_neg_of_pos hnum P.hC
  · intro I0 v0 hv0
    subst hv0
    have hrew : P.k * ((P.vr + P.vth_bar) / 2) * ((P.vr + P.vth_bar) / 2 - P.vr - P.vth_bar) -
        Real.pi * P.C * r * (Real.pi * P.C / P.k * r) + P.k * P.vr * P.vth_bar + I0 =
        I0 - (P.k * (P.vth_bar - P.vr) ^ 2 / 4 + (Real.pi ^ 2 * P.C ^ 2 / P.k) * r ^ 2) := by
      field_simp [hk]
      ring
    rw [hrew, sub_eq_zero]

/-- Solution 3 (Fast 2x2 damped-focus spectrum, negative 4D divergence, and exact 4D fold identity):
    (1) At ANY state `(r, v, s)`, the fast 2x2 `(r, v)` Jacobian block has trace `2 a`,
        determinant `a^2 + omega^2`, and discriminant `-4 omega^2 < 0` (exact complex conjugate
        eigenvalues `a ± i omega` with `omega = Dv * k / C + 2 pi r > 0`);
    (2) Along EVERY steady state `(r, eqV P r, eqU P r, eqS P r)` with `r >= 0`, the damping
        rate is strictly negative:
        `a_eq(r) = -Dv * k * (k (vth_bar - v_r) + g tau_s J r) / (C * (Dv * k + 2 pi C r)) < 0`,
        proving the uncoupled 2D subsystem is unconditionally a strictly stable focus and the
        full 4D divergence satisfies `tr(J_4) = 2 a_eq(r) - 1/tau_u - 1/tau_s < -(1/tau_u + 1/tau_s) < 0`;
    (3) Exact 4D Fold-Bifurcation Determinant Identity along the equilibrium branch `r >= 0`:
        `det(J_4) = ((2 pi C k r + Dv k^2) / (pi C^3 tau_s tau_u)) * deriv (eqI P) r`
        with strictly positive prefactor. -/
theorem solution_jacobian_spectrum_and_fold_bifurcation_identity
    (P : IKMeanFieldParams) (r v s : ℝ) (hr : 0 ≤ r) :
    (let a := (P.k * (2 * v - P.vr - P.vth_bar) - P.g * s) / P.C
     let ω := P.Dv * P.k / P.C + 2 * Real.pi * r
     Matrix.trace (fastJac2 P r v s) = 2 * a ∧
     (fastJac2 P r v s).det = a ^ 2 + ω ^ 2 ∧
     (Matrix.trace (fastJac2 P r v s)) ^ 2 - 4 * (fastJac2 P r v s).det = -4 * ω ^ 2 ∧
     0 < ω) ∧
    (let a_eq := (P.k * (2 * eqV P r - P.vr - P.vth_bar) - P.g * eqS P r) / P.C
     a_eq = -(P.Dv * P.k * (P.k * (P.vth_bar - P.vr) + P.g * P.tau_s * P.J * r)) /
       (P.C * (P.Dv * P.k + 2 * Real.pi * P.C * r)) ∧
     a_eq < 0 ∧
     Matrix.trace (mfJac4 P r (eqV P r) (eqS P r)) = 2 * a_eq - 1 / P.tau_u - 1 / P.tau_s ∧
     Matrix.trace (mfJac4 P r (eqV P r) (eqS P r)) < -(1 / P.tau_u + 1 / P.tau_s)) ∧
    (DifferentiableAt ℝ (eqI P) r ∧
     0 < (2 * Real.pi * P.C * P.k * r + P.Dv * P.k ^ 2) /
       (Real.pi * P.C ^ 3 * P.tau_s * P.tau_u) ∧
     (mfJac4 P r (eqV P r) (eqS P r)).det =
       (2 * Real.pi * P.C * P.k * r + P.Dv * P.k ^ 2) /
         (Real.pi * P.C ^ 3 * P.tau_s * P.tau_u) * deriv (eqI P) r) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hC : P.C ≠ 0 := ne_of_gt P.hC
  have hk : P.k ≠ 0 := ne_of_gt P.hk
  have htu : P.tau_u ≠ 0 := ne_of_gt P.htau_u
  have hts : P.tau_s ≠ 0 := ne_of_gt P.htau_s
  set D2 : ℝ := P.Dv * P.k + 2 * Real.pi * P.C * r
  have hD2pos : 0 < D2 := eqDenomCleared_pos P hr
  have hD2ne : D2 ≠ 0 := ne_of_gt hD2pos
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Fast 2x2 Jacobian block spectrum
    dsimp only
    have htr : Matrix.trace (fastJac2 P r v s) =
        2 * ((P.k * (2 * v - P.vr - P.vth_bar) - P.g * s) / P.C) := by
      simp [fastJac2, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      ring
    have hdet : (fastJac2 P r v s).det =
        ((P.k * (2 * v - P.vr - P.vth_bar) - P.g * s) / P.C) ^ 2 +
          (P.Dv * P.k / P.C + 2 * Real.pi * r) ^ 2 := by
      simp [fastJac2, Matrix.det_fin_two]
      field_simp [hpi, hC, hk]
      ring
    have hom : 0 < P.Dv * P.k / P.C + 2 * Real.pi * r := by
      have h1 : 0 < P.Dv * P.k / P.C := div_pos (mul_pos P.hDv P.hk) P.hC
      have h2 : 0 ≤ 2 * Real.pi * r := by positivity
      linarith
    refine ⟨htr, hdet, ?_, hom⟩
    rw [htr, hdet]
    ring
  · -- Part (2): Strict negative damping and negative 4D divergence on equilibrium manifold
    dsimp only
    have ha_eq : (P.k * (2 * eqV P r - P.vr - P.vth_bar) - P.g * eqS P r) / P.C =
        -(P.Dv * P.k * (P.k * (P.vth_bar - P.vr) + P.g * P.tau_s * P.J * r)) /
          (P.C * D2) := by
      simp only [eqV, eqS]
      have hD_rew : P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r =
          P.k * D2 / (Real.pi * P.C) := by
        simp only [D2]
        field_simp [hpi, hC]
      rw [hD_rew]
      field_simp [hpi, hC, hk, hD2ne]
      simp only [D2]
      ring
    have ha_neg : (P.k * (2 * eqV P r - P.vr - P.vth_bar) - P.g * eqS P r) / P.C < 0 := by
      rw [ha_eq]
      have hnum_pos : 0 < P.Dv * P.k * (P.k * (P.vth_bar - P.vr) + P.g * P.tau_s * P.J * r) := by
        have hgap : 0 < P.k * (P.vth_bar - P.vr) + P.g * P.tau_s * P.J * r := by
          have h1 : 0 < P.k * (P.vth_bar - P.vr) := mul_pos P.hk (sub_pos.mpr P.hvr_lt)
          have h2 : 0 ≤ P.g * P.tau_s * P.J * r := mul_nonneg P.hgJ hr
          linarith
        exact mul_pos (mul_pos P.hDv P.hk) hgap
      have hden_pos : 0 < P.C * D2 := mul_pos P.hC hD2pos
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos
    have htr4 : Matrix.trace (mfJac4 P r (eqV P r) (eqS P r)) =
        2 * ((P.k * (2 * eqV P r - P.vr - P.vth_bar) - P.g * eqS P r) / P.C) -
          1 / P.tau_u - 1 / P.tau_s := by
      simp [mfJac4, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
      ring
    refine ⟨ha_eq, ha_neg, htr4, ?_⟩
    linarith
  · -- Part (3): Exact 4D Fold-Bifurcation Determinant Identity via implicit differentiation
    obtain ⟨v', u', I', _, _, hI, hrow0, hrow1, hrow2⟩ := hasDerivAt_eqI_system P hr
    have hpref_pos : 0 < (2 * Real.pi * P.C * P.k * r + P.Dv * P.k ^ 2) /
        (Real.pi * P.C ^ 3 * P.tau_s * P.tau_u) := by
      have hnum : 0 < 2 * Real.pi * P.C * P.k * r + P.Dv * P.k ^ 2 := by
        have h1 : 0 ≤ 2 * Real.pi * P.C * P.k * r := by
          have := P.hC; have := P.hk; positivity
        have h2 : 0 < P.Dv * P.k ^ 2 := mul_pos P.hDv (sq_pos_of_pos P.hk)
        linarith
      have hden : 0 < Real.pi * P.C ^ 3 * P.tau_s * P.tau_u := by
        have := P.hC; have := P.htau_s; have := P.htau_u; positivity
      exact div_pos hnum hden
    refine ⟨hI.differentiableAt, hpref_pos, ?_⟩
    rw [hI.deriv]
    set j00 := (P.k * (2 * eqV P r - P.vr - P.vth_bar) - P.g * eqS P r) / P.C
    set j01 := (P.Dv * P.k ^ 2 / (Real.pi * P.C) + 2 * P.k * r) / P.C
    set j03 := -P.g * r / P.C
    set j10 := (-Real.pi * P.C * (P.Dv + 2 * Real.pi * P.C / P.k * r)) / P.C
    set j13 := P.g * (P.E - eqV P r) / P.C
    have hdet4 : (mfJac4 P r (eqV P r) (eqS P r)).det =
        j00 * j00 * (-1 / P.tau_u) * (-1 / P.tau_s) -
        j00 * (-1 / P.C) * (P.b / P.tau_u) * (-1 / P.tau_s) -
        j01 * j10 * (-1 / P.tau_u) * (-1 / P.tau_s) +
        j01 * (-1 / P.C) * P.kappa * (-1 / P.tau_s) +
        j01 * j13 * (-1 / P.tau_u) * P.J -
        j03 * j00 * (-1 / P.tau_u) * P.J +
        j03 * (-1 / P.C) * (P.b / P.tau_u) * P.J :=
      det_mfJac4_formula j00 j01 j03 j10 j00 (-1 / P.C) j13 P.kappa (P.b / P.tau_u)
        (-1 / P.tau_u) P.J (-1 / P.tau_s)
    have hdet_alg : (mfJac4 P r (eqV P r) (eqS P r)).det = j01 / (P.C * P.tau_u * P.tau_s) * I' := by
      have h0 : j00 + j01 * v' + j03 * (P.tau_s * P.J) = 0 := hrow0
      have h1 : j10 + j00 * v' + (-1 / P.C) * u' + j13 * (P.tau_s * P.J) + (1 / P.C) * I' = 0 := hrow1
      have h2 : P.kappa + (P.b / P.tau_u) * v' + (-1 / P.tau_u) * u' = 0 := hrow2
      rw [hdet4]
      have hlin :
          (j00 * j00 * (-1 / P.tau_u) * (-1 / P.tau_s) -
           j00 * (-1 / P.C) * (P.b / P.tau_u) * (-1 / P.tau_s) -
           j01 * j10 * (-1 / P.tau_u) * (-1 / P.tau_s) +
           j01 * (-1 / P.C) * P.kappa * (-1 / P.tau_s) +
           j01 * j13 * (-1 / P.tau_u) * P.J -
           j03 * j00 * (-1 / P.tau_u) * P.J +
           j03 * (-1 / P.C) * (P.b / P.tau_u) * P.J) -
          j01 / (P.C * P.tau_u * P.tau_s) * I' =
          ((P.C * j00 - P.b) / (P.C * P.tau_s * P.tau_u)) *
            (j00 + j01 * v' + j03 * (P.tau_s * P.J))
          - (j01 / (P.tau_s * P.tau_u)) *
            (j10 + j00 * v' + (-1 / P.C) * u' + j13 * (P.tau_s * P.J) + (1 / P.C) * I')
          + (j01 / (P.C * P.tau_s)) *
            (P.kappa + (P.b / P.tau_u) * v' + (-1 / P.tau_u) * u') := by
        field_simp [hC, htu, hts]
        ring
      rw [h0, h1, h2] at hlin
      linarith
    rw [hdet_alg]
    simp only [j01]
    field_simp [hpi, hC, htu, hts]
    ring

/-- Helper bound 1 for Table I S-curve: `40 < eqI table1RSParams (1 / 500)`. -/
private lemma table1_eqI_at_1_500_gt_40 : 40 < eqI table1RSParams (1 / 500) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  set p := Real.pi
  have hp1 : 4 * p + 7 ≠ 0 := by linarith
  have hD_rew : (1 : ℝ) * (7 / 10) ^ 2 / (p * 100) + 2 * (7 / 10) * (1 / 500) =
      7 * (4 * p + 7) / (10000 * p) := by
    field_simp [hpi_ne]
    ring
  have hrew : eqI table1RSParams (1 / 500) - 40 =
      (32000 * p ^ 4 + 224000 * p ^ 3 + 1285776 * p ^ 2 + 22980216 * p - 85978781) /
        (35000 * (4 * p + 7) ^ 2) := by
    simp only [eqI, eqV, eqU, eqS, table1RSParams]
    rw [show Real.pi = p from rfl, hD_rew]
    field_simp [hpi_ne, hp1]
    ring
  have hden_pos : 0 < 35000 * (4 * p + 7) ^ 2 := by positivity
  have hnum_pos : 0 < 32000 * p ^ 4 + 224000 * p ^ 3 + 1285776 * p ^ 2 +
      22980216 * p - 85978781 := by
    have hp2 : (3.14 : ℝ) ^ 2 < p ^ 2 := by nlinarith
    have hp3 : (3.14 : ℝ) ^ 3 < p ^ 3 := by nlinarith
    have hp4 : (3.14 : ℝ) ^ 4 < p ^ 4 := by nlinarith
    nlinarith
  linarith [div_pos hnum_pos hden_pos]

/-- Helper bound 2 for Table I S-curve: `eqI table1RSParams (1 / 100) < 27`. -/
private lemma table1_eqI_at_1_100_lt_27 : eqI table1RSParams (1 / 100) < 27 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  set p := Real.pi
  have hp1 : 20 * p + 7 ≠ 0 := by linarith
  have hD_rew : (1 : ℝ) * (7 / 10) ^ 2 / (p * 100) + 2 * (7 / 10) * (1 / 100) =
      7 * (20 * p + 7) / (10000 * p) := by
    field_simp [hpi_ne]
    ring
  have hrew : 27 - eqI table1RSParams (1 / 100) =
      (-4000000 * p ^ 4 - 5600000 * p ^ 3 + 52607600 * p ^ 2 + 17337320 * p + 26639781) /
        (7000 * (20 * p + 7) ^ 2) := by
    simp only [eqI, eqV, eqU, eqS, table1RSParams]
    rw [show Real.pi = p from rfl, hD_rew]
    field_simp [hpi_ne, hp1]
    ring
  have hden_pos : 0 < 7000 * (20 * p + 7) ^ 2 := by positivity
  have hnum_pos : 0 < -4000000 * p ^ 4 - 5600000 * p ^ 3 + 52607600 * p ^ 2 +
      17337320 * p + 26639781 := by
    have hp2_lo : (3.14 : ℝ) ^ 2 < p ^ 2 := by nlinarith
    have hp2_hi : p ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
    have hp3_hi : p ^ 3 < (3.15 : ℝ) ^ 3 := by nlinarith
    have hp4_hi : p ^ 4 < (3.15 : ℝ) ^ 4 := by nlinarith
    nlinarith
  linarith [div_pos hnum_pos hden_pos]

/-- Helper bound 3 for Table I S-curve: `200 < eqI table1RSParams (1 / 20)`. -/
private lemma table1_eqI_at_1_20_gt_200 : 200 < eqI table1RSParams (1 / 20) := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  set p := Real.pi
  have hp1 : 100 * p + 7 ≠ 0 := by linarith
  have hD_rew : (1 : ℝ) * (7 / 10) ^ 2 / (p * 100) + 2 * (7 / 10) * (1 / 20) =
      7 * (100 * p + 7) / (10000 * p) := by
    field_simp [hpi_ne]
    ring
  have hrew : eqI table1RSParams (1 / 20) - 200 =
      (500000000 * p ^ 4 + 140000000 * p ^ 3 - 4993190000 * p ^ 2 - 674518600 * p - 31098781) /
        (1400 * (100 * p + 7) ^ 2) := by
    simp only [eqI, eqV, eqU, eqS, table1RSParams]
    rw [show Real.pi = p from rfl, hD_rew]
    field_simp [hpi_ne, hp1]
    ring
  have hden_pos : 0 < 1400 * (100 * p + 7) ^ 2 := by positivity
  have hnum_pos : 0 < 500000000 * p ^ 4 + 140000000 * p ^ 3 - 4993190000 * p ^ 2 -
      674518600 * p - 31098781 := by
    have hp2_lo : (3.14 : ℝ) ^ 2 < p ^ 2 := by nlinarith
    have hp2_hi : p ^ 2 < (3.15 : ℝ) ^ 2 := by nlinarith
    have hp3_lo : (3.14 : ℝ) ^ 3 < p ^ 3 := by nlinarith
    have hp4_lo : (3.14 : ℝ) ^ 4 < p ^ 4 := by nlinarith
    nlinarith
  linarith [div_pos hnum_pos hden_pos]

/-- Solution 4 (Table I `tab:rs` bistability and two fold bifurcations, Fig. 1A--B):
    On the paper's exact Table I regular-spiking parameters (`table1RSParams`: `C = 100`,
    `k = 0.7`, `v_r = -60`, `vth_bar = -40`, `Dv = 1`, `b = -2`, `tau_u = 33.33`,
    `kappa = 10`, `tau_s = 6`, `J = 15`, `g = 1`, `E = 0`):
    (1) Rigorous S-curve bounds `eqI(0) = 0`, `eqI(1/500) > 40`, `eqI(1/100) < 27`, `eqI(1/20) > 200`;
    (2) For EVERY input current `I in [27, 40]` pA, there exist at least 3 distinct positive
        equilibrium firing rates `0 < r1 < 1/500 < r2 < 1/100 < r3 < 1/20` (bistability);
    (3) There exists an unstable middle-branch equilibrium `r_mid in (1/500, 1/100)` with
        strictly negative 4D Jacobian determinant `det(J_4) < 0`;
    (4) There exist at least 2 distinct fold (saddle-node) bifurcations `r_fold1 in (0, 1/100)`
        (with `I_fold1 > 40` pA) and `r_fold2 in (1/500, 1/20)` (with `I_fold2 < 27` pA),
        both satisfying `det(J_4) = 0`. -/
theorem solution_table1_bistability_and_two_folds :
    (eqI table1RSParams 0 = 0 ∧
     40 < eqI table1RSParams (1 / 500) ∧
     eqI table1RSParams (1 / 100) < 27 ∧
     200 < eqI table1RSParams (1 / 20)) ∧
    (∀ I : ℝ, 27 ≤ I → I ≤ 40 →
      ∃ r1 r2 r3 : ℝ,
        0 < r1 ∧ r1 < 1 / 500 ∧ 1 / 500 < r2 ∧ r2 < 1 / 100 ∧ 1 / 100 < r3 ∧ r3 < 1 / 20 ∧
        eqI table1RSParams r1 = I ∧ eqI table1RSParams r2 = I ∧ eqI table1RSParams r3 = I) ∧
    (∃ r_mid : ℝ, 1 / 500 < r_mid ∧ r_mid < 1 / 100 ∧
      (mfJac4 table1RSParams r_mid (eqV table1RSParams r_mid) (eqS table1RSParams r_mid)).det < 0) ∧
    (∃ r_fold1 r_fold2 : ℝ,
      0 < r_fold1 ∧ r_fold1 < 1 / 100 ∧
      1 / 500 < r_fold2 ∧ r_fold2 < 1 / 20 ∧
      r_fold1 ≠ r_fold2 ∧
      40 < eqI table1RSParams r_fold1 ∧
      eqI table1RSParams r_fold2 < 27 ∧
      (mfJac4 table1RSParams r_fold1 (eqV table1RSParams r_fold1) (eqS table1RSParams r_fold1)).det = 0 ∧
      (mfJac4 table1RSParams r_fold2 (eqV table1RSParams r_fold2) (eqS table1RSParams r_fold2)).det = 0) := by
  have hI0 : eqI table1RSParams 0 = 0 := nonvacuous.2.2.2.1
  have hI1 : 40 < eqI table1RSParams (1 / 500) := table1_eqI_at_1_500_gt_40
  have hI2 : eqI table1RSParams (1 / 100) < 27 := table1_eqI_at_1_100_lt_27
  have hI3 : 200 < eqI table1RSParams (1 / 20) := table1_eqI_at_1_20_gt_200
  have hdiff_on : ∀ x : ℝ, 0 ≤ x → DifferentiableAt ℝ (eqI table1RSParams) x := by
    intro x hx
    exact (solution_jacobian_spectrum_and_fold_bifurcation_identity table1RSParams x 0 0 hx).2.2.1
  have hcont_on : ∀ a b : ℝ, 0 ≤ a → ContinuousOn (eqI table1RSParams) (Set.Icc a b) := by
    intro a b ha x hx
    exact (hdiff_on x (le_trans ha hx.1)).continuousAt.continuousWithinAt
  refine ⟨⟨hI0, hI1, hI2, hI3⟩, ?_, ?_, ?_⟩
  · intro I hIlo hIhi
    have h1 : I ∈ Set.Icc (eqI table1RSParams 0) (eqI table1RSParams (1 / 500)) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨r1, ⟨hr1a, hr1b⟩, hr1eq⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 500) (hcont_on 0 (1 / 500) (by norm_num)) h1
    have h2 : I ∈ Set.Icc (eqI table1RSParams (1 / 100)) (eqI table1RSParams (1 / 500)) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨r2, ⟨hr2a, hr2b⟩, hr2eq⟩ :=
      intermediate_value_Icc' (by norm_num : (1 / 500 : ℝ) ≤ 1 / 100)
        (hcont_on (1 / 500) (1 / 100) (by norm_num)) h2
    have h3 : I ∈ Set.Icc (eqI table1RSParams (1 / 100)) (eqI table1RSParams (1 / 20)) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨r3, ⟨hr3a, hr3b⟩, hr3eq⟩ :=
      intermediate_value_Icc (by norm_num : (1 / 100 : ℝ) ≤ 1 / 20)
        (hcont_on (1 / 100) (1 / 20) (by norm_num)) h3
    have hr1_gt : 0 < r1 := lt_of_le_of_ne hr1a (fun h => by rw [← h, hI0] at hr1eq; linarith)
    have hr1_lt : r1 < 1 / 500 := lt_of_le_of_ne hr1b (fun h => by rw [h] at hr1eq; linarith)
    have hr2_gt : 1 / 500 < r2 := lt_of_le_of_ne hr2a (fun h => by rw [← h] at hr2eq; linarith)
    have hr2_lt : r2 < 1 / 100 := lt_of_le_of_ne hr2b (fun h => by rw [h] at hr2eq; linarith)
    have hr3_gt : 1 / 100 < r3 := lt_of_le_of_ne hr3a (fun h => by rw [← h] at hr3eq; linarith)
    have hr3_lt : r3 < 1 / 20 := lt_of_le_of_ne hr3b (fun h => by rw [h] at hr3eq; linarith)
    exact ⟨r1, r2, r3, hr1_gt, hr1_lt, hr2_gt, hr2_lt, hr3_gt, hr3_lt, hr1eq, hr2eq, hr3eq⟩
  · obtain ⟨r_mid, ⟨hmid1, hmid2⟩, hslope⟩ := exists_deriv_eq_slope (eqI table1RSParams)
      (by norm_num : (1 / 500 : ℝ) < 1 / 100)
      (hcont_on (1 / 500) (1 / 100) (by norm_num))
      (fun x hx => (hdiff_on x (by linarith [hx.1])).differentiableWithinAt)
    have hd_neg : deriv (eqI table1RSParams) r_mid < 0 := by
      rw [hslope]
      exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
    have hjac := (solution_jacobian_spectrum_and_fold_bifurcation_identity
      table1RSParams r_mid 0 0 (by linarith)).2.2
    refine ⟨r_mid, hmid1, hmid2, ?_⟩
    rw [hjac.2.2]
    exact mul_neg_of_pos_of_neg hjac.2.1 hd_neg
  · obtain ⟨r_fold1, hr1_mem, hr1_max⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1 / 100))
        (hcont_on 0 (1 / 100) (by norm_num))
    have hr1_ge : eqI table1RSParams (1 / 500) ≤ eqI table1RSParams r_fold1 :=
      hr1_max ⟨by norm_num, by norm_num⟩
    have hr1_gt0 : 0 < r_fold1 :=
      lt_of_le_of_ne hr1_mem.1 (fun h => by rw [← h, hI0] at hr1_ge; linarith)
    have hr1_lt : r_fold1 < 1 / 100 :=
      lt_of_le_of_ne hr1_mem.2 (fun h => by rw [h] at hr1_ge; linarith)
    have hd1 : deriv (eqI table1RSParams) r_fold1 = 0 :=
      (hr1_max.isLocalMax (Icc_mem_nhds hr1_gt0 hr1_lt)).deriv_eq_zero
    obtain ⟨r_fold2, hr2_mem, hr2_min⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr (by norm_num : (1 / 500 : ℝ) ≤ 1 / 20))
        (hcont_on (1 / 500) (1 / 20) (by norm_num))
    have hr2_le : eqI table1RSParams r_fold2 ≤ eqI table1RSParams (1 / 100) :=
      hr2_min ⟨by norm_num, by norm_num⟩
    have hr2_gt : 1 / 500 < r_fold2 :=
      lt_of_le_of_ne hr2_mem.1 (fun h => by rw [← h] at hr2_le; linarith)
    have hr2_lt : r_fold2 < 1 / 20 :=
      lt_of_le_of_ne hr2_mem.2 (fun h => by rw [h] at hr2_le; linarith)
    have hd2 : deriv (eqI table1RSParams) r_fold2 = 0 :=
      (hr2_min.isLocalMin (Icc_mem_nhds hr2_gt hr2_lt)).deriv_eq_zero
    have hjac1 := (solution_jacobian_spectrum_and_fold_bifurcation_identity
      table1RSParams r_fold1 0 0 (le_of_lt hr1_gt0)).2.2.2.2
    have hjac2 := (solution_jacobian_spectrum_and_fold_bifurcation_identity
      table1RSParams r_fold2 0 0 (by linarith)).2.2.2.2
    refine ⟨r_fold1, r_fold2, hr1_gt0, hr1_lt, hr2_gt, hr2_lt, ?_, by linarith, by linarith, ?_, ?_⟩
    · intro heq
      rw [heq] at hr1_ge
      linarith
    · rw [hjac1, hd1, mul_zero]
    · rw [hjac2, hd2, mul_zero]

/-- Helper: auxiliary function `h(t) = arctan(t) + t / (1 + t^2)` has strictly positive
    derivative `2 / (1 + t^2)^2 > 0`, hence is strictly increasing on all of `R`. -/
private lemma arctan_aux_strictMono :
    StrictMono (fun t : ℝ => Real.arctan t + t / (1 + t ^ 2)) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.arctan x + x / (1 + x ^ 2))
      (2 / (1 + t ^ 2) ^ 2) t := by
    intro t
    have hden_ne : 1 + t ^ 2 ≠ 0 := by positivity
    have h1 := Real.hasDerivAt_arctan t
    have hsq : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * t) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_pow 2 t)).congr_deriv (by ring)
    have h2 := (hasDerivAt_id t).fun_div hsq hden_ne
    exact (h1.fun_add h2).congr_deriv (by simp only [id_eq]; field_simp [hden_ne]; ring)
  exact strictMono_of_deriv_pos fun t => by
    rw [(hderiv t).deriv]
    positivity

/-- Helper: strict bounds `0 < gammaPhase < pi` for all `v0 < vp`, `k > 0`, `mu > 0`. -/
private lemma gammaPhase_bounds {k alpha vp v0 mu : ℝ} (hvp : v0 < vp) (hmu : 0 < mu) :
    0 < gammaPhase k alpha vp v0 mu ∧ gammaPhase k alpha vp v0 mu < Real.pi := by
  have hsq : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hmu
  have hlt : (2 * v0 - alpha / k) / Real.sqrt mu < (2 * vp - alpha / k) / Real.sqrt mu :=
    div_lt_div_of_pos_right (by linarith) hsq
  constructor
  · simp only [gammaPhase]
    linarith [Real.arctan_strictMono hlt]
  · simp only [gammaPhase]
    have h1 := Real.arctan_lt_pi_div_two ((2 * vp - alpha / k) / Real.sqrt mu)
    have h2 := Real.neg_pi_div_two_lt_arctan ((2 * v0 - alpha / k) / Real.sqrt mu)
    linarith

/-- Solution 5 (Eqs. `eq:vi_sol`--`eq:I_corr`, adiabatic solution, firing-rate matching,
    and unconditional strict monotonicity of `I*`):
    (1) The corrected adiabatic solution `singleNeuronSolFixed` (with `t - t_0`) satisfies
        the exact single-neuron ODE `C * vdot = k(v - v_r)(v - v_theta) - u + I + g s (E - v)`
        and `v(t_0) = vInit`; by contrast, the printed Eq. `eq:vi_sol` (`t` instead of `t - t_0`)
        fails the initial condition `v(t_0) = vInit` at `t_0 = pi / 2` (giving `1/2 != 0`);
    (2) For all `mu > 0` and `v_0 < v_p`, setting `I = adjustedInput` gives `mu* = pi^2 mu / gamma^2`,
        exact rate matching `r_infty(mu*) = r_i(mu)`, exact excess identity
        `I* - I = (k mu / 4) * (pi^2 / gamma^2 - 1) > 0`, and strict finite-reset rate elevation
        `r_infty(mu) < r_i(mu)` (proving Section VI, line 640);
    (3) Unconditional strict monotonicity of `I*(I)` for all `v_0 < v_p` and `mu > 0`:
        `dI*/dI = pi^2 * (h(x) - h(y)) / gamma^3 > 0`, where `h(t) = arctan(t) + t / (1 + t^2)`. -/
theorem solution_single_neuron_ode_rate_and_Istar_equivalence
    (C k vr vth u I g s E vp v0 t0 vInit t : ℝ)
    (hC : 0 < C) (hk : 0 < k) (hvp : v0 < vp)
    (hmu : 0 < muLumped k vr vth u I g s E) :
    let alpha := alphaCoeff k vr vth g s
    let mu := muLumped k vr vth u I g s E
    let theta := k * (t - t0) * Real.sqrt mu / (2 * C) +
      Real.arctan ((2 * vInit - alpha / k) / Real.sqrt mu)
    (singleNeuronSolFixed C k alpha mu t0 vInit t0 = vInit ∧
     (Real.cos theta ≠ 0 →
       ∃ vdot : ℝ,
         HasDerivAt (singleNeuronSolFixed C k alpha mu t0 vInit) vdot t ∧
         C * vdot = singleNeuronPoly k vr vth u I g s E
           (singleNeuronSolFixed C k alpha mu t0 vInit t)) ∧
     singleNeuronSolPrinted 1 1 0 1 0 (Real.pi / 2) = 1 / 2) ∧
    (let Istar := adjustedInput k vr vth u I g s E vp v0
     let muStar := muLumped k vr vth u Istar g s E
     let gam := gammaPhase k alpha vp v0 mu
     muStar = Real.pi ^ 2 * mu / gam ^ 2 ∧
     infFiringRate C k muStar = singleFiringRate C k alpha vp v0 mu ∧
     Istar - I = k * mu / 4 * (Real.pi ^ 2 / gam ^ 2 - 1) ∧
     I < Istar ∧
     infFiringRate C k mu < singleFiringRate C k alpha vp v0 mu) ∧
    (let gam := gammaPhase k alpha vp v0 mu
     let x := (2 * vp - alpha / k) / Real.sqrt mu
     let y := (2 * v0 - alpha / k) / Real.sqrt mu
     let dIstar := Real.pi ^ 2 *
       ((Real.arctan x + x / (1 + x ^ 2)) - (Real.arctan y + y / (1 + y ^ 2))) / gam ^ 3
     HasDerivAt (fun I' => adjustedInput k vr vth u I' g s E vp v0) dIstar I ∧
     0 < dIstar) := by
  dsimp only
  have hCne : C ≠ 0 := ne_of_gt hC
  have hkne : k ≠ 0 := ne_of_gt hk
  have hsq_pos : 0 < Real.sqrt (muLumped k vr vth u I g s E) := Real.sqrt_pos.mpr hmu
  have hsq_ne : Real.sqrt (muLumped k vr vth u I g s E) ≠ 0 := ne_of_gt hsq_pos
  have hsq_sq : (Real.sqrt (muLumped k vr vth u I g s E)) ^ 2 = muLumped k vr vth u I g s E :=
    Real.sq_sqrt (le_of_lt hmu)
  obtain ⟨hgam_pos, hgam_lt⟩ := gammaPhase_bounds (k := k) (alpha := alphaCoeff k vr vth g s) hvp hmu
  have hgam_ne : gammaPhase k (alphaCoeff k vr vth g s) vp v0 (muLumped k vr vth u I g s E) ≠ 0 :=
    ne_of_gt hgam_pos
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- Initial condition v(t0) = vInit for fixed solution
    simp only [singleNeuronSolFixed, sub_self, mul_zero, zero_mul, zero_div, zero_add,
      Real.tan_arctan]
    field_simp [hsq_ne, hkne]
    ring
  · -- Exact adiabatic ODE verification via HasDerivAt
    intro hcos
    set alpha := alphaCoeff k vr vth g s
    set mu := muLumped k vr vth u I g s E
    set th : ℝ → ℝ := fun τ =>
      k * (τ - t0) * Real.sqrt mu / (2 * C) + Real.arctan ((2 * vInit - alpha / k) / Real.sqrt mu)
    have hth : HasDerivAt th (k * Real.sqrt mu / (2 * C)) t := by
      have h1 : HasDerivAt (fun τ : ℝ => τ - t0) 1 t := (hasDerivAt_id t).sub_const t0
      have h2 : HasDerivAt (fun τ : ℝ => k * (τ - t0) * Real.sqrt mu / (2 * C))
          (k * Real.sqrt mu / (2 * C)) t :=
        (((h1.const_mul k).mul_const (Real.sqrt mu)).div_const (2 * C)).congr_deriv (by ring)
      exact h2.add_const (Real.arctan ((2 * vInit - alpha / k) / Real.sqrt mu))
    have htan : HasDerivAt (fun τ => Real.tan (th τ))
        ((1 / Real.cos (th t) ^ 2) * (k * Real.sqrt mu / (2 * C))) t := by
      have hc : HasDerivAt (Real.tan ∘ th) ((1 / Real.cos (th t) ^ 2) * (k * Real.sqrt mu / (2 * C))) t :=
        (Real.hasDerivAt_tan hcos).comp t hth
      exact hc
    have hsol : HasDerivAt (singleNeuronSolFixed C k alpha mu t0 vInit)
        ((1 / 2 : ℝ) * (Real.sqrt mu * ((1 / Real.cos (th t) ^ 2) * (k * Real.sqrt mu / (2 * C))))) t :=
      ((htan.const_mul (Real.sqrt mu)).add_const (alpha / k)).const_mul (1 / 2)
    refine ⟨_, hsol, ?_⟩
    have hsec : 1 / Real.cos (th t) ^ 2 = 1 + Real.tan (th t) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hcos),
        Real.cos_sq_add_sin_sq]
    rw [hsec]
    simp only [singleNeuronSolFixed, singleNeuronPoly, th]
    have hbeta : k * vr * vth + g * s * E - u + I = (k / 4) * (mu + (alpha / k) ^ 2) := by
      simp only [mu, muLumped, betaCoeff, alpha]
      field_simp [hkne]
      ring
    calc C * ((1 / 2) * (Real.sqrt mu * ((1 + Real.tan (th t) ^ 2) * (k * Real.sqrt mu / (2 * C)))))
        = (k / 4) * (Real.sqrt mu) ^ 2 * (1 + Real.tan (th t) ^ 2) := by
            field_simp [hCne]
            ring
      _ = k * ((1 / 2) * (Real.sqrt mu * Real.tan (th t) + alpha / k)) ^ 2 -
            alpha * ((1 / 2) * (Real.sqrt mu * Real.tan (th t) + alpha / k)) +
            (k / 4) * (mu + (alpha / k) ^ 2) := by
            have hstep : (k / 4) * (Real.sqrt mu) ^ 2 * (1 + Real.tan (th t) ^ 2) =
                k * ((1 / 2) * (Real.sqrt mu * Real.tan (th t) + alpha / k)) ^ 2 -
                alpha * ((1 / 2) * (Real.sqrt mu * Real.tan (th t) + alpha / k)) +
                (k / 4) * ((Real.sqrt mu) ^ 2 + (alpha / k) ^ 2) := by
              field_simp [hkne]
              ring
            rw [hstep, hsq_sq]
      _ = k * ((1 / 2) * (Real.sqrt mu * Real.tan (th t) + alpha / k)) ^ 2 -
            alpha * ((1 / 2) * (Real.sqrt mu * Real.tan (th t) + alpha / k)) +
            (k * vr * vth + g * s * E - u + I) := by rw [← hbeta]
      _ = k * ((1 / 2) * (Real.sqrt mu * Real.tan (th t) + alpha / k) - vr) *
            ((1 / 2) * (Real.sqrt mu * Real.tan (th t) + alpha / k) - vth) -
            u + I + g * s * (E - (1 / 2) * (Real.sqrt mu * Real.tan (th t) + alpha / k)) := by
            simp only [alpha, alphaCoeff]
            field_simp [hkne]
            ring
  · -- Counterexample: printed Eq. eq:vi_sol at t0 = pi/2 fails v(t0) = vInit = 0
    simp only [singleNeuronSolPrinted, Real.sqrt_one, zero_div, mul_zero, sub_self,
      Real.arctan_zero, add_zero, one_mul, mul_one]
    have harg : Real.pi / 2 / 2 = Real.pi / 4 := by ring
    rw [harg, Real.tan_pi_div_four]
    norm_num
  · -- Part (2): Exact firing-rate equivalence & positive excess
    set alpha := alphaCoeff k vr vth g s
    set mu := muLumped k vr vth u I g s E
    set gam := gammaPhase k alpha vp v0 mu
    have hIstar_eq : adjustedInput k vr vth u I g s E vp v0 =
        Real.pi ^ 2 * k * mu / (4 * gam ^ 2) + alpha ^ 2 / (4 * k) + u - k * vr * vth - g * s * E := by
      simp only [adjustedInput, alpha, mu, gam, if_pos hmu]
    have hmuStar : muLumped k vr vth u (adjustedInput k vr vth u I g s E vp v0) g s E =
        Real.pi ^ 2 * mu / gam ^ 2 := by
      rw [hIstar_eq]
      simp only [muLumped, betaCoeff, alpha]
      field_simp [hkne, hgam_ne]
      ring
    have hrate : infFiringRate C k (muLumped k vr vth u (adjustedInput k vr vth u I g s E vp v0) g s E) =
        singleFiringRate C k alpha vp v0 mu := by
      rw [hmuStar, infFiringRate, singleFiringRate]
      have hsq_star : Real.sqrt (Real.pi ^ 2 * mu / gam ^ 2) = Real.pi * Real.sqrt mu / gam := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (le_of_lt hpi_pos), Real.sqrt_sq (le_of_lt hgam_pos)]
      rw [hsq_star]
      change k * (Real.pi * Real.sqrt mu / gam) / (2 * Real.pi * C) =
        k * Real.sqrt mu / (2 * C * gam)
      field_simp [hCne, hpi_ne, hgam_ne]
    have hexcess : adjustedInput k vr vth u I g s E vp v0 - I =
        k * mu / 4 * (Real.pi ^ 2 / gam ^ 2 - 1) := by
      rw [hIstar_eq]
      have hI_from_mu : I = k * mu / 4 + alpha ^ 2 / (4 * k) + u - k * vr * vth - g * s * E := by
        simp only [mu, muLumped, betaCoeff, alpha]
        field_simp [hkne]
        ring
      rw [hI_from_mu]
      field_simp [hgam_ne]
      ring
    have hgt : I < adjustedInput k vr vth u I g s E vp v0 := by
      have hratio : 1 < Real.pi ^ 2 / gam ^ 2 := by
        rw [one_lt_div (sq_pos_of_pos hgam_pos)]
        nlinarith [hgam_pos, hgam_lt]
      have hpos : 0 < k * mu / 4 * (Real.pi ^ 2 / gam ^ 2 - 1) :=
        mul_pos (by positivity) (sub_pos.mpr hratio)
      linarith
    have hrate_gt : infFiringRate C k mu < singleFiringRate C k alpha vp v0 mu := by
      simp only [infFiringRate, singleFiringRate]
      exact div_lt_div_of_pos_left (mul_pos hk hsq_pos) (by positivity) (by nlinarith)
    exact ⟨hmuStar, hrate, hexcess, hgt, hrate_gt⟩
  · -- Part (3): Exact unconditional strict monotonicity dI*/dI > 0
    set alpha := alphaCoeff k vr vth g s
    set mu_fn : ℝ → ℝ := fun I' => muLumped k vr vth u I' g s E
    set mu := mu_fn I
    set gam := gammaPhase k alpha vp v0 mu
    set A := 2 * vp - alpha / k
    set B := 2 * v0 - alpha / k
    set x := A / Real.sqrt mu
    set y := B / Real.sqrt mu
    have hmu_deriv : HasDerivAt mu_fn (4 / k) I := by
      have hfn : mu_fn = fun I' => (4 / k) * I' +
          (4 * (k * vr * vth + g * s * E - u) / k - (alpha / k) ^ 2) := by
        ext I'
        simp only [mu_fn, muLumped, betaCoeff, alpha]
        ring
      rw [hfn]
      exact (((hasDerivAt_id I).const_mul (4 / k)).add_const _).congr_deriv (by ring)
    have hsq_deriv : HasDerivAt (fun I' => Real.sqrt (mu_fn I'))
        ((1 / (2 * Real.sqrt mu)) * (4 / k)) I :=
      ((Real.hasDerivAt_sqrt (ne_of_gt hmu)).comp I hmu_deriv).congr_deriv (by ring)
    have hatan_deriv : ∀ c : ℝ, HasDerivAt (fun I' => Real.arctan (c / Real.sqrt (mu_fn I')))
        (-(c / Real.sqrt mu) / (1 + (c / Real.sqrt mu) ^ 2) * (2 / (k * mu))) I := by
      intro c
      have hq : HasDerivAt (fun I' => c / Real.sqrt (mu_fn I'))
          ((-c * ((1 / (2 * Real.sqrt mu)) * (4 / k))) / (Real.sqrt mu) ^ 2) I :=
        ((hasDerivAt_const I c).fun_div hsq_deriv hsq_ne).congr_deriv (by ring)
      have hcomp : HasDerivAt (Real.arctan ∘ fun I' => c / Real.sqrt (mu_fn I'))
          ((1 / (1 + (c / Real.sqrt mu) ^ 2)) * ((-c * ((1 / (2 * Real.sqrt mu)) * (4 / k))) / (Real.sqrt mu) ^ 2)) I :=
        (Real.hasDerivAt_arctan (c / Real.sqrt mu)).comp I hq
      exact hcomp.congr_deriv (by
        have hden_ne : 1 + (c / Real.sqrt mu) ^ 2 ≠ 0 := by positivity
        have hmune : mu ≠ 0 := ne_of_gt hmu
        rw [hsq_sq]
        field_simp [hkne, hsq_ne, hmune, hden_ne]
        simp only [mu, mu_fn]
        ring)
    have hgam_deriv : HasDerivAt (fun I' => gammaPhase k alpha vp v0 (mu_fn I'))
        ((-x / (1 + x ^ 2) + y / (1 + y ^ 2)) * (2 / (k * mu))) I :=
      ((hatan_deriv A).fun_sub (hatan_deriv B)).congr_deriv (by ring)
    have hquot : HasDerivAt
        (fun I' => Real.pi ^ 2 * k * mu_fn I' / (4 * (gammaPhase k alpha vp v0 (mu_fn I')) ^ 2) +
          alpha ^ 2 / (4 * k) + u - k * vr * vth - g * s * E)
        (Real.pi ^ 2 * ((Real.arctan x + x / (1 + x ^ 2)) - (Real.arctan y + y / (1 + y ^ 2))) /
          gam ^ 3) I := by
      have hnum_d : HasDerivAt (fun I' => Real.pi ^ 2 * k * mu_fn I')
          (Real.pi ^ 2 * k * (4 / k)) I := hmu_deriv.const_mul (Real.pi ^ 2 * k)
      have hden_d : HasDerivAt (fun I' => 4 * (gammaPhase k alpha vp v0 (mu_fn I')) ^ 2)
          (4 * (2 * gam * ((-x / (1 + x ^ 2) + y / (1 + y ^ 2)) * (2 / (k * mu))))) I :=
        ((hgam_deriv.fun_pow 2).const_mul (4 : ℝ)).congr_deriv (by ring)
      have hdiv := hnum_d.fun_div hden_d (by positivity)
      have hfull := (((hdiv.add_const (alpha ^ 2 / (4 * k))).add_const u).sub_const
        (k * vr * vth)).sub_const (g * s * E)
      exact hfull.congr_deriv (by
        have hgam_def : gam = Real.arctan x - Real.arctan y := rfl
        have hmune : mu ≠ 0 := ne_of_gt hmu
        have h1x : 1 + x ^ 2 ≠ 0 := by positivity
        have h1y : 1 + y ^ 2 ≠ 0 := by positivity
        change (Real.pi ^ 2 * k * (4 / k) * (4 * gam ^ 2) -
          Real.pi ^ 2 * k * mu * (4 * (2 * gam * ((-x / (1 + x ^ 2) + y / (1 + y ^ 2)) * (2 / (k * mu)))))) /
          (4 * gam ^ 2) ^ 2 = _
        field_simp [hkne, hmune, hgam_ne, h1x, h1y]
        rw [hgam_def]
        ring)
    have hev : (fun I' => adjustedInput k vr vth u I' g s E vp v0) =ᶠ[nhds I]
        (fun I' => Real.pi ^ 2 * k * mu_fn I' / (4 * (gammaPhase k alpha vp v0 (mu_fn I')) ^ 2) +
          alpha ^ 2 / (4 * k) + u - k * vr * vth - g * s * E) := by
      have hopen : ∀ᶠ I' in nhds I, 0 < mu_fn I' :=
        hmu_deriv.continuousAt.eventually (lt_mem_nhds hmu)
      filter_upwards [hopen] with I' hI'
      simp only [adjustedInput, alpha, mu_fn, if_pos hI']
    have hIstar_deriv := hquot.congr_of_eventuallyEq hev
    have hyltx : y < x := div_lt_div_of_pos_right (by simp only [A, B]; linarith) hsq_pos
    have haux_pos : 0 < (Real.arctan x + x / (1 + x ^ 2)) - (Real.arctan y + y / (1 + y ^ 2)) :=
      sub_pos.mpr (arctan_aux_strictMono hyltx)
    refine ⟨hIstar_deriv, div_pos (mul_pos (sq_pos_of_pos hpi_pos) haux_pos) (pow_pos hgam_pos 3)⟩

/-- Helper: `Real.sqrt` tends to `0+` as `mu -> 0+`. -/
private lemma tendsto_sqrt_nhdsGT_zero :
    Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : ContinuousAt Real.sqrt 0 := Real.continuous_sqrt.continuousAt
    have h0 : Tendsto Real.sqrt (nhds 0) (nhds 0) := by
      simpa [Real.sqrt_zero] using hcont.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with mu hmu
    exact Real.sqrt_pos.mpr hmu

/-- Helper: for `0 < c`, `arctan(c / sqrt(mu)) -> pi / 2` as `mu -> 0+`. -/
private lemma tendsto_arctan_div_sqrt_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun mu : ℝ => Real.arctan (c / Real.sqrt mu))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
  have hinv : Tendsto (fun mu : ℝ => c / Real.sqrt mu) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp tendsto_sqrt_nhdsGT_zero).const_mul_atTop hc
    simpa [div_eq_mul_inv] using this
  exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hinv

/-- Helper: for `c < 0`, `arctan(c / sqrt(mu)) -> -pi / 2` as `mu -> 0+`. -/
private lemma tendsto_arctan_div_sqrt_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun mu : ℝ => Real.arctan (c / Real.sqrt mu))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(Real.pi / 2))) := by
  have hpos := tendsto_arctan_div_sqrt_pos (neg_pos.mpr hc)
  have hneg := hpos.neg
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with mu _
  rw [neg_div, Real.arctan_neg, neg_neg]

/-- Helper: for `0 < B < A`, `gamma(mu) / sqrt(mu) -> (A - B) / (A * B)` as `mu -> 0+`. -/
private lemma tendsto_gamma_div_sqrt_same_sign_pos {A B : ℝ} (hB : 0 < B) (hBA : B < A) :
    Tendsto (fun mu : ℝ => (Real.arctan (A / Real.sqrt mu) - Real.arctan (B / Real.sqrt mu)) /
      Real.sqrt mu) (nhdsWithin 0 (Set.Ioi 0)) (nhds ((A - B) / (A * B))) := by
  have hA : 0 < A := lt_trans hB hBA
  have hslope : ∀ c : ℝ, 0 < c →
      Tendsto (fun s : ℝ => Real.arctan (s / c) / s) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / c)) := by
    intro c hc
    have hd : HasDerivAt (fun s : ℝ => Real.arctan (s / c)) (1 / c) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => s / c) (1 / c) 0 := (hasDerivAt_id (0 : ℝ)).div_const c
      have hcomp : HasDerivAt (Real.arctan ∘ fun s : ℝ => s / c) (1 / (1 + (0 / c) ^ 2) * (1 / c)) 0 :=
        (Real.hasDerivAt_arctan (0 / c)).comp 0 h1
      exact hcomp.congr_deriv (by simp)
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 (fun _ h => ne_of_gt h))
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [smul_eq_mul, div_eq_inv_mul]
  have hlim_s : Tendsto (fun s : ℝ => (Real.arctan (s / B) - Real.arctan (s / A)) / s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((A - B) / (A * B))) := by
    have hsub := (hslope B hB).sub (hslope A hA)
    have heq : 1 / B - 1 / A = (A - B) / (A * B) := by
      field_simp [ne_of_gt hA, ne_of_gt hB]
    rw [heq] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    ring
  refine (hlim_s.comp tendsto_sqrt_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with mu hmu
  have hsq : 0 < Real.sqrt mu := Real.sqrt_pos.mpr hmu
  have h1 : Real.arctan (A / Real.sqrt mu) = Real.pi / 2 - Real.arctan (Real.sqrt mu / A) := by
    have := Real.arctan_inv_of_pos (div_pos hsq hA)
    simpa [inv_div] using this
  have h2 : Real.arctan (B / Real.sqrt mu) = Real.pi / 2 - Real.arctan (Real.sqrt mu / B) := by
    have := Real.arctan_inv_of_pos (div_pos hsq hB)
    simpa [inv_div] using this
  simp only [Function.comp_apply, h1, h2]
  ring

/-- Solution 6 (Published Erratum Audit of lines 465--467 & Eq. `eq:I_corr` continuity at `mu = 0+`):
    Proves the EXACT necessary and sufficient continuity dichotomy for the spike-reset input
    correction term `E(mu) = pi^2 * k * mu / (4 * gamma(mu)^2)` as `mu -> 0+`, with parabola
    vertex `v_m = alpha / (2 k)`:
    (1) **Corrected Continuity Theorem**: Whenever `v_0 <= v_m <= v_p` (with `v_0 < v_p`),
        `lim_{mu -> 0+} E(mu) = 0`, confirming continuity of `I*` at `mu = 0`;
    (2) **Exact Jump Discontinuity Theorem (Refuting unconditional continuity of lines 465--467)**:
        Whenever `v_m < v_0 < v_p` OR `v_0 < v_p < v_m`, `E(mu)` does NOT tend to `0`; instead
        `lim_{mu -> 0+} E(mu) = pi^2 * k * ((v_0 - v_m)(v_p - v_m) / (v_p - v_0))^2 > 0`;
    (3) **Concrete Table I Counterexample**: for Table I parameters (`k = 7/10`, `v_r = -60`,
        `vth_bar = -40`, `g = 1`, `s = 0` => `alpha = -70`, `v_m = -50`) with bursty reset
        `v_0 = -45 > v_m` and `v_p = 50`, the exact discontinuity jump is `7000 * pi^2 / 361 > 190` pA! -/
theorem solution_erratum_Istar_continuity_dichotomy_and_jump_counterexample
    (k alpha vp v0 : ℝ) (hk : 0 < k) (hvp : v0 < vp) :
    let vm := alpha / (2 * k)
    let excess : ℝ → ℝ := fun mu => Real.pi ^ 2 * k * mu / (4 * (gammaPhase k alpha vp v0 mu) ^ 2)
    ((v0 ≤ vm ∧ vm ≤ vp) →
      Tendsto excess (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧
    ((vm < v0 ∨ vp < vm) →
      let jump := Real.pi ^ 2 * k * (((v0 - vm) * (vp - vm)) / (vp - v0)) ^ 2
      Tendsto excess (nhdsWithin 0 (Set.Ioi 0)) (nhds jump) ∧ 0 < jump) ∧
    (let vm1 := alphaCoeff (7 / 10) (-60) (-40) 1 0 / (2 * (7 / 10))
     let jump1 := Real.pi ^ 2 * (7 / 10) * (((-45 - vm1) * (50 - vm1)) / (50 - (-45))) ^ 2
     vm1 = -50 ∧
     jump1 = 7000 * Real.pi ^ 2 / 361 ∧
     190 < jump1) := by
  dsimp only
  set vm := alpha / (2 * k)
  set A := 2 * vp - alpha / k
  set B := 2 * v0 - alpha / k
  have hkne : k ≠ 0 := ne_of_gt hk
  have hA_eq : A = 2 * (vp - vm) := by simp only [A, vm]; field_simp [hkne]
  have hB_eq : B = 2 * (v0 - vm) := by simp only [B, vm]; field_simp [hkne]
  have hBA : B < A := by simp only [A, B]; linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hv0, hvp_ge⟩
    have hgamma_lim : ∃ L : ℝ, 0 < L ∧
        Tendsto (fun mu => gammaPhase k alpha vp v0 mu) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
      rcases lt_or_eq_of_le hv0 with hv0_lt | hv0_eq
      · rcases lt_or_eq_of_le hvp_ge with hvp_lt | hvp_eq
        · refine ⟨Real.pi, hpi_pos, ?_⟩
          have h1 := tendsto_arctan_div_sqrt_pos (by linarith [hA_eq] : 0 < A)
          have h2 := tendsto_arctan_div_sqrt_neg (by linarith [hB_eq] : B < 0)
          have hsub := h1.sub h2
          have heq : Real.pi / 2 - -(Real.pi / 2) = Real.pi := by ring
          rw [heq] at hsub
          exact hsub
        · refine ⟨Real.pi / 2, by positivity, ?_⟩
          have hA0 : A = 0 := by linarith [hA_eq, hvp_eq]
          have h1 : Tendsto (fun mu : ℝ => Real.arctan (A / Real.sqrt mu))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            simp [hA0]
          have h2 := tendsto_arctan_div_sqrt_neg (by linarith [hB_eq] : B < 0)
          have hsub : Tendsto (fun mu : ℝ => Real.arctan (A / Real.sqrt mu) -
              Real.arctan (B / Real.sqrt mu)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
            simpa using h1.sub h2
          exact hsub
      · refine ⟨Real.pi / 2, by positivity, ?_⟩
        have hB0 : B = 0 := by linarith [hB_eq, hv0_eq]
        have h1 := tendsto_arctan_div_sqrt_pos (by linarith [hA_eq, hv0_eq] : 0 < A)
        have h2 : Tendsto (fun mu : ℝ => Real.arctan (B / Real.sqrt mu))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simp [hB0]
        have hsub : Tendsto (fun mu : ℝ => Real.arctan (A / Real.sqrt mu) -
            Real.arctan (B / Real.sqrt mu)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
          simpa using h1.sub h2
        exact hsub
    obtain ⟨L, hLpos, hL⟩ := hgamma_lim
    have hnum : Tendsto (fun mu : ℝ => Real.pi ^ 2 * k * mu)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hid : Tendsto (fun mu : ℝ => mu) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using hid.const_mul (Real.pi ^ 2 * k)
    have hden : Tendsto (fun mu : ℝ => 4 * (gammaPhase k alpha vp v0 mu) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * L ^ 2)) :=
      (hL.pow 2).const_mul 4
    have hdiv : Tendsto (fun mu : ℝ => Real.pi ^ 2 * k * mu / (4 * (gammaPhase k alpha vp v0 mu) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / (4 * L ^ 2))) := hnum.div hden (by positivity)
    simpa using hdiv
  · intro hdisj
    have hlim_ratio : Tendsto (fun mu : ℝ => gammaPhase k alpha vp v0 mu / Real.sqrt mu)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((A - B) / (A * B))) := by
      rcases hdisj with hlo | hhi
      · exact tendsto_gamma_div_sqrt_same_sign_pos (by linarith [hB_eq]) hBA
      · have hAneg : 0 < -A := by linarith [hA_eq]
        have hABneg : -A < -B := by linarith
        have hbase := tendsto_gamma_div_sqrt_same_sign_pos hAneg hABneg
        have hval : (-B - -A) / (-B * -A) = (A - B) / (A * B) := by ring
        rw [hval] at hbase
        refine hbase.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with mu _
        simp only [gammaPhase, A, B, neg_div, Real.arctan_neg]
        ring
    have hAB_pos : 0 < A * B := by
      rcases hdisj with hlo | hhi
      · have hBpos : 0 < B := by linarith [hB_eq]
        exact mul_pos (lt_trans hBpos hBA) hBpos
      · have hAneg : A < 0 := by linarith [hA_eq]
        exact mul_pos_of_neg_of_neg hAneg (lt_trans hBA hAneg)
    have hRpos : 0 < (A - B) / (A * B) := div_pos (sub_pos.mpr hBA) hAB_pos
    have hden : Tendsto (fun mu : ℝ => 4 * (gammaPhase k alpha vp v0 mu / Real.sqrt mu) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * ((A - B) / (A * B)) ^ 2)) :=
      (hlim_ratio.pow 2).const_mul 4
    have hdiv : Tendsto (fun mu : ℝ => Real.pi ^ 2 * k /
        (4 * (gammaPhase k alpha vp v0 mu / Real.sqrt mu) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi ^ 2 * k / (4 * ((A - B) / (A * B)) ^ 2))) :=
      tendsto_const_nhds.div hden (by positivity : 4 * ((A - B) / (A * B)) ^ 2 ≠ 0)
    have hj_eq : Real.pi ^ 2 * k / (4 * ((A - B) / (A * B)) ^ 2) =
        Real.pi ^ 2 * k * (((v0 - vm) * (vp - vm)) / (vp - v0)) ^ 2 := by
      have hvsub_ne : vp - v0 ≠ 0 := ne_of_gt (sub_pos.mpr hvp)
      rw [hA_eq, hB_eq]
      field_simp [hvsub_ne]
      ring
    rw [hj_eq] at hdiv
    refine ⟨?_, ?_⟩
    · refine hdiv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with mu hmu
      have hsq_sq : (Real.sqrt mu) ^ 2 = mu := Real.sq_sqrt (le_of_lt hmu)
      have hmu_ne : mu ≠ 0 := ne_of_gt hmu
      have hgam_ne : gammaPhase k alpha vp v0 mu ≠ 0 :=
        ne_of_gt (gammaPhase_bounds hvp hmu).1
      rw [div_pow, hsq_sq]
      field_simp [hmu_ne, hgam_ne]
    · have hnum_ne : (v0 - vm) * (vp - vm) ≠ 0 := by
        rcases hdisj with hlo | hhi
        · exact mul_ne_zero (by linarith) (by linarith)
        · exact mul_ne_zero (by linarith) (by linarith)
      have hq_ne : (v0 - vm) * (vp - vm) / (vp - v0) ≠ 0 :=
        div_ne_zero hnum_ne (ne_of_gt (sub_pos.mpr hvp))
      exact mul_pos (mul_pos (sq_pos_of_pos hpi_pos) hk) (sq_pos_of_ne_zero hq_ne)
  · have hvm1 : alphaCoeff (7 / 10) (-60) (-40) 1 0 / (2 * (7 / 10)) = -50 := by
      simp only [alphaCoeff]
      norm_num
    have hj1 : Real.pi ^ 2 * (7 / 10) *
        (((-45 - alphaCoeff (7 / 10) (-60) (-40) 1 0 / (2 * (7 / 10))) *
          (50 - alphaCoeff (7 / 10) (-60) (-40) 1 0 / (2 * (7 / 10)))) / (50 - (-45))) ^ 2 =
        7000 * Real.pi ^ 2 / 361 := by
      rw [hvm1]
      ring
    have hgt190 : 190 < 7000 * Real.pi ^ 2 / 361 := by
      have hpi2 : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
      linarith
    exact ⟨hvm1, hj1, by rw [hj1]; exact hgt190⟩

/-- Solution 7 (Published Erratum Audit of Eq. `eq:v_dot_c`, line 483 — missing factor `k`):
    (1) Exact algebraic discrepancy between printed Eq. (`eq:v_dot_c`) (`+ v_r * vth_bar`)
        and corrected Eq. (`eq:v_dot_c`) (`+ k * v_r * vth_bar`):
        `C * (mfVdotCorrPrinted - mfVdotCorrFixed) = (1 - k) * v_r * vth_bar`;
    (2) Exact subthreshold coincidence: whenever `mu <= 0`, `I* = I`, so `mfVdotCorrFixed`
        reduces identically to the uncorrected Eq. (`eq:v_dot`), whereas `mfVdotCorrPrinted`
        disagrees by `(1 - k) * v_r * vth_bar != 0` whenever `k != 1`, `v_r != 0`, `vth_bar != 0`;
    (3) Concrete Table I counterexample at the resting state `(r, v, u, s, I) = (0, -60, 0, 0, 0)`:
        `mu = -400 < 0` (`I* = 0`), `C * mfVdotCorrFixed = 0` (exact rest), while the printed
        Eq. (`eq:v_dot_c`) gives a spurious `+720` pA current injection (`C * mfVdotCorrPrinted = 720 != 0`)! -/
theorem solution_erratum_eq_v_dot_c_missing_k
    (P : IKMeanFieldParams) (Istar r v u s : ℝ) :
    (P.C * (mfVdotCorrPrinted P Istar r v u s - mfVdotCorrFixed P Istar r v u s) =
      (1 - P.k) * P.vr * P.vth_bar) ∧
    (∀ I vp v0 : ℝ, muLumped P.k P.vr P.vth_bar u I P.g s P.E ≤ 0 →
      mfVdotCorrFixed P (adjustedInput P.k P.vr P.vth_bar u I P.g s P.E vp v0) r v u s =
        mfVdot P I r v u s) ∧
    (let mu0 := muLumped table1RSParams.k table1RSParams.vr table1RSParams.vth_bar 0 0
      table1RSParams.g 0 table1RSParams.E
     let Istar0 := adjustedInput table1RSParams.k table1RSParams.vr table1RSParams.vth_bar 0 0
      table1RSParams.g 0 table1RSParams.E 1000 (-1000)
     mu0 = -400 ∧
     Istar0 = 0 ∧
     table1RSParams.C * mfVdotCorrFixed table1RSParams Istar0 0 (-60) 0 0 = 0 ∧
     table1RSParams.C * mfVdotCorrPrinted table1RSParams Istar0 0 (-60) 0 0 = 720) := by
  have hC : P.C ≠ 0 := ne_of_gt P.hC
  refine ⟨?_, ?_, ?_⟩
  · simp only [mfVdotCorrPrinted, mfVdotCorrFixed, mfVdot]
    field_simp [hC]
    ring
  · intro I vp v0 hmu_le
    have hIeq : adjustedInput P.k P.vr P.vth_bar u I P.g s P.E vp v0 = I := by
      simp only [adjustedInput, if_neg (not_lt.mpr hmu_le)]
    rw [hIeq, mfVdotCorrFixed]
  · dsimp only
    have hmu0 : muLumped table1RSParams.k table1RSParams.vr table1RSParams.vth_bar 0 0
        table1RSParams.g 0 table1RSParams.E = -400 := by
      simp only [muLumped, alphaCoeff, betaCoeff, table1RSParams]
      norm_num
    have hI0 : adjustedInput table1RSParams.k table1RSParams.vr table1RSParams.vth_bar 0 0
        table1RSParams.g 0 table1RSParams.E 1000 (-1000) = 0 := by
      simp only [adjustedInput]
      rw [if_neg (by rw [hmu0]; norm_num)]
    refine ⟨hmu0, hI0, ?_, ?_⟩
    · rw [hI0]
      simp only [mfVdotCorrFixed, mfVdot, table1RSParams]
      norm_num
    · rw [hI0]
      simp only [mfVdotCorrPrinted, table1RSParams]
      norm_num

/-- Solution 8 (Published Erratum Audit of Eq. `eq:lorentzian_truncated` & line 559, plus exact
    FTC normalization and truncated tail-mass monotonicity):
    (1) **Counterexample to line 559 (`phi = v_r`)**: For ANY `v_r < 0` (including Table I
        `v_r = -60` and Table II `v_r = -80`), the printed specification `phi = v_r` produces an
        EMPTY truncation interval `truncSupport vth_bar v_r = empty`;
    (2) **Corrected Truncated Lorentzian Theorem**: For any `Dv > 0` and `phi > 0` (in particular
        `phi = vth_bar - v_r > 0`, which sets the lower cutoff `vth_bar - phi = v_r`), the exact
        Lebesgue integral of the Lorentzian density Eq. (`eq:p_lorentzian`) over `[vth_bar - phi, vth_bar + phi]`
        equals `2 * arctan(phi / Dv) / pi`, giving exact normalization `truncNorm Dv phi * integral = 1`
        with `1 < truncNorm Dv phi`;
    (3) **Exact Tail-Mass Identity & Monotonicity (Section V, line 587)**:
        `truncTailMass Dv phi = 2 * arctan(Dv / phi) / pi in (0, 1)`, which is strictly increasing
        in `Dv` and strictly decreasing in `phi`. -/
theorem solution_erratum_truncated_lorentzian_phi_and_tail_mass
    (vth_bar vr Dv phi : ℝ) (hDv : 0 < Dv) (hphi : 0 < phi) :
    (vr < 0 → truncSupport vth_bar vr = ∅) ∧
    (truncSupport (-40) (-60) = ∅ ∧ truncSupport (-40) (-80) = ∅) ∧
    (∫ x in (vth_bar - phi)..(vth_bar + phi), lorentzianPDF Dv vth_bar x =
      2 * Real.arctan (phi / Dv) / Real.pi) ∧
    (truncNorm Dv phi *
      (∫ x in (vth_bar - phi)..(vth_bar + phi), lorentzianPDF Dv vth_bar x) = 1 ∧
     1 < truncNorm Dv phi) ∧
    (truncTailMass Dv phi = 2 * Real.arctan (Dv / phi) / Real.pi ∧
     0 < truncTailMass Dv phi ∧ truncTailMass Dv phi < 1) ∧
    (∀ Dv1 Dv2 : ℝ, 0 < Dv1 → Dv1 < Dv2 → truncTailMass Dv1 phi < truncTailMass Dv2 phi) ∧
    (∀ phi1 phi2 : ℝ, 0 < phi1 → phi1 < phi2 → truncTailMass Dv phi2 < truncTailMass Dv phi1) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
  have hDv_ne : Dv ≠ 0 := ne_of_gt hDv
  have hatan_pos : 0 < Real.arctan (phi / Dv) :=
    Real.arctan_pos.mpr (div_pos hphi hDv)
  have hatan_lt : Real.arctan (phi / Dv) < Real.pi / 2 :=
    Real.arctan_lt_pi_div_two (phi / Dv)
  -- Exact FTC integral of the Lorentzian PDF
  have hint : ∫ x in (vth_bar - phi)..(vth_bar + phi), lorentzianPDF Dv vth_bar x =
      2 * Real.arctan (phi / Dv) / Real.pi := by
    let F : ℝ → ℝ := fun x => Real.arctan ((x - vth_bar) / Dv) / Real.pi
    have hderiv : ∀ x ∈ Set.uIcc (vth_bar - phi) (vth_bar + phi),
        HasDerivAt F (lorentzianPDF Dv vth_bar x) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ => (t - vth_bar) / Dv) (1 / Dv) x :=
        ((hasDerivAt_id x).sub_const vth_bar).div_const Dv
      have hc := ((Real.hasDerivAt_arctan ((x - vth_bar) / Dv)).comp x hlin).div_const Real.pi
      exact hc.congr_deriv (by
        simp only [lorentzianPDF]
        have hDne : (x - vth_bar) ^ 2 + Dv ^ 2 ≠ 0 := by positivity
        have hD2ne : 1 + ((x - vth_bar) / Dv) ^ 2 ≠ 0 := by positivity
        field_simp [hpi_ne, hDv_ne, hDne, hD2ne]
        ring)
    have hcont : Continuous (fun x => lorentzianPDF Dv vth_bar x) := by
      unfold lorentzianPDF
      refine continuous_const.div ?_ fun x => by positivity
      exact continuous_const.mul (((continuous_id.sub continuous_const).pow 2).add continuous_const)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable _ _)
    rw [hftc]
    simp only [F]
    have h1 : vth_bar + phi - vth_bar = phi := by ring
    have h2 : vth_bar - phi - vth_bar = -phi := by ring
    rw [h1, h2, neg_div, Real.arctan_neg]
    ring
  refine ⟨?_, ?_, hint, ?_, ?_, ?_, ?_⟩
  · intro hvr
    simp only [truncSupport, Set.Ioo_eq_empty_iff, not_lt]
    linarith
  · constructor <;> (simp only [truncSupport, Set.Ioo_eq_empty_iff, not_lt]; norm_num)
  · rw [hint, truncNorm]
    constructor
    · field_simp [hpi_ne, ne_of_gt hatan_pos]
    · rw [one_lt_div (by positivity)]
      linarith
  · have hinv : Real.arctan (Dv / phi) = Real.pi / 2 - Real.arctan (phi / Dv) := by
      have := Real.arctan_inv_of_pos (div_pos hphi hDv)
      simpa [inv_div] using this
    have htail_eq : truncTailMass Dv phi = 2 * Real.arctan (Dv / phi) / Real.pi := by
      simp only [truncTailMass, hinv]
      field_simp [hpi_ne]
    refine ⟨htail_eq, ?_, ?_⟩
    · rw [htail_eq]
      exact div_pos (mul_pos two_pos (Real.arctan_pos.mpr (div_pos hDv hphi))) hpi_pos
    · simp only [truncTailMass]
      have hpos : 0 < 2 * Real.arctan (phi / Dv) / Real.pi := by positivity
      linarith
  · intro Dv1 Dv2 hDv1 hlt
    simp only [truncTailMass]
    have hq : phi / Dv2 < phi / Dv1 := div_lt_div_of_pos_left hphi hDv1 hlt
    have ha : Real.arctan (phi / Dv2) < Real.arctan (phi / Dv1) := Real.arctan_strictMono hq
    have hdiv : 2 * Real.arctan (phi / Dv2) / Real.pi < 2 * Real.arctan (phi / Dv1) / Real.pi :=
      div_lt_div_of_pos_right (by linarith) hpi_pos
    linarith
  · intro phi1 phi2 hphi1 hlt
    simp only [truncTailMass]
    have hq : phi1 / Dv < phi2 / Dv := div_lt_div_of_pos_right hlt hDv
    have ha : Real.arctan (phi1 / Dv) < Real.arctan (phi2 / Dv) := Real.arctan_strictMono hq
    have hdiv : 2 * Real.arctan (phi1 / Dv) / Real.pi < 2 * Real.arctan (phi2 / Dv) / Real.pi :=
      div_lt_div_of_pos_right (by linarith) hpi_pos
    linarith

end BioProblems.HeterogeneousThresholdQIFMeanField
