import BioProblems.Statements.ReDockDiffusionBridgeDocking
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Formal Proofs for Re-Dock: Flexible and Realistic Molecular Docking with Diffusion Bridge

Complete machine-verified Lean 4 proofs for Yufei Huang et al. (2024),
*Re-Dock: Towards Flexible and Realistic Molecular Docking with Diffusion Bridge*,
`arXiv:2402.11459` (ICML 2024), Sections 3–4 (Eqs. 1–12) and Appendix D.

Proves 8 substantive `solution_*` theorems:
1. `solution_brownian_bridge_exact_moments_and_pinning`: Exact mean/variance ODEs, boundary pinning
   at `t = 0, 1`, sharp midpoint variance maximum `β_1 / 4`, and Doob h-transform Gaussian score
   (Eqs. 2 & 4).
2. `solution_girsanov_score_matching_optimality`: Exact orthogonal bias–variance decomposition and
   unique global optimality of the posterior mean drift for the Girsanov bridge-matching loss (Eq. 3).
3. `solution_wrapped_normal_factor_two_erratum`: Exact factor-of-2 score doubling audit for Eq. (6)
   (missing factor `2` in denominator of wrapped normal on `SO(2)^m ≅ T^m`).
4. `solution_so3_heat_kernel_normalization_and_erratum`: Exact Haar normalization (`= 1`) of every
   truncation of the true `IG_{SO(3)}` heat kernel, contrasted with rigorous proof that published
   Eq. (7) (where `ω` is replaced by `σ²`) fails normalization and becomes strictly negative
   everywhere on `(0, π)` at `σ = √(3π)` for EVERY truncation order `L ∈ ℕ`.
5. `solution_pocket_surface_lse_and_energy_sign_audit`: Exact log-sum-exp sandwich bounds for the
   pocket surface descriptor `S(x)`, Lennard-Jones global minimum `e_LJ(σ) = -1` and derivative
   signs, and sign-inconsistency audit across `E_clash ≤ 0` (Eq. 9), `E_LJ` (Appendix D),
   `f = +∇E` (Eq. 11), and Boltzmann likelihood `p ∝ exp(-E)` (Sec. 4.3).
6. `solution_inertia_tensor_psd_and_collinearity_obstruction`: Symmetry, Lagrange quadratic-form
   identity `ωᵀ I_c ω = ∑_i ‖ω × r_i‖² ≥ 0`, exact positive-definiteness ↔ non-collinearity
   characterization, and concrete collinear singularity obstruction (`det I_c = 0`) for Eq. (12).
7. `solution_energy_to_geometry_se3_equivariance`: Exact `SE(3)` invariance of distances, pocket
   surface, and anti-clash potentials, `SO(3)` cross-product equivariance, and exact `SE(3)`
   equivariance of CoM, force, torque, inertia tensor `Q I_c Qᵀ`, and both Energy-to-Geometry
   drifts `f_t^r`, `f_t^R` (Eqs. 11–12).
8. `solution_newton_euler_energy_descent_and_autoregressive`: Rigid-body virtual-work identity,
   guaranteed Lyapunov energy descent (`δE ≤ 0`, strictly `< 0` when force/torque nonzero) under
   physical force `f = -∇E` vs energy ascent (`δE ≥ 0`) under published `f = +∇E`, and exact
   4-angle autoregressive sidechain chain-rule factorization (Eq. 8).
-/

namespace BioProblems.ReDockDiffusionBridgeDocking

open scoped Matrix

/-! ### Theorem 1: Brownian Bridge Exact Moments, Pinning & Doob h-Transform (Eqs. 2 & 4) -/

/-- **Theorem 1** (Eqs. 2 & 4): For any differentiable cumulative variance schedule `β` with
    `β'(t) = σsq(t)` and `β_1 > 0`:
    1. `bridgeMean` solves the exact bridge drift ODE `m_t' = σ_t² (x - m_t) / (β_1 - β_t)` and
       satisfies exact endpoint pinning `m_0 = z_0` (when `β 0 = 0`) and `m_1 = x` (when `β 1 = β_1`).
    2. `bridgeVar` solves the exact variance Riccati ODE `v_t' = -2 (σ_t² / (β_1 - β_t)) v_t + σ_t²`,
       vanishes at both endpoints (`v_0 = 0`, `v_1 = 0`), is nonnegative on `0 ≤ β t ≤ β_1`, and
       attains its sharp global maximum `β_1 / 4` if and only if `β t = β_1 / 2`.
    3. The Euclidean Gaussian transition log-kernel `-(x - z)² / (2 Δβ)` has exact derivative
       `(x - z) / Δβ`, recovering Eq. (2) from Doob's h-transform Eq. (4). -/
theorem solution_brownian_bridge_exact_moments_and_pinning
    (β σsq : ℝ → ℝ) (β1 z0 x t : ℝ)
    (hβ1 : 0 < β1) (hβ0 : β 0 = 0) (hβend : β 1 = β1)
    (hderiv : HasDerivAt β (σsq t) t) (hgap : β1 - β t ≠ 0) :
    HasDerivAt (bridgeMean β β1 z0 x) (bridgeDrift σsq β β1 x (bridgeMean β β1 z0 x t) t) t ∧
    HasDerivAt (bridgeVar β β1) (-2 * (σsq t / (β1 - β t)) * bridgeVar β β1 t + σsq t) t ∧
    bridgeMean β β1 z0 x 0 = z0 ∧
    bridgeMean β β1 z0 x 1 = x ∧
    bridgeVar β β1 0 = 0 ∧
    bridgeVar β β1 1 = 0 ∧
    (0 ≤ β t → β t ≤ β1 →
      0 ≤ bridgeVar β β1 t ∧ bridgeVar β β1 t ≤ β1 / 4 ∧
      (bridgeVar β β1 t = β1 / 4 ↔ β t = β1 / 2)) ∧
    (∀ Δβ z : ℝ, Δβ ≠ 0 → HasDerivAt (gaussLogKernel Δβ x) ((x - z) / Δβ) z) := by
  have hβ1ne : β1 ≠ 0 := ne_of_gt hβ1
  have hm_deriv : HasDerivAt (bridgeMean β β1 z0 x)
      (bridgeDrift σsq β β1 x (bridgeMean β β1 z0 x t) t) t := by
    have hdiv : HasDerivAt (fun u => β u / β1) (σsq t / β1) t := hderiv.div_const β1
    have h1 : HasDerivAt (fun u => (1 - β u / β1) * z0 + (β u / β1) * x)
        ((0 - σsq t / β1) * z0 + (σsq t / β1) * x) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub hdiv).mul_const z0).add (hdiv.mul_const x)
    have heq : (0 - σsq t / β1) * z0 + (σsq t / β1) * x =
        bridgeDrift σsq β β1 x (bridgeMean β β1 z0 x t) t := by
      unfold bridgeDrift bridgeMean
      field_simp [hβ1ne, hgap]
      ring
    rw [← heq]
    exact h1
  have hv_deriv : HasDerivAt (bridgeVar β β1)
      (-2 * (σsq t / (β1 - β t)) * bridgeVar β β1 t + σsq t) t := by
    have hsub : HasDerivAt (fun u => β1 - β u) (0 - σsq t) t :=
      (hasDerivAt_const t β1).sub hderiv
    have hmul : HasDerivAt (fun u => β u * (β1 - β u))
        (σsq t * (β1 - β t) + β t * (0 - σsq t)) t := hderiv.mul hsub
    have hq : HasDerivAt (fun u => β u * (β1 - β u) / β1)
        ((σsq t * (β1 - β t) + β t * (0 - σsq t)) / β1) t := hmul.div_const β1
    have heq : (σsq t * (β1 - β t) + β t * (0 - σsq t)) / β1 =
        -2 * (σsq t / (β1 - β t)) * bridgeVar β β1 t + σsq t := by
      unfold bridgeVar
      field_simp [hβ1ne, hgap]
      ring
    rw [← heq]
    exact hq
  refine ⟨hm_deriv, hv_deriv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bridgeMean, hβ0]
  · simp [bridgeMean, hβend, div_self hβ1ne]
  · simp [bridgeVar, hβ0]
  · simp [bridgeVar, hβend]
  · intro hge hle
    refine ⟨?_, ?_, ?_⟩
    · unfold bridgeVar
      exact div_nonneg (mul_nonneg hge (by linarith)) (le_of_lt hβ1)
    · unfold bridgeVar
      rw [div_le_iff₀ hβ1]
      nlinarith [sq_nonneg (β t - β1 / 2)]
    · unfold bridgeVar
      rw [div_eq_iff hβ1ne]
      constructor
      · intro heq
        have hsq : (β t - β1 / 2) ^ 2 = 0 := by nlinarith
        linarith [sq_eq_zero_iff.mp hsq]
      · intro hmid
        rw [hmid]; ring
  · intro Δβ z hΔβ
    have hsub : HasDerivAt (fun u => x - u) (-1) z := by
      rw [show (-1 : ℝ) = 0 - 1 by ring]
      exact (hasDerivAt_const z x).sub (hasDerivAt_id z)
    have hsq : HasDerivAt (fun u => (x - u) ^ 2) (2 * (x - z) ^ (2 - 1) * (-1)) z :=
      hsub.pow 2
    have hneg : HasDerivAt (fun u => -((x - u) ^ 2) / (2 * Δβ))
        (-(2 * (x - z) ^ (2 - 1) * (-1)) / (2 * Δβ)) z := hsq.neg.div_const (2 * Δβ)
    have heq : -(2 * (x - z) ^ (2 - 1) * (-1)) / (2 * Δβ) = (x - z) / Δβ := by
      norm_num
      field_simp [hΔβ]
    rw [← heq]
    exact hneg

/-! ### Theorem 2: Girsanov / Denoising Score-Matching Optimality (Eq. 3) -/

/-- **Theorem 2** (Eq. 3): For any probability weights `w_k` (`∑_k w_k = 1`) and noise scale `σ ≠ 0`,
    the Girsanov / denoising bridge-matching loss satisfies the exact orthogonal bias–variance
    decomposition around the posterior mean drift `b̄ = posteriorMeanDrift w b`:
    `L(s) = (1/2) ‖(s - b̄)/σ‖² + L(b̄)`.
    Consequently `b̄` is the unique global minimizer of Eq. (3). -/
theorem solution_girsanov_score_matching_optimality {K d : ℕ}
    (w : Fin K → ℝ) (σ : ℝ) (s : Fin d → ℝ) (b : Fin K → Fin d → ℝ)
    (hw : ∑ k : Fin K, w k = 1) (hσ : σ ≠ 0) :
    girsanovLoss w σ s b =
      (1 / 2 : ℝ) * (∑ i : Fin d, ((s i - posteriorMeanDrift w b i) / σ) ^ 2) +
      girsanovLoss w σ (posteriorMeanDrift w b) b ∧
    girsanovLoss w σ (posteriorMeanDrift w b) b ≤ girsanovLoss w σ s b ∧
    (girsanovLoss w σ s b = girsanovLoss w σ (posteriorMeanDrift w b) b ↔
      s = posteriorMeanDrift w b) := by
  set μ := posteriorMeanDrift w b
  have hdecomp : girsanovLoss w σ s b =
      (1 / 2 : ℝ) * (∑ i : Fin d, ((s i - μ i) / σ) ^ 2) + girsanovLoss w σ μ b := by
    unfold girsanovLoss
    rw [← mul_add]
    congr 1
    -- Swap sums and expand (s i - b k i) = (s i - μ i) + (μ i - b k i)
    have hcoord : ∀ i : Fin d,
        (∑ k : Fin K, w k * ((s i - b k i) / σ) ^ 2) =
          ((s i - μ i) / σ) ^ 2 + ∑ k : Fin K, w k * ((μ i - b k i) / σ) ^ 2 := by
      intro i
      have hexp : ∀ k : Fin K,
          w k * ((s i - b k i) / σ) ^ 2 =
            w k * ((s i - μ i) / σ) ^ 2 +
            (2 * ((s i - μ i) / σ ^ 2)) * (w k * (μ i - b k i)) +
            w k * ((μ i - b k i) / σ) ^ 2 := by
        intro k
        field_simp [hσ]
        ring
      simp_rw [hexp, Finset.sum_add_distrib]
      have h1 : (∑ k : Fin K, w k * ((s i - μ i) / σ) ^ 2) = ((s i - μ i) / σ) ^ 2 := by
        rw [← Finset.sum_mul, hw, one_mul]
      have hcross : (∑ k : Fin K, w k * (μ i - b k i)) = 0 := by
        have : (∑ k : Fin K, w k * (μ i - b k i)) =
            (∑ k : Fin K, w k) * μ i - ∑ k : Fin K, w k * b k i := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [this, hw, one_mul]
        exact sub_self (μ i)
      have h2 : (∑ k : Fin K, 2 * ((s i - μ i) / σ ^ 2) * (w k * (μ i - b k i))) = 0 := by
        rw [← Finset.mul_sum, hcross, mul_zero]
      rw [h1, h2, add_zero]
    calc ∑ k : Fin K, w k * ∑ i : Fin d, ((s i - b k i) / σ) ^ 2
        = ∑ k : Fin K, ∑ i : Fin d, w k * ((s i - b k i) / σ) ^ 2 := by
          refine Finset.sum_congr rfl (fun k _ => Finset.mul_sum _ _ _)
      _ = ∑ i : Fin d, ∑ k : Fin K, w k * ((s i - b k i) / σ) ^ 2 := Finset.sum_comm
      _ = ∑ i : Fin d, (((s i - μ i) / σ) ^ 2 + ∑ k : Fin K, w k * ((μ i - b k i) / σ) ^ 2) :=
          Finset.sum_congr rfl (fun i _ => hcoord i)
      _ = (∑ i : Fin d, ((s i - μ i) / σ) ^ 2) +
          ∑ i : Fin d, ∑ k : Fin K, w k * ((μ i - b k i) / σ) ^ 2 := Finset.sum_add_distrib
      _ = (∑ i : Fin d, ((s i - μ i) / σ) ^ 2) +
          ∑ k : Fin K, ∑ i : Fin d, w k * ((μ i - b k i) / σ) ^ 2 := by
          congr 1; exact Finset.sum_comm
      _ = (∑ i : Fin d, ((s i - μ i) / σ) ^ 2) +
          ∑ k : Fin K, w k * ∑ i : Fin d, ((μ i - b k i) / σ) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl (fun k _ => (Finset.mul_sum _ _ _).symm)
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin d, ((s i - μ i) / σ) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  refine ⟨hdecomp, by linarith, ?_⟩
  constructor
  · intro heq
    have hsum0 : ∑ i : Fin d, ((s i - μ i) / σ) ^ 2 = 0 := by linarith
    ext i
    have hterm0 : ((s i - μ i) / σ) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    have hdiv0 : (s i - μ i) / σ = 0 := sq_eq_zero_iff.mp hterm0
    have hsub0 : s i - μ i = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hσ
    linarith
  · intro hs
    rw [hs]

/-! ### Theorem 3: Wrapped Normal Eq. (6) Factor-of-2 Erratum Audit -/

/-- **Theorem 3** (Eq. 6 Erratum Audit): For every integer winding shift `d ∈ ℤ` and variance
    `Δβ = β_T - β_t > 0`, the derivative with respect to `θ_t` of the published Eq. (6)
    wrapped-normal exponent `-(θ - θ_t + 2π d)² / Δβ` is **exact factor 2 larger** than the
    true Gaussian heat-kernel derivative `(θ - θ_t + 2π d) / Δβ`, confirming Eq. (6) omits the
    factor of `2` in the denominator (halving the variance from `β_T - β_t` to `(β_T - β_t)/2`). -/
theorem solution_wrapped_normal_factor_two_erratum (Δβ θ θt dshift : ℝ) (hΔβ : 0 < Δβ) :
    let trueScore := (θ - θt + 2 * Real.pi * dshift) / Δβ
    HasDerivAt (fun u => wrappedNormalLogTermTrue Δβ θ u dshift) trueScore θt ∧
    HasDerivAt (fun u => wrappedNormalLogTermPub Δβ θ u dshift) (2 * trueScore) θt ∧
    wrappedNormalLogTermPub Δβ θ θt dshift = 2 * wrappedNormalLogTermTrue Δβ θ θt dshift := by
  intro trueScore
  have hne : Δβ ≠ 0 := ne_of_gt hΔβ
  have hsub : HasDerivAt (fun u => θ - u + 2 * Real.pi * dshift) (-1) θt := by
    rw [show (-1 : ℝ) = (0 - 1) + 0 by ring]
    exact ((hasDerivAt_const θt θ).sub (hasDerivAt_id θt)).add
      (hasDerivAt_const θt (2 * Real.pi * dshift))
  have hsq : HasDerivAt (fun u => (θ - u + 2 * Real.pi * dshift) ^ 2)
      (2 * (θ - θt + 2 * Real.pi * dshift) ^ (2 - 1) * (-1)) θt := hsub.pow 2
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hsq.neg.div_const (2 * Δβ)
    have heq : -(2 * (θ - θt + 2 * Real.pi * dshift) ^ (2 - 1) * (-1)) / (2 * Δβ) = trueScore := by
      dsimp only [trueScore]; norm_num; field_simp [hne]
    rw [← heq]
    exact h1
  · have h2 := hsq.neg.div_const Δβ
    have heq : -(2 * (θ - θt + 2 * Real.pi * dshift) ^ (2 - 1) * (-1)) / Δβ = 2 * trueScore := by
      dsimp only [trueScore]; norm_num; field_simp [hne]
    rw [← heq]
    exact h2
  · unfold wrappedNormalLogTermPub wrappedNormalLogTermTrue
    field_simp [hne]

/-! ### Theorem 4: `IG_{SO(3)}` Exact Haar Normalization & Eq. (7) Erratum Audit -/

private lemma so3ModeTrue_eq_cos_diff (l : ℕ) (ω : ℝ) :
    so3ModeTrue l ω = (Real.cos ((l : ℝ) * ω) - Real.cos (((l : ℝ) + 1) * ω)) / Real.pi := by
  unfold so3ModeTrue
  have h1 : (l : ℝ) * ω = ((l : ℝ) + 1 / 2) * ω - ω / 2 := by ring
  have h2 : ((l : ℝ) + 1) * ω = ((l : ℝ) + 1 / 2) * ω + ω / 2 := by ring
  rw [h1, h2, Real.cos_sub, Real.cos_add]
  ring

private lemma integral_so3ModeTrue_zero :
    ∫ ω in (0 : ℝ)..Real.pi, so3ModeTrue 0 ω = 1 := by
  have hrew : (fun ω => so3ModeTrue 0 ω) = (fun ω => (1 - Real.cos ω) / Real.pi) := by
    ext ω
    rw [so3ModeTrue_eq_cos_diff]
    simp
  rw [hrew]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun ω => (ω - Real.sin ω) / Real.pi) ((1 - Real.cos x) / Real.pi) x := by
    intro x _
    exact ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).div_const Real.pi
  have hint : IntervalIntegrable (fun ω => (1 - Real.cos ω) / Real.pi) MeasureTheory.volume 0 Real.pi :=
    ((continuous_const.sub Real.continuous_cos).div_const Real.pi).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_pi, Real.sin_zero]

private lemma integral_so3ModeTrue_succ (l : ℕ) :
    ∫ ω in (0 : ℝ)..Real.pi, so3ModeTrue (l + 1) ω = 0 := by
  have hrew : (fun ω => so3ModeTrue (l + 1) ω) =
      (fun ω => (Real.cos (((l + 1 : ℕ) : ℝ) * ω) - Real.cos ((((l + 1 : ℕ) : ℝ) + 1) * ω)) / Real.pi) := by
    ext ω; exact so3ModeTrue_eq_cos_diff (l + 1) ω
  rw [hrew]
  set a : ℝ := ((l + 1 : ℕ) : ℝ)
  set b : ℝ := a + 1
  have ha : a ≠ 0 := by positivity
  have hb : b ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun ω => (Real.sin (a * ω) / a - Real.sin (b * ω) / b) / Real.pi)
        ((Real.cos (a * x) - Real.cos (b * x)) / Real.pi) x := by
    intro x _
    have hda : HasDerivAt (fun ω => Real.sin (a * ω) / a) (Real.cos (a * x)) x := by
      have hmul : HasDerivAt (fun ω => a * ω) a x := by
        simpa using (hasDerivAt_id x).const_mul a
      have hcomp := (Real.hasDerivAt_sin (a * x)).comp x hmul
      have hdiv := hcomp.div_const a
      simpa [mul_div_cancel_right₀ _ ha] using hdiv
    have hdb : HasDerivAt (fun ω => Real.sin (b * ω) / b) (Real.cos (b * x)) x := by
      have hmul : HasDerivAt (fun ω => b * ω) b x := by
        simpa using (hasDerivAt_id x).const_mul b
      have hcomp := (Real.hasDerivAt_sin (b * x)).comp x hmul
      have hdiv := hcomp.div_const b
      simpa [mul_div_cancel_right₀ _ hb] using hdiv
    exact (hda.sub hdb).div_const Real.pi
  have hint : IntervalIntegrable (fun ω => (Real.cos (a * ω) - Real.cos (b * ω)) / Real.pi)
      MeasureTheory.volume 0 Real.pi :=
    (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).div_const Real.pi).intervalIntegrable
      0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin_a : Real.sin (a * Real.pi) = 0 := by
    simpa [a] using Real.sin_nat_mul_pi (l + 1)
  have hsin_b : Real.sin (b * Real.pi) = 0 := by
    have hb_nat : b = ((l + 2 : ℕ) : ℝ) := by simp [b, a]; ring
    rw [hb_nat]
    exact Real.sin_nat_mul_pi (l + 2)
  simp [hsin_a, hsin_b, Real.sin_zero]

private lemma integral_so3ModePub (l : ℕ) (σ : ℝ) :
    ∫ ω in (0 : ℝ)..Real.pi, so3ModePub l σ ω =
      (4 / Real.pi) * Real.sin (((l : ℝ) + 1 / 2) * σ ^ 2) := by
  set c : ℝ := Real.sin (((l : ℝ) + 1 / 2) * σ ^ 2)
  have hrew : (fun ω => so3ModePub l σ ω) = (fun ω => (2 * c / Real.pi) * Real.sin (ω / 2)) := by
    ext ω; unfold so3ModePub; ring
  rw [hrew]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun ω => (-4 * c / Real.pi) * Real.cos (ω / 2))
        ((2 * c / Real.pi) * Real.sin (x / 2)) x := by
    intro x _
    have hhalf : HasDerivAt (fun ω => ω / 2) (1 / 2) x := (hasDerivAt_id x).div_const 2
    have hcos := (Real.hasDerivAt_cos (x / 2)).comp x hhalf
    have hmul := hcos.const_mul (-4 * c / Real.pi)
    have heq : (-4 * c / Real.pi) * (-Real.sin (x / 2) * (1 / 2)) =
        (2 * c / Real.pi) * Real.sin (x / 2) := by ring
    rw [← heq]
    exact hmul
  have hint : IntervalIntegrable (fun ω => (2 * c / Real.pi) * Real.sin (ω / 2))
      MeasureTheory.volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2))).intervalIntegrable
      0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [Real.cos_pi_div_two, zero_div, Real.cos_zero]
  ring

private lemma pub_so3_coeff_neg_at_3pi (L : ℕ) :
    let σ := Real.sqrt (3 * Real.pi)
    (∑ l ∈ Finset.range (L + 1),
      (2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1)) * σ ^ 2 / 2) *
        Real.sin (((l : ℝ) + 1 / 2) * σ ^ 2)) ≤ -(7 / 10 : ℝ) := by
  intro σ
  have hσsq : σ ^ 2 = 3 * Real.pi := Real.sq_sqrt (by positivity)
  rw [Finset.sum_range_succ']
  have hterm0 : (2 * ((0 : ℕ) : ℝ) + 1) * Real.exp (-(((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1)) * σ ^ 2 / 2) *
      Real.sin ((((0 : ℕ) : ℝ) + 1 / 2) * σ ^ 2) = -1 := by
    rw [hσsq]
    simp only [Nat.cast_zero, mul_zero, zero_add, neg_zero, mul_one, one_mul]
    have h0 : (0 : ℝ) * (3 * Real.pi) / 2 = 0 := by ring
    have h3pi2 : (1 / 2 : ℝ) * (3 * Real.pi) = Real.pi / 2 + Real.pi := by ring
    rw [h0, Real.exp_zero, one_mul, h3pi2, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hterm0]
  -- Bound each tail term l = k + 1 by telescoping (3/10) * (1/(k+1) - 1/(k+2))
  have htail : ∀ k : ℕ,
      (2 * ((k + 1 : ℕ) : ℝ) + 1) *
        Real.exp (-(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) * σ ^ 2 / 2) *
        Real.sin ((((k + 1 : ℕ) : ℝ) + 1 / 2) * σ ^ 2) ≤
      (3 / 10 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
    intro k
    set n : ℝ := ((k + 1 : ℕ) : ℝ)
    have hn1 : 1 ≤ n := by
      dsimp only [n]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    have hn0 : 0 < n := by linarith
    have hn10 : 0 < n + 1 := by linarith
    have hsin_le : Real.sin ((n + 1 / 2) * σ ^ 2) ≤ 1 := Real.sin_le_one _
    have hstep1 : (2 * n + 1) * Real.exp (-(n * (n + 1)) * σ ^ 2 / 2) *
        Real.sin ((n + 1 / 2) * σ ^ 2) ≤
        (2 * n + 1) * Real.exp (-(n * (n + 1)) * σ ^ 2 / 2) := by
      have hpos : 0 ≤ (2 * n + 1) * Real.exp (-(n * (n + 1)) * σ ^ 2 / 2) := by positivity
      nlinarith
    have hy_ge : 9 / 4 * (n * (n + 1)) ≤ n * (n + 1) * σ ^ 2 / 4 := by
      rw [hσsq]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith [mul_pos hn0 hn10]
    set y : ℝ := n * (n + 1) * σ ^ 2 / 4
    have hy0 : 0 < y := by
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      dsimp only [y]; rw [hσsq]; positivity
    have hexp_ge : 5 * (n * (n + 1)) ^ 2 ≤ Real.exp (2 * y) := by
      have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have h2 : (1 + y) ^ 2 ≤ Real.exp (2 * y) := by
        rw [two_mul, Real.exp_add, ← sq]
        nlinarith [Real.exp_pos y]
      have h3 : (9 / 4 * (n * (n + 1))) ^ 2 ≤ y ^ 2 := by
        have hnn : 0 ≤ 9 / 4 * (n * (n + 1)) := by positivity
        nlinarith [hy_ge]
      nlinarith [sq_nonneg (n * (n + 1))]
    have hexp_inv : Real.exp (-(n * (n + 1)) * σ ^ 2 / 2) ≤ 1 / (5 * (n * (n + 1)) ^ 2) := by
      have heq_y : -(n * (n + 1)) * σ ^ 2 / 2 = -(2 * y) := by dsimp only [y]; ring
      rw [heq_y, Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hexp_ge
    have hstep2 : (2 * n + 1) * Real.exp (-(n * (n + 1)) * σ ^ 2 / 2) ≤
        (2 * n + 1) / (5 * (n * (n + 1)) ^ 2) := by
      have h2n : 0 ≤ 2 * n + 1 := by linarith
      calc (2 * n + 1) * Real.exp (-(n * (n + 1)) * σ ^ 2 / 2)
          ≤ (2 * n + 1) * (1 / (5 * (n * (n + 1)) ^ 2)) :=
            mul_le_mul_of_nonneg_left hexp_inv h2n
        _ = (2 * n + 1) / (5 * (n * (n + 1)) ^ 2) := by ring
    have hstep3 : (2 * n + 1) / (5 * (n * (n + 1)) ^ 2) ≤
        (3 / 10 : ℝ) * (1 / n - 1 / (n + 1)) := by
      have hden_pos : 0 < 10 * n ^ 2 * (n + 1) ^ 2 := by positivity
      have hdiff : (3 / 10 : ℝ) * (1 / n - 1 / (n + 1)) - (2 * n + 1) / (5 * (n * (n + 1)) ^ 2) =
          (3 * n + 2) * (n - 1) / (10 * n ^ 2 * (n + 1) ^ 2) := by
        field_simp [ne_of_gt hn0, ne_of_gt hn10]
        ring
      have hnum_nn : 0 ≤ (3 * n + 2) * (n - 1) := by nlinarith
      linarith [div_nonneg hnum_nn (le_of_lt hden_pos)]
    have hn2 : ((k + 2 : ℕ) : ℝ) = n + 1 := by simp [n]; ring
    rw [hn2]
    exact hstep1.trans (hstep2.trans hstep3)
  have hsum_tail :
      (∑ k ∈ Finset.range L,
        (2 * ((k + 1 : ℕ) : ℝ) + 1) *
          Real.exp (-(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) * σ ^ 2 / 2) *
          Real.sin ((((k + 1 : ℕ) : ℝ) + 1 / 2) * σ ^ 2)) ≤ 3 / 10 := by
    calc ∑ k ∈ Finset.range L,
            (2 * ((k + 1 : ℕ) : ℝ) + 1) *
              Real.exp (-(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) * σ ^ 2 / 2) *
              Real.sin ((((k + 1 : ℕ) : ℝ) + 1 / 2) * σ ^ 2)
        ≤ ∑ k ∈ Finset.range L, (3 / 10 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) :=
          Finset.sum_le_sum (fun k _ => htail k)
      _ = (3 / 10 : ℝ) * ∑ k ∈ Finset.range L, (1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (3 / 10 : ℝ) * (1 - 1 / ((L + 1 : ℕ) : ℝ)) := by
          congr 1
          induction L with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            simp only [Nat.cast_add, Nat.cast_one]
            ring
      _ ≤ 3 / 10 := by
          have hpos : 0 < (1 : ℝ) / ((L + 1 : ℕ) : ℝ) := by positivity
          linarith
  linarith

/-- **Theorem 4** (Eq. 7 Exact Normalization & Erratum Audit):
    1. On `(0, π)`, the Haar-weighted `SO(3)` character equals the smooth mode `so3ModeTrue l ω`.
    2. `∫_0^π so3ModeTrue 0 ω dω = 1` and `∫_0^π so3ModeTrue (l + 1) ω dω = 0` for all `l`, so
       every `L`-truncated true `IG_{SO(3)}` heat kernel integrates to **exact 1** for every `v`.
    3. For the published Eq. (7) where `ω` in `sin((l + 1/2) ω)` was replaced by `σ²`,
       `∫_0^π so3ModePub l σ ω dω = (4 / π) sin((l + 1/2) σ²)`. At `σ = √(3π)`, for EVERY
       truncation order `L ∈ ℕ`, `so3DensityPubTrunc L (√(3π)) ω < 0` on ALL of `(0, π)` AND its
       integral over `[0, π]` is strictly negative (`≤ -14 / (5π) < 0`), proving Eq. (7) is not a
       valid probability density. -/
theorem solution_so3_heat_kernel_normalization_and_erratum :
    (∀ (l : ℕ) (ω : ℝ), ω ∈ Set.Ioo 0 Real.pi →
      ((1 - Real.cos ω) / Real.pi) * (Real.sin (((l : ℝ) + 1 / 2) * ω) / Real.sin (ω / 2)) =
        so3ModeTrue l ω) ∧
    (∀ (L : ℕ) (v : ℝ), ∫ ω in (0 : ℝ)..Real.pi, so3DensityTrueTrunc L v ω = 1) ∧
    (∀ (l : ℕ) (σ : ℝ),
      ∫ ω in (0 : ℝ)..Real.pi, so3ModePub l σ ω =
        (4 / Real.pi) * Real.sin (((l : ℝ) + 1 / 2) * σ ^ 2)) ∧
    (∀ (L : ℕ) (ω : ℝ), ω ∈ Set.Ioo 0 Real.pi →
      so3DensityPubTrunc L (Real.sqrt (3 * Real.pi)) ω < 0) ∧
    (∀ (L : ℕ),
      ∫ ω in (0 : ℝ)..Real.pi, so3DensityPubTrunc L (Real.sqrt (3 * Real.pi)) ω ≤
        -(14 / (5 * Real.pi))) := by
  refine ⟨?_, ?_, integral_so3ModePub, ?_, ?_⟩
  · intro l ω hω
    have hsin_pos : 0 < Real.sin (ω / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hω.1]) (by linarith [hω.2, Real.pi_pos])
    have hsin_ne : Real.sin (ω / 2) ≠ 0 := ne_of_gt hsin_pos
    have hcos : 1 - Real.cos ω = 2 * Real.sin (ω / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (ω / 2)
      have hsq := Real.sin_sq_add_cos_sq (ω / 2)
      have hmul : 2 * (ω / 2) = ω := by ring
      rw [hmul] at h2
      nlinarith
    unfold so3ModeTrue
    rw [hcos]
    field_simp [hsin_ne]
  · intro L v
    unfold so3DensityTrueTrunc
    have hint : ∀ l ∈ Finset.range (L + 1),
        IntervalIntegrable
          (fun ω => (2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1)) * v / 2) * so3ModeTrue l ω)
          MeasureTheory.volume 0 Real.pi := by
      intro l _
      have hcont : Continuous (so3ModeTrue l) := by
        unfold so3ModeTrue
        fun_prop
      exact (continuous_const.mul hcont).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_finsetSum hint]
    rw [Finset.sum_range_succ']
    have htail0 : ∑ k ∈ Finset.range L,
        ∫ ω in (0 : ℝ)..Real.pi,
          (2 * ((k + 1 : ℕ) : ℝ) + 1) *
            Real.exp (-(((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) + 1)) * v / 2) *
            so3ModeTrue (k + 1) ω = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [intervalIntegral.integral_const_mul, integral_so3ModeTrue_succ k, mul_zero]
    rw [htail0, zero_add, intervalIntegral.integral_const_mul, integral_so3ModeTrue_zero]
    simp
  · intro L ω hω
    have hsin_pos : 0 < Real.sin (ω / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hω.1]) (by linarith [hω.2, Real.pi_pos])
    have hfac_pos : 0 < 2 * Real.sin (ω / 2) / Real.pi := by
      exact div_pos (by linarith) Real.pi_pos
    have hfact : so3DensityPubTrunc L (Real.sqrt (3 * Real.pi)) ω =
        (2 * Real.sin (ω / 2) / Real.pi) *
        ∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) *
            Real.exp (-((l : ℝ) * ((l : ℝ) + 1)) * (Real.sqrt (3 * Real.pi)) ^ 2 / 2) *
            Real.sin (((l : ℝ) + 1 / 2) * (Real.sqrt (3 * Real.pi)) ^ 2) := by
      unfold so3DensityPubTrunc so3ModePub
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
    rw [hfact]
    have hcoeff := pub_so3_coeff_neg_at_3pi L
    nlinarith
  · intro L
    set σ := Real.sqrt (3 * Real.pi)
    unfold so3DensityPubTrunc
    have hint : ∀ l ∈ Finset.range (L + 1),
        IntervalIntegrable
          (fun ω => (2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1)) * σ ^ 2 / 2) * so3ModePub l σ ω)
          MeasureTheory.volume 0 Real.pi := by
      intro l _
      have hcont : Continuous (so3ModePub l σ) := by
        unfold so3ModePub; fun_prop
      exact (continuous_const.mul hcont).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_finsetSum hint]
    have hstep :
        (∑ l ∈ Finset.range (L + 1),
          ∫ ω in (0 : ℝ)..Real.pi,
            (2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1)) * σ ^ 2 / 2) * so3ModePub l σ ω) =
        (4 / Real.pi) *
        ∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1)) * σ ^ 2 / 2) *
            Real.sin (((l : ℝ) + 1 / 2) * σ ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [intervalIntegral.integral_const_mul, integral_so3ModePub l σ]
      ring
    rw [hstep]
    have hcoeff := pub_so3_coeff_neg_at_3pi L
    have h4pi : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    have hmul : (4 / Real.pi) *
        (∑ l ∈ Finset.range (L + 1),
          (2 * (l : ℝ) + 1) * Real.exp (-((l : ℝ) * ((l : ℝ) + 1)) * σ ^ 2 / 2) *
            Real.sin (((l : ℝ) + 1 / 2) * σ ^ 2)) ≤ (4 / Real.pi) * (-(7 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left hcoeff (le_of_lt h4pi)
    have heq : (4 / Real.pi) * (-(7 / 10 : ℝ)) = -(14 / (5 * Real.pi)) := by ring
    linarith

/-! ### Theorem 5: Pocket Surface Log-Sum-Exp Bounds & Interaction Energy Sign Audit -/

/-- **Theorem 5** (Sec. 4.2 Eq. 9, Sec. 4.3, Appendix D):
    1. **Exact Log-Sum-Exp Pocket Surface Sandwich**: For `σ > 0`, `NP ≥ 1`, and minimum squared
       distance `d_min = min_j ‖x - x_P^j‖²`,
       `d_min - σ ln(NP) ≤ S(x) ≤ d_min`.
    2. **Lennard-Jones Equilibrium & Derivative Signs**: For `σ > 0, ℓ > 0`, `e_LJ(ℓ) ≥ -1` with
       unique global minimum `e_LJ(σ) = -1`; exact derivative `e_LJ'(ℓ) = (12/ℓ)((σ/ℓ)⁶ - (σ/ℓ)¹²)`
       is strictly negative for `0 < ℓ < σ` (steric clash) and strictly positive for `ℓ > σ`.
    3. **Published Sign-Inconsistency Audit**: Eq. (9)'s `E_clash ≤ 0` gives Boltzmann factor
       `exp(-E_clash) ≥ 1` (higher likelihood for clashes!), opposite to `E_clash⁺ ≥ 0`, while
       published `f = +∇E` pushes clashing Lennard-Jones atoms (`ℓ < σ`) inward (`e_LJ'(ℓ) < 0`,
       ascent toward `E_LJ → +∞`) and repels `E_clash` outward (`+∂E_clash/∂S = +1 > 0`). -/
theorem solution_pocket_surface_lse_and_energy_sign_audit :
    (∀ {NP : ℕ}, 0 < NP → ∀ (σ : ℝ), 0 < σ → ∀ (xP : Fin NP → Vec3) (x : Vec3)
       (j0 : Fin NP), (∀ j : Fin NP, normSq3 (x - xP j0) ≤ normSq3 (x - xP j)) →
       normSq3 (x - xP j0) - σ * Real.log (NP : ℝ) ≤ pocketSurface σ xP x ∧
       pocketSurface σ xP x ≤ normSq3 (x - xP j0)) ∧
    (∀ (σ ℓ : ℝ), 0 < σ → 0 < ℓ →
       -1 ≤ ljPair σ ℓ ∧
       (ljPair σ ℓ = -1 ↔ ℓ = σ) ∧
       HasDerivAt (ljPair σ) ((12 / ℓ) * ((σ / ℓ) ^ 6 - (σ / ℓ) ^ 12)) ℓ ∧
       (ℓ < σ → (12 / ℓ) * ((σ / ℓ) ^ 6 - (σ / ℓ) ^ 12) < 0) ∧
       (σ < ℓ → 0 < (12 / ℓ) * ((σ / ℓ) ^ 6 - (σ / ℓ) ^ 12))) ∧
    (∀ {NM NP : ℕ} (σ γ : ℝ) (xP : Fin NP → Vec3) (xL : Fin NM → Vec3),
       antiClashPub σ γ xP xL ≤ 0 ∧
       1 ≤ Real.exp (-(antiClashPub σ γ xP xL)) ∧
       0 ≤ antiClashPhysical σ γ xP xL ∧
       Real.exp (-(antiClashPhysical σ γ xP xL)) ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro NP hNP σ hσ xP x j0 hmin
    set Ssum : ℝ := ∑ j : Fin NP, Real.exp (-(normSq3 (x - xP j)) / σ)
    have hterm_pos : ∀ j : Fin NP, 0 < Real.exp (-(normSq3 (x - xP j)) / σ) :=
      fun j => Real.exp_pos _
    have hlow : Real.exp (-(normSq3 (x - xP j0)) / σ) ≤ Ssum :=
      Finset.single_le_sum (fun j _ => le_of_lt (hterm_pos j)) (Finset.mem_univ j0)
    have hhi : Ssum ≤ (NP : ℝ) * Real.exp (-(normSq3 (x - xP j0)) / σ) := by
      calc Ssum ≤ ∑ _j : Fin NP, Real.exp (-(normSq3 (x - xP j0)) / σ) := by
            refine Finset.sum_le_sum (fun j _ => Real.exp_le_exp.mpr ?_)
            exact div_le_div_of_nonneg_right (neg_le_neg (hmin j)) (le_of_lt hσ)
        _ = (NP : ℝ) * Real.exp (-(normSq3 (x - xP j0)) / σ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hSpos : 0 < Ssum := lt_of_lt_of_le (hterm_pos j0) hlow
    have hlog_low : -(normSq3 (x - xP j0)) / σ ≤ Real.log Ssum := by
      have h := Real.log_le_log (hterm_pos j0) hlow
      rwa [Real.log_exp] at h
    have hlog_hi : Real.log Ssum ≤ Real.log (NP : ℝ) + (-(normSq3 (x - xP j0)) / σ) := by
      have h := Real.log_le_log hSpos hhi
      have hNPpos : (0 : ℝ) < (NP : ℝ) := Nat.cast_pos.mpr hNP
      rw [Real.log_mul (ne_of_gt hNPpos) (ne_of_gt (hterm_pos j0)), Real.log_exp] at h
      exact h
    unfold pocketSurface
    change normSq3 (x - xP j0) - σ * Real.log (NP : ℝ) ≤ -σ * Real.log Ssum ∧
      -σ * Real.log Ssum ≤ normSq3 (x - xP j0)
    have hmul_hi : -σ * (Real.log (NP : ℝ) + -(normSq3 (x - xP j0)) / σ) ≤ -σ * Real.log Ssum :=
      mul_le_mul_of_nonpos_left hlog_hi (by linarith)
    have hmul_low : -σ * Real.log Ssum ≤ -σ * (-(normSq3 (x - xP j0)) / σ) :=
      mul_le_mul_of_nonpos_left hlog_low (by linarith)
    have hneσ : σ ≠ 0 := ne_of_gt hσ
    have h1 : -σ * (Real.log (NP : ℝ) + -(normSq3 (x - xP j0)) / σ) =
        normSq3 (x - xP j0) - σ * Real.log (NP : ℝ) := by field_simp [hneσ]; ring
    have h2 : -σ * (-(normSq3 (x - xP j0)) / σ) = normSq3 (x - xP j0) := by field_simp [hneσ]
    exact ⟨h1 ▸ hmul_hi, h2 ▸ hmul_low⟩
  · intro σ ℓ hσ hℓ
    have hℓne : ℓ ≠ 0 := ne_of_gt hℓ
    have hsq_id : ljPair σ ℓ + 1 = ((σ / ℓ) ^ 6 - 1) ^ 2 := by
      unfold ljPair; ring
    have hge : -1 ≤ ljPair σ ℓ := by nlinarith [sq_nonneg ((σ / ℓ) ^ 6 - 1)]
    have heq_iff : ljPair σ ℓ = -1 ↔ ℓ = σ := by
      constructor
      · intro h
        have h0 : ((σ / ℓ) ^ 6 - 1) ^ 2 = 0 := by linarith
        have hpow1 : (σ / ℓ) ^ 6 = 1 := by linarith [sq_eq_zero_iff.mp h0]
        have hratio_pos : 0 < σ / ℓ := div_pos hσ hℓ
        have hratio1 : σ / ℓ = 1 := by
          rcases lt_trichotomy (σ / ℓ) 1 with hlt | heq | hgt
          · have : (σ / ℓ) ^ 6 < 1 ^ 6 := pow_lt_pow_left₀ hlt (le_of_lt hratio_pos) (by norm_num)
            norm_num at this; linarith
          · exact heq
          · have : (1 : ℝ) ^ 6 < (σ / ℓ) ^ 6 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
            norm_num at this; linarith
        have := (div_eq_one_iff_eq hℓne).mp hratio1
        exact this.symm
      · intro h; subst h; simp [ljPair, div_self (ne_of_gt hσ)]; norm_num
    have hderiv : HasDerivAt (ljPair σ) ((12 / ℓ) * ((σ / ℓ) ^ 6 - (σ / ℓ) ^ 12)) ℓ := by
      have hq : HasDerivAt (fun u => σ / u) (-σ / ℓ ^ 2) ℓ := by
        rw [show (fun u : ℝ => σ / u) = fun u => σ * u⁻¹ by ext u; rw [div_eq_mul_inv],
            show -σ / ℓ ^ 2 = σ * -(ℓ ^ 2)⁻¹ by ring]
        exact (hasDerivAt_inv hℓne).const_mul σ
      have h12 : HasDerivAt (fun u => (σ / u) ^ 12) (12 * (σ / ℓ) ^ 11 * (-σ / ℓ ^ 2)) ℓ :=
        hq.pow 12
      have h6 : HasDerivAt (fun u => 2 * (σ / u) ^ 6) (2 * (6 * (σ / ℓ) ^ 5 * (-σ / ℓ ^ 2))) ℓ :=
        (hq.pow 6).const_mul 2
      have hsub := h12.sub h6
      have heq : 12 * (σ / ℓ) ^ 11 * (-σ / ℓ ^ 2) - 2 * (6 * (σ / ℓ) ^ 5 * (-σ / ℓ ^ 2)) =
          (12 / ℓ) * ((σ / ℓ) ^ 6 - (σ / ℓ) ^ 12) := by
        field_simp [hℓne]; ring
      rw [← heq]
      exact hsub
    refine ⟨hge, heq_iff, hderiv, ?_, ?_⟩
    · intro hlt
      have hgt1 : 1 < σ / ℓ := (one_lt_div hℓ).mpr hlt
      have hpow : (1 : ℝ) ^ 6 < (σ / ℓ) ^ 6 := pow_lt_pow_left₀ hgt1 (by norm_num) (by norm_num)
      norm_num at hpow
      have hpos6 : 0 < (σ / ℓ) ^ 6 := by positivity
      have h12 : (σ / ℓ) ^ 6 < (σ / ℓ) ^ 12 := by
        have : (σ / ℓ) ^ 12 = (σ / ℓ) ^ 6 * (σ / ℓ) ^ 6 := by ring
        rw [this]; nlinarith
      have h12ℓ : 0 < 12 / ℓ := div_pos (by norm_num) hℓ
      nlinarith
    · intro hgt
      have hlt1 : σ / ℓ < 1 := (div_lt_one hℓ).mpr hgt
      have hpos : 0 < σ / ℓ := div_pos hσ hℓ
      have hpow : (σ / ℓ) ^ 6 < (1 : ℝ) ^ 6 := pow_lt_pow_left₀ hlt1 (le_of_lt hpos) (by norm_num)
      norm_num at hpow
      have hpos6 : 0 < (σ / ℓ) ^ 6 := by positivity
      have h12 : (σ / ℓ) ^ 12 < (σ / ℓ) ^ 6 := by
        have : (σ / ℓ) ^ 12 = (σ / ℓ) ^ 6 * (σ / ℓ) ^ 6 := by ring
        rw [this]; nlinarith
      have h12ℓ : 0 < 12 / ℓ := div_pos (by norm_num) hℓ
      nlinarith
  · intro NM NP σ γ xP xL
    have hsum_nn : 0 ≤ ∑ i : Fin NM, max 0 (γ - pocketSurface σ xP (xL i)) :=
      Finset.sum_nonneg (fun i _ => le_max_left 0 _)
    refine ⟨by unfold antiClashPub; linarith, ?_, hsum_nn, ?_⟩
    · unfold antiClashPub
      rw [neg_neg]
      exact Real.one_le_exp hsum_nn
    · unfold antiClashPhysical
      exact Real.exp_le_one_iff.mpr (by linarith)

/-! ### Theorem 6: Inertia Tensor PSD, Non-Collinearity Equivalence & Collinear Obstruction -/

private lemma normSq3_nonneg (x : Vec3) : 0 ≤ normSq3 x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma normSq3_eq_zero_iff (x : Vec3) : normSq3 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext a
    have ha : (x a) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp ha
  · intro h; subst h; simp [normSq3]

private lemma lagrange_cross_identity (ω r : Vec3) :
    normSq3 ω * normSq3 r - (dotProduct ω r) ^ 2 = normSq3 (crossProduct ω r) := by
  simp [normSq3, dotProduct, crossProduct, Fin.sum_univ_three]
  ring

/-- **Theorem 6** (Eqs. 10 & 12): For every `N`-atom ligand `xL`:
    1. The moment-of-inertia matrix `I_c(xL)` is symmetric (`I_cᵀ = I_c`).
    2. It satisfies the exact Lagrange quadratic-form identity
       `ωᵀ I_c ω = ∑_i ‖ω × r_i‖² ≥ 0` (positive semidefinite).
    3. `I_c` is strictly positive definite (`∀ ω ≠ 0, 0 < ωᵀ I_c ω`, ensuring invertibility in
       Eq. 12) **if and only if** the relative atom coordinates `{r_i}` are non-collinear
       (`∀ ω ≠ 0, ∃ i, ω × r_i ≠ 0`).
    4. **Unstated Non-Collinearity Obstruction**: For `collinearLigand` (diatomic linear ligand
       along the `x`-axis), `I_c e_1 = 0` and `det I_c = 0`, so Eq. (12)'s `I_c⁻¹ τ_t` is undefined
       without regularization or an explicit non-collinearity hypothesis. -/
theorem solution_inertia_tensor_psd_and_collinearity_obstruction {N : ℕ} (xL : Fin N → Vec3) :
    (inertiaMatrix xL).IsSymm ∧
    (∀ ω : Vec3, dotProduct ω ((inertiaMatrix xL).mulVec ω) =
      ∑ i : Fin N, normSq3 (crossProduct ω (relCoord xL i))) ∧
    (∀ ω : Vec3, 0 ≤ dotProduct ω ((inertiaMatrix xL).mulVec ω)) ∧
    ((∀ ω : Vec3, ω ≠ 0 → 0 < dotProduct ω ((inertiaMatrix xL).mulVec ω)) ↔
      (∀ ω : Vec3, ω ≠ 0 → ∃ i : Fin N, crossProduct ω (relCoord xL i) ≠ 0)) ∧
    ((inertiaMatrix collinearLigand).mulVec ![1, 0, 0] = 0 ∧
      (inertiaMatrix collinearLigand).det = 0) := by
  have hsymm : (inertiaMatrix xL).IsSymm := by
    ext a b
    simp only [Matrix.transpose_apply, inertiaMatrix]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : a = b
    · subst h; ring
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']; ring
  have hquad : ∀ ω : Vec3, dotProduct ω ((inertiaMatrix xL).mulVec ω) =
      ∑ i : Fin N, normSq3 (crossProduct ω (relCoord xL i)) := by
    intro ω
    have hstep : dotProduct ω ((inertiaMatrix xL).mulVec ω) =
        ∑ i : Fin N, (normSq3 ω * normSq3 (relCoord xL i) - (dotProduct ω (relCoord xL i)) ^ 2) := by
      simp only [dotProduct, Matrix.mulVec, inertiaMatrix, normSq3, Fin.sum_univ_three]
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp
      ring
    rw [hstep]
    refine Finset.sum_congr rfl (fun i _ => lagrange_cross_identity ω (relCoord xL i))
  have hpsd : ∀ ω : Vec3, 0 ≤ dotProduct ω ((inertiaMatrix xL).mulVec ω) := by
    intro ω
    rw [hquad ω]
    exact Finset.sum_nonneg (fun i _ => normSq3_nonneg _)
  have hpd_iff : (∀ ω : Vec3, ω ≠ 0 → 0 < dotProduct ω ((inertiaMatrix xL).mulVec ω)) ↔
      (∀ ω : Vec3, ω ≠ 0 → ∃ i : Fin N, crossProduct ω (relCoord xL i) ≠ 0) := by
    constructor
    · intro hpd ω hω
      by_contra hall
      push Not at hall
      have h0 : dotProduct ω ((inertiaMatrix xL).mulVec ω) = 0 := by
        rw [hquad ω]
        exact Finset.sum_eq_zero (fun i _ => by rw [hall i, (normSq3_eq_zero_iff 0).mpr rfl])
      linarith [hpd ω hω]
    · intro hnc ω hω
      rw [hquad ω]
      rcases hnc ω hω with ⟨i0, hi0⟩
      have hpos0 : 0 < normSq3 (crossProduct ω (relCoord xL i0)) :=
        lt_of_le_of_ne (normSq3_nonneg _) (fun h => hi0 ((normSq3_eq_zero_iff _).mp h.symm))
      have hle : normSq3 (crossProduct ω (relCoord xL i0)) ≤
          ∑ i : Fin N, normSq3 (crossProduct ω (relCoord xL i)) :=
        Finset.single_le_sum (f := fun i => normSq3 (crossProduct ω (relCoord xL i)))
          (fun i _ => normSq3_nonneg _) (Finset.mem_univ i0)
      linarith
  have hcol : (inertiaMatrix collinearLigand).mulVec ![1, 0, 0] = 0 ∧
      (inertiaMatrix collinearLigand).det = 0 := by
    have hIc : inertiaMatrix collinearLigand = !![0, 0, 0; 0, 2, 0; 0, 0, 2] := by
      ext a b; fin_cases a <;> fin_cases b <;>
      simp [inertiaMatrix, relCoord, centerOfMass, normSq3, collinearLigand,
        Fin.sum_univ_two, Fin.sum_univ_three] <;> norm_num
    rw [hIc]
    constructor
    · ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · simp [Matrix.det_fin_three]
  exact ⟨hsymm, hquad, hpsd, hpd_iff, hcol⟩

/-! ### Theorem 7: Exact `SE(3)` Invariance & Equivariance of Energy-to-Geometry Mapping -/

private lemma so3_mul_transpose {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsSO3 Q) :
    Q * Qᵀ = 1 :=
  mul_eq_one_comm.mp hQ.1

private lemma so3_normSq3 {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsSO3 Q) (v : Vec3) :
    normSq3 (Q.mulVec v) = normSq3 v := by
  have hdot : ∀ u : Vec3, normSq3 u = dotProduct u u := by
    intro u; simp [normSq3, dotProduct, sq]
  rw [hdot, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hQ.1, Matrix.one_mulVec]

private lemma so3_cross_equivariant {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : IsSO3 Q) (a b : Vec3) :
    crossProduct (Q.mulVec a) (Q.mulVec b) = Q.mulVec (crossProduct a b) := by
  have hQt : Qᵀ.mulVec (crossProduct (Q.mulVec a) (Q.mulVec b)) =
      Q.det • crossProduct a b := by
    ext k
    fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, crossProduct, Matrix.det_fin_three, Fin.sum_univ_three] <;>
    ring
  rw [hQ.2, one_smul] at hQt
  have hmul := congrArg Q.mulVec hQt
  rw [Matrix.mulVec_mulVec, so3_mul_transpose hQ, Matrix.one_mulVec] at hmul
  exact hmul

/-- **Theorem 7** (Eqs. 9–12, Appendix D): For every proper rigid transformation `(Q, t) ∈ SE(3)`
    (`Qᵀ Q = I`, `det Q = +1`):
    1. Pairwise squared distances, pocket surface `S(x)`, published `E_clash`, and physical `E_clash⁺`
       are **strictly `SE(3)`-invariant**.
    2. Cross products are **strictly `SO(3)`-equivariant**: `(Q a) × (Q b) = Q (a × b)`.
    3. For any `N ≥ 1` atom ligand, center of mass transforms as `p_c' = Q p_c + t`, relative
       coordinates as `r_i' = Q r_i`, total force as `F' = Q F`, torque as `τ' = Q τ`, inertia
       tensor by conjugation `I_c' = Q I_c Qᵀ`, and BOTH Newton–Euler Energy-to-Geometry drifts
       (Eq. 12) are **strictly `SE(3)`-equivariant**:
       `f_t^{r'} = Q f_t^r` and `f_t^{R'} = Q f_t^R`. -/
theorem solution_energy_to_geometry_se3_equivariance
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : IsSO3 Q) (t : Vec3) :
    -- (1) SE(3) invariance of distances, pocket surface, and anti-clash potentials
    (∀ x y : Vec3, normSq3 (se3Act Q t x - se3Act Q t y) = normSq3 (x - y)) ∧
    (∀ {NP : ℕ} (σ : ℝ) (xP : Fin NP → Vec3) (x : Vec3),
      pocketSurface σ (fun j => se3Act Q t (xP j)) (se3Act Q t x) = pocketSurface σ xP x) ∧
    (∀ {NM NP : ℕ} (σ γ : ℝ) (xP : Fin NP → Vec3) (xL : Fin NM → Vec3),
      antiClashPub σ γ (fun j => se3Act Q t (xP j)) (fun i => se3Act Q t (xL i)) =
        antiClashPub σ γ xP xL ∧
      antiClashPhysical σ γ (fun j => se3Act Q t (xP j)) (fun i => se3Act Q t (xL i)) =
        antiClashPhysical σ γ xP xL) ∧
    -- (2) SO(3) cross-product equivariance
    (∀ a b : Vec3, crossProduct (Q.mulVec a) (Q.mulVec b) = Q.mulVec (crossProduct a b)) ∧
    -- (3) SE(3) equivariance of CoM, relCoord, force, torque, inertia tensor, and Eq. 12 drifts
    (∀ {N : ℕ}, 0 < N → ∀ (xL f : Fin N → Vec3) (α : ℝ) (IcInv : Matrix (Fin 3) (Fin 3) ℝ),
      centerOfMass (fun i => se3Act Q t (xL i)) = se3Act Q t (centerOfMass xL) ∧
      (∀ i, relCoord (fun j => se3Act Q t (xL j)) i = Q.mulVec (relCoord xL i)) ∧
      totalForce (fun i => Q.mulVec (f i)) = Q.mulVec (totalForce f) ∧
      totalTorque (fun i => se3Act Q t (xL i)) (fun i => Q.mulVec (f i)) =
        Q.mulVec (totalTorque xL f) ∧
      inertiaMatrix (fun i => se3Act Q t (xL i)) = Q * inertiaMatrix xL * Qᵀ ∧
      transDrift α (fun i => Q.mulVec (f i)) = Q.mulVec (transDrift α f) ∧
      rotDrift α (Q * IcInv * Qᵀ) (fun i => se3Act Q t (xL i)) (fun i => Q.mulVec (f i)) =
        Q.mulVec (rotDrift α IcInv xL f)) := by
  have hdist : ∀ x y : Vec3, normSq3 (se3Act Q t x - se3Act Q t y) = normSq3 (x - y) := by
    intro x y
    have hdiff : se3Act Q t x - se3Act Q t y = Q.mulVec (x - y) := by
      unfold se3Act
      rw [Matrix.mulVec_sub]
      ext a; simp
    rw [hdiff, so3_normSq3 hQ]
  have hsurf : ∀ {NP : ℕ} (σ : ℝ) (xP : Fin NP → Vec3) (x : Vec3),
      pocketSurface σ (fun j => se3Act Q t (xP j)) (se3Act Q t x) = pocketSurface σ xP x := by
    intro NP σ xP x
    unfold pocketSurface
    simp_rw [hdist]
  have hclash : ∀ {NM NP : ℕ} (σ γ : ℝ) (xP : Fin NP → Vec3) (xL : Fin NM → Vec3),
      antiClashPub σ γ (fun j => se3Act Q t (xP j)) (fun i => se3Act Q t (xL i)) =
        antiClashPub σ γ xP xL ∧
      antiClashPhysical σ γ (fun j => se3Act Q t (xP j)) (fun i => se3Act Q t (xL i)) =
        antiClashPhysical σ γ xP xL := by
    intro NM NP σ γ xP xL
    constructor
    · unfold antiClashPub; simp_rw [hsurf]
    · unfold antiClashPhysical; simp_rw [hsurf]
  refine ⟨hdist, hsurf, hclash, so3_cross_equivariant hQ, ?_⟩
  intro N hN xL f α IcInv
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hcom : centerOfMass (fun i => se3Act Q t (xL i)) = se3Act Q t (centerOfMass xL) := by
    ext a
    simp only [centerOfMass, se3Act, Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [add_div, mul_div_cancel_left₀ (t a) hNne]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  have hrel : ∀ i, relCoord (fun j => se3Act Q t (xL j)) i = Q.mulVec (relCoord xL i) := by
    intro i
    unfold relCoord
    rw [hcom]
    unfold se3Act
    rw [Matrix.mulVec_sub]
    ext a; simp
  have hforce : totalForce (fun i => Q.mulVec (f i)) = Q.mulVec (totalForce f) := by
    ext a
    simp only [totalForce, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => (Finset.mul_sum _ _ _).symm)
  have htorque : totalTorque (fun i => se3Act Q t (xL i)) (fun i => Q.mulVec (f i)) =
      Q.mulVec (totalTorque xL f) := by
    ext a
    simp only [totalTorque]
    simp_rw [hrel, so3_cross_equivariant hQ]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ => (Finset.mul_sum _ _ _).symm)
  have hinertia : inertiaMatrix (fun i => se3Act Q t (xL i)) = Q * inertiaMatrix xL * Qᵀ := by
    have hQQt := so3_mul_transpose hQ
    let atomI : Vec3 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun r => Matrix.of (fun a b => (if a = b then normSq3 r else 0) - r a * r b)
    have hatom_conj : ∀ r : Vec3, atomI (Q.mulVec r) = Q * atomI r * Qᵀ := by
      intro r
      ext a b
      have hqab : (Q * Qᵀ) a b = if a = b then 1 else 0 := by
        rw [hQQt]; simp [Matrix.one_apply]
      have hqexp : Q a 0 * Q b 0 + Q a 1 * Q b 1 + Q a 2 * Q b 2 = if a = b then 1 else 0 := by
        simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] using hqab
      have hnorm : normSq3 (Q.mulVec r) = normSq3 r := so3_normSq3 hQ r
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, atomI, Matrix.of_apply, hnorm]
      simp only [↓reduceIte, zero_sub,
        show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide,
        show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide,
        show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide]
      have hlin :
          (Q a 0 * (normSq3 r - r 0 * r 0) + Q a 1 * -(r 1 * r 0) + Q a 2 * -(r 2 * r 0)) * Q b 0 +
          (Q a 0 * -(r 0 * r 1) + Q a 1 * (normSq3 r - r 1 * r 1) + Q a 2 * -(r 2 * r 1)) * Q b 1 +
          (Q a 0 * -(r 0 * r 2) + Q a 1 * -(r 1 * r 2) + Q a 2 * (normSq3 r - r 2 * r 2)) * Q b 2 =
          normSq3 r * (Q a 0 * Q b 0 + Q a 1 * Q b 1 + Q a 2 * Q b 2) -
          (Q a 0 * r 0 + Q a 1 * r 1 + Q a 2 * r 2) * (Q b 0 * r 0 + Q b 1 * r 1 + Q b 2 * r 2) := by
        ring
      rw [hlin, hqexp]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    have hsum_eq : ∀ y : Fin N → Vec3, inertiaMatrix y = ∑ i : Fin N, atomI (relCoord y i) := by
      intro y; ext a b
      rw [Matrix.sum_apply]
      simp [inertiaMatrix, atomI]
    rw [hsum_eq, hsum_eq]
    simp_rw [hrel, hatom_conj]
    rw [Matrix.mul_sum, Matrix.sum_mul]
  have htrans : transDrift α (fun i => Q.mulVec (f i)) = Q.mulVec (transDrift α f) := by
    ext a
    simp only [transDrift, hforce, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  have hrot : rotDrift α (Q * IcInv * Qᵀ) (fun i => se3Act Q t (xL i)) (fun i => Q.mulVec (f i)) =
      Q.mulVec (rotDrift α IcInv xL f) := by
    have hmul : (Q * IcInv * Qᵀ).mulVec (Q.mulVec (totalTorque xL f)) =
        Q.mulVec (IcInv.mulVec (totalTorque xL f)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc Q IcInv Qᵀ, Matrix.mul_assoc Q (IcInv * Qᵀ) Q,
          Matrix.mul_assoc IcInv Qᵀ Q, hQ.1, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    ext a
    change α * ((Q * IcInv * Qᵀ).mulVec (totalTorque (fun i => se3Act Q t (xL i))
      (fun i => Q.mulVec (f i)))) a = (Q.mulVec (rotDrift α IcInv xL f)) a
    rw [htorque, hmul]
    simp only [rotDrift, Matrix.mulVec, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => by ring)
  exact ⟨hcom, hrel, hforce, htorque, hinertia, htrans, hrot⟩

/-! ### Theorem 8: Newton–Euler Energy Descent vs Ascent & Autoregressive Sidechain Chain Rule -/

private lemma scalar_triple_shift (g ω r : Vec3) :
    dotProduct g (crossProduct ω r) = dotProduct (crossProduct r g) ω := by
  simp [dotProduct, crossProduct, Fin.sum_univ_three]
  ring

/-- **Theorem 8** (Eqs. 8 & 12):
    1. **Exact Rigid-Body Virtual-Work Identity**: For any energy gradients `g_i = ∇_{x_i} E`,
       `δE = ∑_i g_i · (v + ω × r_i) = (∑_i g_i) · v + (∑_i r_i × g_i) · ω`.
    2. **Lyapunov Energy Descent vs Published-Sign Ascent**: For `N ≥ 1`, `α > 0`, and any angular
       velocity `ω_0` solving `I_c ω_0 = τ_phys = totalTorque xL (-g)`:
       - Under the physically corrected force `f_phys = -g`, the Eq. (12) drift
         `(v, ω) = (transDrift α f_phys, α • ω_0)` satisfies
         `δE = -α (‖F_phys‖² / N + ω_0ᵀ I_c ω_0) ≤ 0` (guaranteed **energy descent**, strictly `< 0`
         whenever `F_phys ≠ 0` or `ω_0ᵀ I_c ω_0 > 0`).
       - Under the paper's missing-minus-sign force `f_pub = +g`, Eq. (12) yields
         `δE = +α (‖F_pub‖² / N + ω_0ᵀ I_c ω_0) ≥ 0` (strict **energy ascent**!).
    3. **Autoregressive Sidechain Chain Rule (Eq. 8)**: For any strictly positive joint probability
       mass function `p` over four finite discrete sidechain torsion spaces `(χ_1, χ_2, χ_3, χ_4)`,
       the sequential conditional factorization `p(a_1) p(a_2|a_1) p(a_3|a_1,a_2) p(a_4|a_1,a_2,a_3)`
       reproduces `p(a_1, a_2, a_3, a_4)` identically and every conditional sums to `1`. -/
theorem solution_newton_euler_energy_descent_and_autoregressive :
    (∀ {N : ℕ} (g xL : Fin N → Vec3) (v ω : Vec3),
      firstOrderEnergyChange g xL v ω =
        dotProduct (totalForce g) v + dotProduct (totalTorque xL g) ω) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (g xL : Fin N → Vec3) (α : ℝ), 0 < α → ∀ (ω0 : Vec3),
      (inertiaMatrix xL).mulVec ω0 = totalTorque xL (fun i => -(g i)) →
      let fPhys := fun i => -(g i)
      let δE_phys := firstOrderEnergyChange g xL (transDrift α fPhys) (α • ω0)
      let δE_pub := firstOrderEnergyChange g xL (transDrift α g) (α • (-ω0))
      δE_phys = -α * (normSq3 (totalForce fPhys) / (N : ℝ) +
          dotProduct ω0 ((inertiaMatrix xL).mulVec ω0)) ∧
      δE_phys ≤ 0 ∧
      δE_pub = α * (normSq3 (totalForce g) / (N : ℝ) +
          dotProduct ω0 ((inertiaMatrix xL).mulVec ω0)) ∧
      0 ≤ δE_pub ∧
      ((totalForce fPhys ≠ 0 ∨ 0 < dotProduct ω0 ((inertiaMatrix xL).mulVec ω0)) →
        δE_phys < 0 ∧ 0 < δE_pub)) ∧
    (∀ {A1 A2 A3 A4 : Type} [Fintype A1] [Fintype A2] [Fintype A3] [Fintype A4]
       (p : A1 → A2 → A3 → A4 → ℝ),
       (∀ a1 a2 a3 a4, 0 < p a1 a2 a3 a4) →
       let p123 := fun a1 a2 a3 => ∑ a4 : A4, p a1 a2 a3 a4
       let p12 := fun a1 a2 => ∑ a3 : A3, p123 a1 a2 a3
       let p1 := fun a1 => ∑ a2 : A2, p12 a1 a2
       (∀ a1 a2 a3 a4,
         p a1 a2 a3 a4 =
           p1 a1 * (p12 a1 a2 / p1 a1) * (p123 a1 a2 a3 / p12 a1 a2) *
             (p a1 a2 a3 a4 / p123 a1 a2 a3)) ∧
       (∀ a1 a2 a3, Nonempty A4 → ∑ a4 : A4, (p a1 a2 a3 a4 / p123 a1 a2 a3) = 1)) := by
  have hvw : ∀ {N : ℕ} (g xL : Fin N → Vec3) (v ω : Vec3),
      firstOrderEnergyChange g xL v ω =
        dotProduct (totalForce g) v + dotProduct (totalTorque xL g) ω := by
    intro N g xL v ω
    unfold firstOrderEnergyChange
    have hsplit : ∀ i : Fin N,
        dotProduct (g i) (v + crossProduct ω (relCoord xL i)) =
          dotProduct (g i) v + dotProduct (crossProduct (relCoord xL i) (g i)) ω := by
      intro i
      rw [dotProduct_add, scalar_triple_shift]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · simp only [dotProduct, totalForce, Finset.sum_mul]
      exact Finset.sum_comm
    · simp only [dotProduct, totalTorque, Finset.sum_mul]
      exact Finset.sum_comm
  refine ⟨hvw, ?_, ?_⟩
  · intro N hN g xL α hα ω0 hω0 fPhys δE_phys δE_pub
    have hFneg : totalForce fPhys = -(totalForce g) := by
      ext a; simp [totalForce, fPhys, Finset.sum_neg_distrib]
    have hTneg : totalTorque xL fPhys = -(totalTorque xL g) := by
      ext a; simp [totalTorque, fPhys, map_neg, Finset.sum_neg_distrib]
    have hFnorm : normSq3 (totalForce fPhys) = normSq3 (totalForce g) := by
      rw [hFneg]; simp [normSq3]
    have hdot_norm : ∀ u : Vec3, dotProduct u u = normSq3 u := by
      intro u; simp [dotProduct, normSq3, sq]
    have hphys_eq : δE_phys = -α * (normSq3 (totalForce fPhys) / (N : ℝ) +
        dotProduct ω0 ((inertiaMatrix xL).mulVec ω0)) := by
      dsimp only [δE_phys]
      rw [hvw g xL (transDrift α fPhys) (α • ω0)]
      have h1 : dotProduct (totalForce g) (transDrift α fPhys) =
          -α * (normSq3 (totalForce fPhys) / (N : ℝ)) := by
        have hg : totalForce g = -(totalForce fPhys) := by rw [hFneg, neg_neg]
        rw [hg]
        simp only [dotProduct, transDrift, Pi.neg_apply, normSq3]
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      have h2 : dotProduct (totalTorque xL g) (α • ω0) =
          -α * dotProduct ω0 ((inertiaMatrix xL).mulVec ω0) := by
        have ht : totalTorque xL g = -((inertiaMatrix xL).mulVec ω0) := by
          rw [hω0, hTneg, neg_neg]
        rw [ht, neg_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm]
        ring
      rw [h1, h2]; ring
    have hpub_eq : δE_pub = α * (normSq3 (totalForce g) / (N : ℝ) +
        dotProduct ω0 ((inertiaMatrix xL).mulVec ω0)) := by
      dsimp only [δE_pub]
      rw [hvw g xL (transDrift α g) (α • (-ω0))]
      have h1 : dotProduct (totalForce g) (transDrift α g) =
          α * (normSq3 (totalForce g) / (N : ℝ)) := by
        simp only [dotProduct, transDrift, normSq3]
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => by ring)
      have h2 : dotProduct (totalTorque xL g) (α • (-ω0)) =
          α * dotProduct ω0 ((inertiaMatrix xL).mulVec ω0) := by
        have ht : totalTorque xL g = -((inertiaMatrix xL).mulVec ω0) := by
          rw [hω0, hTneg, neg_neg]
        rw [ht, neg_dotProduct, dotProduct_smul, dotProduct_neg, smul_eq_mul, dotProduct_comm]
        ring
      rw [h1, h2]; ring
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hIc_nn : 0 ≤ dotProduct ω0 ((inertiaMatrix xL).mulVec ω0) :=
      (solution_inertia_tensor_psd_and_collinearity_obstruction xL).2.2.1 ω0
    have hF_nn : 0 ≤ normSq3 (totalForce fPhys) / (N : ℝ) :=
      div_nonneg (normSq3_nonneg _) (le_of_lt hNpos)
    refine ⟨hphys_eq, ?_, hpub_eq, ?_, ?_⟩
    · rw [hphys_eq]; nlinarith
    · rw [hpub_eq, ← hFnorm]; nlinarith
    · intro hor
      have hpos : 0 < normSq3 (totalForce fPhys) / (N : ℝ) +
          dotProduct ω0 ((inertiaMatrix xL).mulVec ω0) := by
        rcases hor with hFne | hIpos
        · have hFnpos : 0 < normSq3 (totalForce fPhys) :=
            lt_of_le_of_ne (normSq3_nonneg _) (fun h => hFne ((normSq3_eq_zero_iff _).mp h.symm))
          have := div_pos hFnpos hNpos
          linarith
        · linarith
      rw [hphys_eq, hpub_eq, ← hFnorm]
      exact ⟨by nlinarith, by nlinarith⟩
  · intro A1 A2 A3 A4 _ _ _ _ p hp p123 p12 p1
    constructor
    · intro a1 a2 a3 a4
      have hp123_pos : 0 < p123 a1 a2 a3 :=
        lt_of_lt_of_le (hp a1 a2 a3 a4)
          (Finset.single_le_sum (fun x _ => le_of_lt (hp a1 a2 a3 x)) (Finset.mem_univ a4))
      have hp12_pos : 0 < p12 a1 a2 :=
        lt_of_lt_of_le hp123_pos
          (Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun y _ => le_of_lt (hp a1 a2 x y)))
            (Finset.mem_univ a3))
      have hp1_pos : 0 < p1 a1 :=
        lt_of_lt_of_le hp12_pos
          (Finset.single_le_sum (fun x _ => Finset.sum_nonneg (fun y _ =>
            Finset.sum_nonneg (fun z _ => le_of_lt (hp a1 x y z)))) (Finset.mem_univ a2))
      have h1ne : p1 a1 ≠ 0 := ne_of_gt hp1_pos
      have h12ne : p12 a1 a2 ≠ 0 := ne_of_gt hp12_pos
      have h123ne : p123 a1 a2 a3 ≠ 0 := ne_of_gt hp123_pos
      field_simp [h1ne, h12ne, h123ne]
    · intro a1 a2 a3 ⟨a4₀⟩
      have hp123_pos : 0 < p123 a1 a2 a3 :=
        lt_of_lt_of_le (hp a1 a2 a3 a4₀)
          (Finset.single_le_sum (fun x _ => le_of_lt (hp a1 a2 a3 x)) (Finset.mem_univ a4₀))
      rw [← Finset.sum_div, div_self (ne_of_gt hp123_pos)]

end BioProblems.ReDockDiffusionBridgeDocking
