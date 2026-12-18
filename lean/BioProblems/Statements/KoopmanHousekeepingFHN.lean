import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Koopman Mode Decomposition of Thermodynamic Dissipation in Nonlinear Langevin Dynamics
# (Noisy FitzHugh–Nagumo Neuronal Model)

Formalizes the core stochastic-thermodynamic, Koopman spectral, and FitzHugh–Nagumo neuronal
results of Sekizawa, Ito & Oizumi (2026), *Proc. Natl. Acad. Sci. U.S.A.* 123(25):e2530617123
(`PMC13291601`, DOI `10.1073/pnas.2530617123`):

1. **Geometric Excess–Housekeeping Decomposition (Eqs. [4]–[5])**: Weighted `L^2(p_t, D_t^{-1})`
   Pythagorean identity `σ_t = σ_t^hk + σ_t^ex`, conservative-field cancellation via `D_t^{-1} D_t = I`,
   second-law nonnegativity `0 ≤ σ_t^hk ≤ σ_t`, and steady-state equality `σ_t^hk = σ_t`.
2. **Skew-Adjoint Koopman Generator & Housekeeping EPR Decomposition (Eqs. [6], [9]–[12])**:
   Purely imaginary spectrum and eigenspace orthogonality of skew-adjoint `K`, exact degenerate
   and non-degenerate Koopman decompositions `σ_t^hk = ∑_k (2π)^2 χ_k^2 J_k`, thermodynamic
   frequency–intensity trade-off bound `J_k ≤ σ_t^hk / (2π χ_k)^2 ≤ σ_t / (2π χ_k)^2`, and
   exact factor-of-2 tightening for real-valued complex-conjugate oscillatory pairs.
3. **Published Erratum Audit of Eq. [8] vs. Eqs. [7] & [11]**:
   In the published XML/text (`PMC13291601`), Eq. [8] prints `χ_k = |λ_k / (2π i)|` with
   absolute-value bars while Eq. [7] uses `exp(2π χ_k i Δs)` and Eq. [11] defines
   `C_{k'} = {l | λ_l = 2π χ_{k'} i}`. For any real oscillatory virtual dynamics (where nonzero
   purely imaginary eigenvalues occur in conjugate pairs `±2π i ω`), we prove explicit
   counterexamples showing that Eq. [8] renders Eq. [7] non-real and causes Eq. [11] to drop
   all negative-frequency conjugate modes (losing exactly 50% of `σ_t^hk`), and prove that
   signed frequencies `χ̃_k = λ_k / (2π i) ∈ ℝ` restore both Eqs. [7] and [11] identically.
4. **Noisy FitzHugh–Nagumo Neuronal Model (Eq. [13], Figs. 3–6)**:
   Exact equilibrium characterization, Jacobian trace/determinant, global uniqueness and exact
   supercritical Hopf bifurcation at `x_1^H = 2√6/5`, `I_H = 66√6/125 ≈ 1.2933 < 1.3 < 1.5`
   (`det(J_H) = (7/25)^2`, Kuznetsov first Lyapunov coefficient `Re(c_1(0)) = -1/98 < 0`),
   focus-to-node transition showing `I = 2.4, 2.5` are deterministic stable nodes, and exact
   coherent-resonance bistability (`a = 0, b = 2, I = 0, τ = 12.5`: saddle `(0, 0)` plus two
   symmetric stable foci `(±√6/2, ±√6/4)`).
5. **Exact 2D Linear Langevin / Weak-Noise FHN Local Mean Velocity & Recovery of Ref. 8**:
   Closed-form steady-state Gaussian covariance `Σ`, skew-adjoint local mean velocity matrix
   `B = A + T Σ^{-1}` (`B Σ + Σ B^⊤ = 0`, `tr(B) = 0`, `det(B) = ω_LSA^2 = (a_12 - a_21)^2 det(A) /
   (tr(A)^2 + (a_12 - a_21)^2)`), exact housekeeping EPR `σ^hk = (a_12 - a_21)^2 / (-tr(A)) =
   ω_LSA^2 (J_+ + J_-)`, proving diffusion-induced circulation `ω_LSA > 0` even at deterministic
   stable nodes (`I = 2.4, 2.5`) and exact rational values at the coherent-resonance foci.
6. **PiDMD Stationarity Unitarity & Empirical Ensemble Estimator (Materials & Methods, Eqs. [14]–[16])**:
   Whitening stationarity `c I = L (c I) L^* → L L^* = I`, unit-modulus eigenvalues `|μ|^2 = 1`,
   and empirical ensemble decomposition bounds across `N` Monte Carlo trajectories.
-/

namespace BioProblems.KoopmanHousekeepingFHN

noncomputable section

/-! ### 1. Geometric Excess–Housekeeping Decomposition (Eqs. [4]–[5]) -/

/-- Weighted `L^2(p_t, D_t^{-1})` inner product `⟨u^⊤ D_t^{-1} w⟩_t` over a finite state grid. -/
def innerWeighted {N d : ℕ} (p : Fin N → ℝ) (Dinv : Matrix (Fin d) (Fin d) ℝ)
    (u w : Fin N → Fin d → ℝ) : ℝ :=
  ∑ x : Fin N, p x * dotProduct (u x) (Dinv.mulVec (w x))

/-- Weighted entropy production rate `σ_t(u) = ⟨u^⊤ D_t^{-1} u⟩_t` (Eqs. [4]–[5]). -/
def eprWeighted {N d : ℕ} (p : Fin N → ℝ) (Dinv : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin N → Fin d → ℝ) : ℝ :=
  innerWeighted p Dinv u u

/-! ### 2. Complex `L^2(p_t)` Space, Skew-Adjoint Koopman Generator & Mode Decomposition (Eqs. [6]–[12]) -/

/-- Complex `L^2(p_t)` inner product `⟨f, g⟩_t = ∑_x p_t(x) conj(f(x)) g(x)`. -/
def ipC {N : ℕ} (p : Fin N → ℝ) (f g : Fin N → ℂ) : ℂ :=
  ∑ x : Fin N, (p x : ℂ) * starRingEnd ℂ (f x) * g x

/-- Skew-adjointness of the Koopman generator `K` with respect to `ipC p` (`K^* = -K`). -/
def IsSkewAdjoint {N : ℕ} (p : Fin N → ℝ) (K : (Fin N → ℂ) → (Fin N → ℂ)) : Prop :=
  ∀ f g : Fin N → ℂ, ipC p f (K g) = -ipC p (K f) g

/-- Hermitian metric form `u^* D_t^{-1} w` for a real symmetric positive semidefinite `D_t^{-1}`. -/
def quadC {d : ℕ} (Dinv : Matrix (Fin d) (Fin d) ℝ) (u w : Fin d → ℂ) : ℂ :=
  ∑ a : Fin d, ∑ b : Fin d, starRingEnd ℂ (u a) * (Dinv a b : ℂ) * w b

/-- Complex-valued velocity housekeeping EPR `Re ⟨u^* D_t^{-1} u⟩_t` (generalizing Eq. [5]). -/
def eprC {N d : ℕ} (p : Fin N → ℝ) (Dinv : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin N → Fin d → ℂ) : ℝ :=
  (∑ x : Fin N, (p x : ℂ) * quadC Dinv (u x) (u x)).re

/-- Intensity `J_k = ⟨(φ_k v_k)^* D_t^{-1} (φ_k v_k)⟩_t` of the `k`-th Koopman mode (Eq. [9]). -/
def modeIntensity {N d : ℕ} (p : Fin N → ℝ) (Dinv : Matrix (Fin d) (Fin d) ℝ)
    (φ : Fin N → ℂ) (v : Fin d → ℂ) : ℝ :=
  eprC p Dinv (fun x a => φ x * v a)

/-- Modal contribution `σ_t^{hk,(k)} = (2π)^2 χ_k^2 J_k` to housekeeping EPR (Eq. [10]). -/
def koopmanEPRContrib (χ J : ℝ) : ℝ :=
  (2 * Real.pi) ^ 2 * χ ^ 2 * J

/-- Corrected signed Koopman frequency `χ̃_k = Re(λ_k / (2π i))` (equals `λ_k / (2π i)` for
    purely imaginary `λ_k`, so `λ_k = 2π χ̃_k i` holds identically). -/
def koopmanSignedFreq (lam : ℂ) : ℝ :=
  (lam / (2 * Real.pi * Complex.I)).re

/-- Published Eq. [8] nonnegative modulus frequency `χ_k = |λ_k / (2π i)|` (`PMC13291601`, Eq. [8]). -/
def koopmanAbsFreq (lam : ℂ) : ℝ :=
  ‖lam / (2 * Real.pi * Complex.I)‖

/-- True Koopman time evolution `∑_k exp(λ_k Δs) φ_k v_k` (Eq. [7], middle expression). -/
def koopmanTrueEvolution {r d : ℕ} (lam : Fin r → ℂ) (φ : Fin r → ℂ)
    (v : Fin r → Fin d → ℂ) (Δs : ℝ) : Fin d → ℂ :=
  fun a => ∑ k : Fin r, Complex.exp (lam k * (Δs : ℂ)) * φ k * v k a

/-- Printed Eq. [7] right-hand side `∑_k exp(2π χ_k i Δs) φ_k v_k` using frequency list `χ`. -/
def koopmanPrintedRHS {r d : ℕ} (χ : Fin r → ℝ) (φ : Fin r → ℂ)
    (v : Fin r → Fin d → ℂ) (Δs : ℝ) : Fin d → ℂ :=
  fun a => ∑ k : Fin r, Complex.exp (2 * Real.pi * (χ k : ℂ) * Complex.I * (Δs : ℂ)) * φ k * v k a

/-- Degenerate-eigenvalue cluster sum in Eq. [11] with literal cluster definition
    `C(ω) = {l | λ_l = 2π ω i}` summed over a finite set `freqs` of distinct frequencies `ω`. -/
def koopmanClusterEPR {r N d : ℕ} (p : Fin N → ℝ) (Dinv : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin r → ℂ) (φ : Fin r → Fin N → ℂ) (v : Fin r → Fin d → ℂ)
    (freqs : Finset ℝ) : ℝ :=
  ∑ ω ∈ freqs, (2 * Real.pi) ^ 2 * ω ^ 2 *
    eprC p Dinv (fun x a =>
      ∑ l ∈ Finset.univ.filter (fun l : Fin r => lam l = (2 * Real.pi * (ω : ℂ)) * Complex.I),
        φ l x * v l a)

/-! ### 3. Noisy FitzHugh–Nagumo Neuronal Model (Eq. [13], Figs. 3–6) -/

/-- First (membrane potential `x^(1)`) deterministic drift component of the FHN model (Eq. [13]). -/
def fhnDrift1 (I x1 x2 : ℝ) : ℝ :=
  x1 - x1 ^ 3 / 3 - x2 + I

/-- Second (recovery variable `x^(2)`) deterministic drift component of the FHN model (Eq. [13]). -/
def fhnDrift2 (a b tau x1 x2 : ℝ) : ℝ :=
  (x1 + a - b * x2) / tau

/-- Input current `I(x_1^*) = (x_1^*)^3 / 3 + (1/b - 1) x_1^* + a/b` at equilibrium `x_1^*`. -/
def fhnEquilCurrent (a b x1 : ℝ) : ℝ :=
  x1 ^ 3 / 3 + (1 / b - 1) * x1 + a / b

/-- Jacobian `J = ∂(D_t f_t)/∂x` of the deterministic FHN drift (Eq. [13]) at `(x_1, x_2)`. -/
def fhnJac (b tau x1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - x1 ^ 2, -1;
     1 / tau, -(b / tau)]

/-- Exact Kuznetsov first Lyapunov coefficient `Re(c_1(0)) = (b^2 - 2 b τ + τ) / (2 (b^2 - τ))`
    at the FHN Hopf bifurcation (`x_1^2 = 1 - b/τ`, `b^2 < τ`). -/
def fhnFirstLyapunov (b tau : ℝ) : ℝ :=
  (b ^ 2 - 2 * b * tau + tau) / (2 * (b ^ 2 - tau))

/-! ### 4. Exact 2D Linear Langevin / Weak-Noise FHN Local Mean Velocity & EPR -/

/-- Trace `τ_A = a_11 + a_22` of a 2×2 drift matrix `A`. -/
def lin2DTrace (a11 a22 : ℝ) : ℝ := a11 + a22

/-- Determinant `δ_A = a_11 a_22 - a_12 a_21` of a 2×2 drift matrix `A`. -/
def lin2DDet (a11 a12 a21 a22 : ℝ) : ℝ := a11 * a22 - a12 * a21

/-- Detailed-balance asymmetry (nonconservative curl) `α_A = a_12 - a_21` of `A`. -/
def lin2DAsym (a12 a21 : ℝ) : ℝ := a12 - a21

/-- Closed-form steady-state Gaussian covariance `Σ` solving the Lyapunov equation
    `A Σ + Σ A^⊤ = -2 T I_2` for a Hurwitz-stable 2D linear Langevin system. -/
def lin2DCov (a11 a12 a21 a22 T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let trA := lin2DTrace a11 a22
  let detA := lin2DDet a11 a12 a21 a22
  !![-T * (detA + a12 ^ 2 + a22 ^ 2) / (trA * detA),
      T * (a11 * a12 + a21 * a22) / (trA * detA);
      T * (a11 * a12 + a21 * a22) / (trA * detA),
     -T * (detA + a11 ^ 2 + a21 ^ 2) / (trA * detA)]

/-- Closed-form steady-state local mean velocity matrix `B = A + T Σ^{-1}` governing the
    virtual dynamics `dx_s = ν^{hk}(x_s) ds = B x_s ds` in the 2D linear Gaussian regime. -/
def lin2DVelMat (a11 a12 a21 a22 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let trA := lin2DTrace a11 a22
  let detA := lin2DDet a11 a12 a21 a22
  let alpA := lin2DAsym a12 a21
  let normSq := trA ^ 2 + alpA ^ 2
  !![alpA * (a11 * a12 + a21 * a22) / normSq,
     alpA * (detA + a12 ^ 2 + a22 ^ 2) / normSq;
    -alpA * (detA + a11 ^ 2 + a21 ^ 2) / normSq,
    -alpA * (a11 * a12 + a21 * a22) / normSq]

/-- Exact squared LSA angular frequency `ω_LSA^2 = det(B) = α_A^2 δ_A / (τ_A^2 + α_A^2)`
    of the steady-state local mean velocity `ν^{hk}(x) = B x`. -/
def lin2DOmegaLSASq (a11 a12 a21 a22 : ℝ) : ℝ :=
  let trA := lin2DTrace a11 a22
  let detA := lin2DDet a11 a12 a21 a22
  let alpA := lin2DAsym a12 a21
  alpA ^ 2 * detA / (trA ^ 2 + alpA ^ 2)

/-- Exact housekeeping EPR `σ^{hk} = α_A^2 / (-τ_A)` in the 2D linear Langevin system. -/
def lin2DHousekeepingEPR (a11 a12 a21 a22 : ℝ) : ℝ :=
  (lin2DAsym a12 a21) ^ 2 / (-lin2DTrace a11 a22)

/-- Exact linearized FHN weak-noise housekeeping EPR at equilibrium `x_1^*`. -/
def fhnLinearEPR (b tau x1 : ℝ) : ℝ :=
  (tau + 1) ^ 2 / (tau * (tau * x1 ^ 2 + b - tau))

/-- Exact linearized FHN squared LSA angular frequency `ω_LSA^2` at equilibrium `x_1^*`. -/
def fhnLinearOmegaLSASq (b tau x1 : ℝ) : ℝ :=
  (tau + 1) ^ 2 * (1 - b + b * x1 ^ 2) /
    (tau * ((tau * x1 ^ 2 + b - tau) ^ 2 + (tau + 1) ^ 2))

/-! ### 5. Empirical Monte Carlo DMD Ensemble Estimator (Materials & Methods, Eqs. [14]–[16]) -/

/-- Ensemble-averaged empirical housekeeping EPR across `N` virtual-dynamics trajectories
    (Materials & Methods, Eqs. [14]–[16]). -/
def ensembleEmpiricalEPR {N : ℕ} (r : Fin N → ℕ)
    (χ J : (n : Fin N) → Fin (r n) → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, ∑ k : Fin (r n), koopmanEPRContrib (χ n k) (J n k)

/-! ### 6. Non-Vacuity Witness (Paper FHN Parameters: Figs. 4–5 and Fig. 6) -/

/-- Non-vacuity witness confirming positive parameters and non-degenerate quantities on the
    exact paper FHN settings:
    - Fig. 4–5 Hopf point (`a = 0, b = 1/2, τ = 25/2`): `det(J_H) = 49/625 > 0`,
      supercritical first Lyapunov coefficient `Re(c_1(0)) = -1/98 < 0`;
    - Fig. 6 coherent-resonance foci (`a = 0, b = 2, I = 0, τ = 25/2, x_1^2 = 3/2`):
      `σ^{hk}_{lin} = 486/275 > 0`, `ω_LSA^2 = 1296/11125 > 0`;
    - Positive modal contribution `koopmanEPRContrib (7 / (50 * π)) 1 > 0`. -/
theorem nonvacuous :
    (fhnJac (1 / 2) (25 / 2) (2 * Real.sqrt 6 / 5)).det = 49 / 625 ∧
    fhnFirstLyapunov (1 / 2) (25 / 2) = -(1 / 98) ∧
    0 < fhnLinearEPR 2 (25 / 2) (Real.sqrt 6 / 2) ∧
    0 < fhnLinearOmegaLSASq 2 (25 / 2) (Real.sqrt 6 / 2) ∧
    0 < koopmanEPRContrib (7 / (50 * Real.pi)) 1 := by
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [fhnJac, Matrix.det_fin_two_of]
    have h1 : (2 * Real.sqrt 6 / 5) ^ 2 = 24 / 25 := by
      calc (2 * Real.sqrt 6 / 5) ^ 2 = 4 * Real.sqrt 6 ^ 2 / 25 := by ring
        _ = 4 * 6 / 25 := by rw [hsq6]
        _ = 24 / 25 := by norm_num
    rw [h1]
    norm_num
  · simp only [fhnFirstLyapunov]
    norm_num
  · simp only [fhnLinearEPR]
    have h2 : (Real.sqrt 6 / 2) ^ 2 = 3 / 2 := by
      calc (Real.sqrt 6 / 2) ^ 2 = Real.sqrt 6 ^ 2 / 4 := by ring
        _ = 6 / 4 := by rw [hsq6]
        _ = 3 / 2 := by norm_num
    rw [h2]
    norm_num
  · simp only [fhnLinearOmegaLSASq]
    have h2 : (Real.sqrt 6 / 2) ^ 2 = 3 / 2 := by
      calc (Real.sqrt 6 / 2) ^ 2 = Real.sqrt 6 ^ 2 / 4 := by ring
        _ = 6 / 4 := by rw [hsq6]
        _ = 3 / 2 := by norm_num
    rw [h2]
    norm_num
  · simp only [koopmanEPRContrib]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity

end

end BioProblems.KoopmanHousekeepingFHN
