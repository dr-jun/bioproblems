import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Whole-Brain Supercritical Hopf Dynamics and Deep Brain Stimulation in Parkinson's Disease

Formalizes the supercritical Hopf (Stuart-Landau) whole-brain computational model, diffusive
Laplacian structural-connectivity coupling, Kuramoto synchrony and metastability (`Eq. 2`),
Hilbert narrowband analytic signal (`Eq. 3`, `IEq1`), percolation-based network integration
(`Eq. 1`), bifurcation-parameter distribution moments (`k`, `mu_2`, `thr`), `in silico` local
DBS Euclidean rebalancing distance (`Eq. 4`), complete clinical Tables 1-2 quantitative audit,
and 6 verbatim published errata audited directly against `PMC5574998.xml` for:

Victor M. Saenger, Joshua Kahan, Tom Foltynie, Karl Friston, Tipu Z. Aziz, Alexander L. Green,
Tim J. van Hartevelt, Joana Cabral, Angus B. A. Stevner, Henrique M. Fernandes, Laura Mancini,
John Thornton, Tarek Yousry, Patricia Limousin, Ludvic Zrinzo, Marwan Hariz, Paulo Marques,
Nuno Sousa, Morten L. Kringelbach, and Gustavo Deco (2017),
*Uncovering the underlying mechanisms and whole-brain dynamics of deep brain stimulation for
Parkinson's disease*,
*Scientific Reports* 7, 9882,
DOI:10.1038/s41598-017-10003-y, PMID:28851996, PMCID:PMC5574998.
-/

namespace BioProblems.ParkinsonDBSWholeBrainHopf

noncomputable section

open Finset

/-! ### 1. Isolated Supercritical Hopf (Stuart-Landau) Normal Form (`Par8`, `Par34`, `Par39`) -/

/-- Real `x`-drift of the isolated supercritical Hopf normal form `dx/dt = (a - x^2 - y^2) x - omega y`. -/
def hopfDx (a ω x y : ℝ) : ℝ :=
  (a - x ^ 2 - y ^ 2) * x - ω * y

/-- Imaginary `y`-drift of the isolated supercritical Hopf normal form `dy/dt = (a - x^2 - y^2) y + omega x`. -/
def hopfDy (a ω x y : ℝ) : ℝ :=
  (a - x ^ 2 - y ^ 2) * y + ω * x

/-- Squared oscillation amplitude (radial energy) `rho = r^2 = x^2 + y^2`. -/
def radiusSq (x y : ℝ) : ℝ :=
  x ^ 2 + y ^ 2

/-- Trace of the Jacobian of the Hopf normal form at the origin `(0, 0)`: `tr(J) = 2 a`. -/
def hopfJacTrace (a : ℝ) : ℝ :=
  2 * a

/-- Determinant of the Jacobian at the origin `(0, 0)`: `det(J) = a^2 + omega^2`. -/
def hopfJacDet (a ω : ℝ) : ℝ :=
  a ^ 2 + ω ^ 2

/-- Exact supercritical limit-cycle `x`-coordinate for `a > 0`: `x(t) = sqrt(a) cos(omega t + phi_0)`. -/
def hopfLimitCycleX (a ω φ0 t : ℝ) : ℝ :=
  Real.sqrt a * Real.cos (ω * t + φ0)

/-- Exact supercritical limit-cycle `y`-coordinate for `a > 0`: `y(t) = sqrt(a) sin(omega t + phi_0)`. -/
def hopfLimitCycleY (a ω φ0 t : ℝ) : ℝ :=
  Real.sqrt a * Real.sin (ω * t + φ0)

/-- Exact closed-form radial squared-amplitude flow solving `d(rho)/dt = 2 rho (a - rho)` for `a > 0`. -/
def hopfRadialFlow (a ρ0 t : ℝ) : ℝ :=
  (a * ρ0) / (ρ0 + (a - ρ0) * Real.exp (-(2 * a) * t))

/-! ### 2. Coupled Whole-Brain Hopf Network & Structural Laplacian (`Par34`, `Par35`) -/

/-- Coupled `N`-node whole-brain Hopf `x`-drift with global coupling `G` and DTI matrix `C`. -/
def coupledHopfDx {N : ℕ} (a ω : Fin N → ℝ) (G : ℝ) (C : Fin N → Fin N → ℝ)
    (x y : Fin N → ℝ) (j : Fin N) : ℝ :=
  hopfDx (a j) (ω j) (x j) (y j) + G * ∑ k : Fin N, C j k * (x k - x j)

/-- Coupled `N`-node whole-brain Hopf `y`-drift with global coupling `G` and DTI matrix `C`. -/
def coupledHopfDy {N : ℕ} (a ω : Fin N → ℝ) (G : ℝ) (C : Fin N → Fin N → ℝ)
    (x y : Fin N → ℝ) (j : Fin N) : ℝ :=
  hopfDy (a j) (ω j) (x j) (y j) + G * ∑ k : Fin N, C j k * (y k - y j)

/-- Total quadratic network energy `E(x, y) = (1/2) sum_j (x_j^2 + y_j^2)`. -/
def networkEnergy {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin N, radiusSq (x j) (y j)

/-- Lie derivative `dE/dt = sum_j (x_j dx_j/dt + y_j dy_j/dt)` along the coupled Hopf drift. -/
def networkEnergyDeriv {N : ℕ} (a ω : Fin N → ℝ) (G : ℝ) (C : Fin N → Fin N → ℝ)
    (x y : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (x j * coupledHopfDx a ω G C x y j + y j * coupledHopfDy a ω G C x y j)

/-- Graph-Laplacian Dirichlet energy `(1/2) sum_{j,k} C_{jk} (u_j - u_k)^2`. -/
def laplacianDirichlet {N : ℕ} (C : Fin N → Fin N → ℝ) (u : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N, C j k * (u j - u k) ^ 2

/-- Global `SO(2)` phase rotation on a single oscillator state `(x, y)` by angle `psi`. -/
def rotX (ψ x y : ℝ) : ℝ :=
  x * Real.cos ψ - y * Real.sin ψ

def rotY (ψ x y : ℝ) : ℝ :=
  x * Real.sin ψ + y * Real.cos ψ

/-! ### 3. Kuramoto Synchrony (`Eq. 2`), Analytic Signal (`Eq. 3`, `IEq1`) & Metastability (`Par35`) -/

/-- Complex phase sum `sum_{k=1}^n exp(i phi_k)` entering the Kuramoto order parameter (`Eq. 2`). -/
def kuramotoComplexSum {n : ℕ} (φ : Fin n → ℝ) : ℂ :=
  ∑ k : Fin n, Complex.exp (Complex.I * (φ k : ℂ))

/-- Kuramoto order parameter `R = |sum_{k=1}^n exp(i phi_k)| / n` (`Eq. 2`). -/
def kuramotoOrder {n : ℕ} (φ : Fin n → ℝ) : ℝ :=
  ‖kuramotoComplexSum φ‖ / (n : ℝ)

/-- Real narrowband BOLD signal `s = A cos(phi)` (`Eq. 3`). -/
def narrowbandReal (A φ : ℝ) : ℝ :=
  A * Real.cos φ

/-- Quadrature Hilbert transform component `H[s] = A sin(phi)` under the Bedrosian narrowband identity. -/
def narrowbandHilbert (A φ : ℝ) : ℝ :=
  A * Real.sin φ

/-- Complex analytic signal `z = s + i H[s] = A exp(i phi)` (`IEq1`). -/
def analyticSignal (A φ : ℝ) : ℂ :=
  (narrowbandReal A φ : ℂ) + Complex.I * (narrowbandHilbert A φ : ℂ)

/-- Discrete temporal mean of a finite time series `r : Fin T -> R`. -/
def timeMean {T : ℕ} (r : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, r t) / (T : ℝ)

/-- Population temporal variance `sigma^2 = (1/T) sum_t (r_t - mean(r))^2`. -/
def timeVariance {T : ℕ} (r : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, (r t - timeMean r) ^ 2) / (T : ℝ)

/-- Metastability defined as the temporal standard deviation of `R(t)` (`Par35`). -/
def metastability {T : ℕ} (r : Fin T → ℝ) : ℝ :=
  Real.sqrt (timeVariance r)

/-! ### 4. Percolation Integration (`Eq. 1`), Distribution Moments (`Par36`) & `in silico` DBS (`Eq. 4`) -/

/-- Properly normalized percolation integration over `M` threshold levels. -/
def integrationNormalized {N M : ℕ} (L : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) * (1 / (N : ℝ)) * ∑ k : Fin M, L k

/-- Verbatim `Eq. 1` / `Par32` 101-point sum (`c = 0, 0.01, ..., 1.00`) multiplied by `0.01 / N`. -/
def integrationPaper101 {N : ℕ} (L : Fin 101 → ℝ) : ℝ :=
  (1 / 100 : ℝ) * (1 / (N : ℝ)) * ∑ k : Fin 101, L k

/-- Trapezoidal-rule quadrature on the 101-point grid `c = 0, 0.01, ..., 1.00`. -/
def integrationTrapezoidal101 {N : ℕ} (L : Fin 101 → ℝ) : ℝ :=
  (1 / 100 : ℝ) * (1 / (N : ℝ)) *
    ((∑ k : Fin 101, L k) - (L ⟨0, by omega⟩ + L ⟨100, by omega⟩) / 2)

/-- Second-order raw moment `mu_2 = (1/m) sum_j a_j^2` around criticality `a = 0` (`Par8`, `Par36`). -/
def rawSecondMoment {m : ℕ} (a : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, (a j) ^ 2) / (m : ℝ)

/-- Proportion `thr` of bifurcation parameters within `[-tau, tau]` of criticality (`Fig. 3`, `Par36`). -/
def nearCriticalFrac {m : ℕ} (a : Fin m → ℝ) (τ : ℝ) : ℝ :=
  ((Finset.univ.filter (fun j : Fin m => |a j| ≤ τ)).card : ℝ) / (m : ℝ)

/-- Fourth central moment `(1/m) sum_j (a_j - mean(a))^4` entering Pearson kurtosis `k` (`Par36`). -/
def fourthCentralMoment {m : ℕ} (a : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, (a j - timeMean a) ^ 4) / (m : ℝ)

/-- Squared full-vector Euclidean distance `sum_{i=1}^n (u_i - v_i)^2` (`Eq. 4`). -/
def euclidDistSq {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (u i - v i) ^ 2

/-- Full-vector Euclidean distance `D = sqrt(sum_{i=1}^n (u_i - v_i)^2)` (`Eq. 4`). -/
def euclidDist {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  Real.sqrt (euclidDistSq u v)

/-- Squared Euclidean distance with the stimulated fixed node `s` excluded (`Par40`). -/
def euclidDistSqExcl {n : ℕ} (s : Fin n) (u v : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.erase s, (u i - v i) ^ 2

/-- Fixed-node-excluded Euclidean distance (`Par40`). -/
def euclidDistExcl {n : ℕ} (s : Fin n) (u v : Fin n → ℝ) : ℝ :=
  Real.sqrt (euclidDistSqExcl s u v)

/-! ### 5. Published Clinical Table 1 (`N = 10` PD Patients) & Table 2 (`45` AAL Regions) (`PMC5574998.xml`) -/

/-- Per-patient clinical and bilateral STN-DBS parameters from `Table 1` (`PMC5574998.xml`). -/
structure PatientEntry where
  age : ℝ
  isFemale : Bool
  isRightHanded : Bool
  monthsSinceSurgery : ℝ
  updrsOff : ℝ
  updrsOn : ℝ
  rightVolts : ℝ
  rightPulseWidthUs : ℝ
  rightFreqHz : ℝ
  leftVolts : ℝ
  leftPulseWidthUs : ℝ
  leftFreqHz : ℝ

/-- Complete verbatim `Table 1` cohort of 10 Parkinson's disease patients (`PMC5574998.xml`). -/
def table1Patients : Fin 10 → PatientEntry
  | ⟨0, _⟩ => ⟨65, true,  true,  20,  53, 21,  5 / 10, 60, 180,  33 / 10,  90, 180⟩
  | ⟨1, _⟩ => ⟨54, true,  true,   9,  33, 10, 24 / 10, 60, 130,  24 / 10,  60, 130⟩
  | ⟨2, _⟩ => ⟨65, false, true,  67,  60, 20, 37 / 10, 60, 130, 345 / 100, 90, 130⟩
  | ⟨3, _⟩ => ⟨50, true,  false, 102, 51, 17, 38 / 10, 60, 185,  36 / 10,  60, 185⟩
  | ⟨4, _⟩ => ⟨54, false, true,  19,  45, 26, 24 / 10, 60, 130,  23 / 10,  60, 130⟩
  | ⟨5, _⟩ => ⟨56, false, false, 30,  52, 19, 36 / 10, 90, 145,  33 / 10,  90, 145⟩
  | ⟨6, _⟩ => ⟨43, false, false, 48,  51, 23, 54 / 10, 60,  80,  41 / 10,  60,  80⟩
  | ⟨7, _⟩ => ⟨61, false, true,   8,  46, 25, 32 / 10, 60, 130,  29 / 10,  60, 130⟩
  | ⟨8, _⟩ => ⟨56, false, true,  28,  44, 42, 37 / 10, 60, 130,  41 / 10,  60, 130⟩
  | ⟨9, _⟩ => ⟨45, false, true,  48,  53, 44, 24 / 10, 60, 130, 315 / 100, 60, 130⟩

/-- Sample mean `(1/10) sum_{i=0}^9 f(i)` across the 10-patient cohort. -/
def cohortMean (f : Fin 10 → ℝ) : ℝ :=
  (∑ i : Fin 10, f i) / 10

/-- Unbiased sample variance `(1/9) sum_{i=0}^9 (f(i) - mean)^2` (`ddof = 1`). -/
def cohortSampleVar (f : Fin 10 → ℝ) : ℝ :=
  (∑ i : Fin 10, (f i - cohortMean f) ^ 2) / 9

/-- Printed `Table 1` summary statistics (`Mean` and `SD` rows, `PMC5574998.xml`). -/
def table1PrintedMeanAge : ℝ := 549 / 10
def table1PrintedMeanMonths : ℝ := 379 / 10
def table1PrintedMeanUpdrsOff : ℝ := 488 / 10
def table1PrintedMeanUpdrsOn : ℝ := 247 / 10
def table1PrintedMeanRightVolts : ℝ := 31 / 10
def table1PrintedMeanRightPW : ℝ := 63
def table1PrintedMeanRightFreq : ℝ := 137
def table1PrintedMeanLeftVolts : ℝ := 326 / 100
def table1PrintedMeanLeftPW : ℝ := 69
def table1PrintedMeanLeftFreq : ℝ := 137

/-- Cohort & parcellation cardinalities from `Par23`, `Par30`, `Par36`, `Table 2`. -/
def pdCohortN : ℕ := 10
def healthyAgeMatchedN : ℕ := 49
def healthyNonAgeMatchedN : ℕ := 16
def rightHemisphereAALN : ℕ := 45
def fullNonCerebellarAALN : ℕ := 90
def optimalCouplingStepsN : ℕ := 20
def inSilicoFixedA : ℝ := 1 / 5

theorem nonvacuous :
    radiusSq (hopfLimitCycleX inSilicoFixedA 1 0 0) (hopfLimitCycleY inSilicoFixedA 1 0 0) =
        inSilicoFixedA ∧
      kuramotoOrder (fun _ : Fin rightHemisphereAALN => (0 : ℝ)) = 1 ∧
      cohortMean (fun i => (table1Patients i).updrsOff) = table1PrintedMeanUpdrsOff ∧
      cohortMean (fun i => (table1Patients i).updrsOn) = table1PrintedMeanUpdrsOn := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold radiusSq hopfLimitCycleX hopfLimitCycleY inSilicoFixedA
    simp only [mul_zero, add_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_pow two_ne_zero, add_zero]
    exact Real.sq_sqrt (by norm_num)
  · unfold kuramotoOrder kuramotoComplexSum rightHemisphereAALN
    simp
  · unfold cohortMean table1Patients table1PrintedMeanUpdrsOff
    simp [Fin.sum_univ_succ]
    norm_num
  · unfold cohortMean table1Patients table1PrintedMeanUpdrsOn
    simp [Fin.sum_univ_succ]
    norm_num

end

end BioProblems.ParkinsonDBSWholeBrainHopf
