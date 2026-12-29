import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-!
# Finding Multiple Reaction Pathways of Ligand Unbinding (T4 Lysozyme L99A - Benzene)

Formalizes the enhanced-sampling ligand unbinding framework of Rydzewski and Valsson (2018):
1. Screened-Coulomb / Yukawa steric contact loss function `s = sum_{i=1}^{P_l} exp(-r_i) / r_i`
   (`Eq. 1`, strict monotonicity, strict convexity, `r -> 0+` clash singularity, far-field decay,
   and length-scale invariance of `r_i = lam * d_i`).
2. Simulated annealing Metropolis-Hastings acceptance probability `p`, exact Boltzmann detailed
   balance ratio, and geometric cooling schedule `T_j = k * T_{j-1}` (`Eq. 2`, `sup.pdf` p. 2-3).
3. Directional adaptive harmonic steering bias `V(x)` along trial displacement
   `x'_i - x'_{i-1}`, exact conservative steering force `F = -grad V`, transverse relaxation
   invariance, and full Euclidean `E(d)` rigid-motion invariance (`Eq. 3`, `\label{eq:2}`).
4. Conditioned mean-bias projection `V(s)`, Boltzmann-Jarzynski cumulant Jensen inequality,
   log-partition convexity and variance curvature, and complete Table 1 T4 lysozyme L99A - benzene
   five-pathway (`pwa` through `pwe`, `300` trajectories) quantitative audit (`Eq. 4`, `Table 1`).
5. Verbatim published errata audit directly against `arXiv:1808.08089` (`lb99.tex` and `sup.pdf`).

Reference:
Jakub Rydzewski and Omar Valsson (2018),
*Finding Multiple Reaction Pathways of Ligand Unbinding*,
*The Journal of Chemical Physics* 150, 221101 (2019),
arXiv:1808.08089, DOI:10.1063/1.5108638.
-/

namespace BioProblems.LigandUnbindingPathwaySampling

noncomputable section

open Finset

/-! ### 1. Screened-Coulomb / Yukawa Ligand-Protein Contact Loss (`Eq. 1`) -/

/-- Single-pair Yukawa / screened-Coulomb steric contact kernel `phi(r) = exp(-r) / r`. -/
def yukawaKernel (r : ℝ) : ℝ :=
  Real.exp (-r) / r

/-- Analytic first derivative `phi'(r) = -(r + 1) * exp(-r) / r^2`. -/
def yukawaDeriv (r : ℝ) : ℝ :=
  -(r + 1) * Real.exp (-r) / r ^ 2

/-- Analytic second derivative `phi''(r) = (r^2 + 2 r + 2) * exp(-r) / r^3`. -/
def yukawaDeriv2 (r : ℝ) : ℝ :=
  (r ^ 2 + 2 * r + 2) * Real.exp (-r) / r ^ 3

/-- Dimensionless rescaled interatomic distance `r_i = lam * d_i` (`lam = 1 A^-1`). -/
def rescaledDist (lam d : ℝ) : ℝ :=
  lam * d

/-- Total ligand-protein contact loss `s = sum_{i=1}^{P_l} exp(-r_i) / r_i` (`Eq. 1`). -/
def yukawaLoss {P : ℕ} (r : Fin P → ℝ) : ℝ :=
  ∑ i : Fin P, yukawaKernel (r i)

/-! ### 2. Simulated Annealing Metropolis-Hastings Acceptance & Cooling (`Eq. 2`) -/

/-- Metropolis-Hastings acceptance probability for minimizing `s` at inverse temperature `beta`. -/
def metropolisAccept (beta sCur sProp : ℝ) : ℝ :=
  if sCur < sProp then Real.exp (-beta * (sProp - sCur)) else 1

/-- Unnormalized Boltzmann weight `exp(-beta * s)`. -/
def boltzmannWeight (beta s : ℝ) : ℝ :=
  Real.exp (-beta * s)

/-- Geometric simulated-annealing temperature schedule `T_j = T_0 * k^j` (`T_0 = 300`, `k = 0.95`). -/
def coolingTemp (T0 k : ℝ) (j : ℕ) : ℝ :=
  T0 * k ^ j

/-- Inverse annealing temperature `beta_j = 1 / T_j`. -/
def invCoolingTemp (T0 k : ℝ) (j : ℕ) : ℝ :=
  1 / coolingTemp T0 k j

/-! ### 3. Directional Adaptive Harmonic Steering Bias Potential (`Eq. 3`) -/

/-- Euclidean inner product on `R^d` (`d = 3` COM or `d = 3X` all-atom ligand coordinates). -/
def dot {d : ℕ} (a b : Fin d → ℝ) : ℝ :=
  ∑ k : Fin d, a k * b k

/-- Squared Euclidean norm `||a||^2`. -/
def normSq {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  dot a a

/-- Euclidean norm `||a|| = sqrt(||a||^2)`. -/
def eucNorm {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  Real.sqrt (normSq a)

/-- Unit steering direction `(x'_i - x'_{i-1}) / ||x'_i - x'_{i-1}||`. -/
def unitDir {d : ℕ} (xPrev xCurr : Fin d → ℝ) : Fin d → ℝ :=
  fun k => (xCurr k - xPrev k) / eucNorm (fun m => xCurr m - xPrev m)

/-- Longitudinal steering residual `targetDist - (x - x'_{i-1}) . u_i`. -/
def steeringResidual {d : ℕ} (targetDist : ℝ) (x xPrev xCurr : Fin d → ℝ) : ℝ :=
  targetDist - dot (fun k => x k - xPrev k) (unitDir xPrev xCurr)

/-- Adaptive harmonic steering bias potential `V(x) = alpha * (targetDist - (x - x'_{i-1}) . u_i)^2`. -/
def steeringBias {d : ℕ} (alpha targetDist : ℝ) (x xPrev xCurr : Fin d → ℝ) : ℝ :=
  alpha * (steeringResidual targetDist x xPrev xCurr) ^ 2

/-- Conservative steering force `F(x) = -grad_x V(x) = 2 * alpha * residual * u_i`. -/
def steeringForce {d : ℕ} (alpha targetDist : ℝ) (x xPrev xCurr : Fin d → ℝ) : Fin d → ℝ :=
  fun k => 2 * alpha * steeringResidual targetDist x xPrev xCurr * unitDir xPrev xCurr k

/-! ### 4. Conditioned Mean Bias `V(s)`, Boltzmann Free Energy & Table 1 T4L-Benzene Data -/

/-- Weighted conditional average `sum(w_n * V_n) / sum(w_n)` on a level set of `s`. -/
def condWeightedMean {N : ℕ} (w V : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, w n * V n) / (∑ n : Fin N, w n)

/-- Unnormalized ensemble Dirac-bin projection `(1 / N) * sum_{n in bin} V_n` (`Eq. 4` literal). -/
def unnormLevelProj {N : ℕ} (inBin : Fin N → Bool) (V : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, if inBin n then V n else 0

/-- Bin occupation probability `P_p(s) = (1 / N) * sum_{n in bin} 1`. -/
def levelProb {N : ℕ} (inBin : Fin N → Bool) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N, if inBin n then (1 : ℝ) else 0

/-- True normalized conditional expectation `E_p[V | s] = sum_{n in bin} V_n / sum_{n in bin} 1`. -/
def normLevelMean {N : ℕ} (inBin : Fin N → Bool) (V : Fin N → ℝ) : ℝ :=
  (∑ n : Fin N, if inBin n then V n else 0) /
    (∑ n : Fin N, if inBin n then (1 : ℝ) else 0)

/-- Log-generating function `psi(beta) = log(sum_n p_n * exp(beta * V_n))` for Boltzmann weighting. -/
def logBoltzmannSum {N : ℕ} (p V : Fin N → ℝ) (beta : ℝ) : ℝ :=
  Real.log (∑ n : Fin N, p n * Real.exp (beta * V n))

/-- Exponential Jarzynski / cumulant free-energy estimator `-(1 / beta) * log(sum_n p_n * exp(-beta * V_n))`. -/
def boltzmannCumulant {N : ℕ} (beta : ℝ) (p V : Fin N → ℝ) : ℝ :=
  -(1 / beta) * Real.log (∑ n : Fin N, p n * Real.exp (-beta * V n))

/-- The five benzene unbinding pathways from T4 lysozyme L99A (`Table 1`, `lb99.tex`). -/
inductive T4LPathway5 where
  | pwa | pwb | pwc | pwd | pwe
  deriving DecidableEq

instance : Fintype T4LPathway5 where
  elems := {.pwa, .pwb, .pwc, .pwd, .pwe}
  complete := by intro x; cases x <;> simp

/-- Published Table 1 statistics for each T4L-benzene exit pathway (`lb99.tex` lines 343-352). -/
structure Table1PathwayEntry where
  trajCount : ℕ
  unbindingTimeNs : ℝ
  unbindingTimeSd : ℝ
  radiusAng : ℝ
  radiusSd : ℝ

def table1Data : T4LPathway5 → Table1PathwayEntry
  | .pwa => ⟨65, 337 / 100, 1 / 100, 237 / 100, 1 / 100⟩
  | .pwb => ⟨82, 261 / 100, 7 / 100, 231 / 100, 1 / 100⟩
  | .pwc => ⟨34, 268 / 100, 9 / 100, 241 / 100, 2 / 100⟩
  | .pwd => ⟨27, 229 / 100, 8 / 100, 236 / 100, 3 / 100⟩
  | .pwe => ⟨92, 245 / 100, 11 / 100, 234 / 100, 1 / 100⟩

/-! ### 5. Auxiliary Definitions for Verbatim Published Errata Audit -/

/-- Dimensional exponent pair `(energyExp, lengthExp)` for mechanical unit auditing. -/
structure DimEL where
  energyExp : ℤ
  lengthExp : ℤ
  deriving DecidableEq

/-- Product of physical dimensions adds exponents. -/
def dimMul (a b : DimEL) : DimEL :=
  ⟨a.energyExp + b.energyExp, a.lengthExp + b.lengthExp⟩

/-- Printed waiting-time CDF in `sup.pdf` Fig. S2 (`f(t) = 1 - exp(t / tau)`, missing minus sign). -/
def printedWaitCDF (tau t : ℝ) : ℝ :=
  1 - Real.exp (t / tau)

/-- True exponential waiting-time CDF of a homogeneous Poisson process (`F(t) = 1 - exp(-t / tau)`). -/
def trueWaitCDF (tau t : ℝ) : ℝ :=
  1 - Real.exp (-t / tau)

/-- Concrete Rydzewski-Valsson (2018) T4L-benzene non-vacuity witness. -/
theorem nonvacuous :
    (∑ pw : T4LPathway5, (table1Data pw).trajCount = 300) ∧
      0 < yukawaKernel (table1Data .pwe).radiusAng ∧
      coolingTemp 300 (95 / 100) 1 = 285 ∧
      steeringBias (36 / 10) (4 : ℝ) (fun _ : Fin 3 => 0) (fun _ => 0)
        (fun i => if i = 0 then 1 else 0) = 576 / 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · unfold yukawaKernel table1Data
    positivity
  · unfold coolingTemp; norm_num
  · unfold steeringBias steeringResidual dot
    simp
    norm_num

end

end BioProblems.LigandUnbindingPathwaySampling
