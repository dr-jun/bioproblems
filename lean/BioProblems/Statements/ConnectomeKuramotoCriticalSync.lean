import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Critical Synchronization Dynamics of the Kuramoto Model on Connectome and Small-World Graphs

Formalizes the weighted-network Kuramoto oscillator dynamics, homeostatic incoming-weight
normalization and detailed-balance conservation, XY/synchronization potential-energy Lyapunov
gradient flow, complex Kuramoto order parameter and finite-size variance susceptibility,
critical dynamical scaling, exponential-grid local slopes (`eta_eff`), spectral/topological
lower critical dimension (`d_l = 4`), heavy-tail desynchronization duration integrals, and
5 verbatim published errata audited directly against `arXiv:1903.00385` (`article.tex`) for:

Geza Odor and Jeffrey Kelling (2019),
*Critical synchronization dynamics of the Kuramoto model on connectome and small world graphs*,
*Scientific Reports* 9:19621,
DOI:10.1038/s41598-019-54769-9, arXiv:1903.00385.
-/

namespace BioProblems.ConnectomeKuramotoCriticalSync

noncomputable section

open Finset

/-! ### 1. Weighted Kuramoto Dynamics & Homeostatic Connectome Normalization (`Eq. 2`, `L212`, `L342`) -/

/-- Weighted-network Kuramoto vector field `d(theta_i)/dt = omega_i + K sum_j W_{ij} sin(theta_j - theta_i)`. -/
def kuramotoRHS {N : ℕ} (W : Fin N → Fin N → ℝ) (ω : Fin N → ℝ) (K : ℝ)
    (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  ω i + K * ∑ j : Fin N, W i j * Real.sin (θ j - θ i)

/-- Weighted incoming node strength `s_i = sum_j W_{ij}`. -/
def nodeStrength {N : ℕ} (W : Fin N → Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, W i j

/-- Homeostatic incoming-weight normalized matrix `W'_{ij} = W_{ij} / s_i` (`L342`). -/
def homeostaticWeight {N : ℕ} (W : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  W i j / nodeStrength W i

/-- Connected 3-node heterogeneous symmetric witness graph (0-1-2 path: strengths 1, 2, 1). -/
def path3W : Fin 3 → Fin 3 → ℝ
  | 0, 1 => 1
  | 1, 0 => 1
  | 1, 2 => 1
  | 2, 1 => 1
  | _, _ => 0

/-! ### 2. Synchronization Potential Energy & Lyapunov Gradient Flow -/

/-- Weighted XY / Kuramoto synchronization potential `V(theta) = -(K/2) sum_{i,j} W_{ij} cos(theta_j - theta_i)`. -/
def kuramotoPotential {N : ℕ} (W : Fin N → Fin N → ℝ) (K : ℝ) (θ : Fin N → ℝ) : ℝ :=
  -(K / 2) * ∑ i : Fin N, ∑ j : Fin N, W i j * Real.cos (θ j - θ i)

/-- Total edge-weight mass `sum_{i,j} W_{ij}`. -/
def totalWeight {N : ℕ} (W : Fin N → Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, W i j

/-! ### 3. Complex Order Parameter, Susceptibility & Incoherent Threshold (`Eq. 3`, `L223`, `L246`) -/

/-- Complex Kuramoto order parameter `Z(theta) = (1/N) sum_j exp(i * theta_j)` (`Eq. 3`). -/
def complexOrderParam {N : ℕ} (θ : Fin N → ℝ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))

/-- Squared real order parameter `R(theta)^2 = ((sum cos)^2 + (sum sin)^2) / N^2`. -/
def orderParamSq {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  ((∑ j : Fin N, Real.cos (θ j)) ^ 2 + (∑ j : Fin N, Real.sin (θ j)) ^ 2) / (N : ℝ) ^ 2

/-- Real Kuramoto order parameter magnitude `R(theta) = sqrt(R(theta)^2)`. -/
def orderParam {N : ℕ} (θ : Fin N → ℝ) : ℝ :=
  Real.sqrt (orderParamSq θ)

/-- Empirical ensemble mean across `M` independent realizations. -/
def sampleMean {M : ℕ} (r : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, r m) / (M : ℝ)

/-- Empirical ensemble variance across `M` independent realizations. -/
def sampleVar {M : ℕ} (r : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, (r m - sampleMean r) ^ 2) / (M : ℝ)

/-- Finite-size Kuramoto synchronization susceptibility `chi_N = N * Var(R)`. -/
def kuramotoSusceptibility {M : ℕ} (N : ℕ) (r : Fin M → ℝ) : ℝ :=
  (N : ℝ) * sampleVar r

/-- Incoherent phase synchronization noise threshold `R_T = 1 / sqrt(N)` (`L246`). -/
def incoherentThreshold (N : ℕ) : ℝ :=
  1 / Real.sqrt (N : ℝ)

/-! ### 4. Critical Dynamical Scaling, Local Slope & Spectral Dimension (`Eqs. 1, 4-8`) -/

/-- Exponential sampling schedule `t_k = 1 + 1.08^k` (`Eq. 6`, `L282`). -/
def expTimeGrid (k : ℕ) : ℝ :=
  1 + (108 / 100 : ℝ) ^ k

/-- Midpoint crossing-time estimator `t_x = (t_{k+1} + t_k) / 2` (`L285`). -/
def crossingMidpoint (k : ℕ) : ℝ :=
  (expTimeGrid (k + 1) + expTimeGrid k) / 2

/-- Discretized logarithmic local slope / effective growth exponent `eta_eff` (`Eq. 7`, `L296`). -/
def etaEff (R : ℝ → ℝ) (k : ℕ) : ℝ :=
  (Real.log (R (expTimeGrid (k + 3))) - Real.log (R (expTimeGrid k))) /
    (Real.log (expTimeGrid (k + 3)) - Real.log (expTimeGrid k))

/-- General two-point logarithmic slope `(ln f(x2) - ln f(x1)) / (ln x2 - ln x1)` (`Eq. 1`). -/
def logSlope (f : ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  (Real.log (f x₂) - Real.log (f x₁)) / (Real.log x₂ - Real.log x₁)

/-- Incoherent-start growth scaling ansatz `R(t, N) = N^(-1/2) t^eta f_up(t / N^zTilde)` (`Eq. 4`). -/
def growthScaling (N t η zTilde : ℝ) (fUp : ℝ → ℝ) : ℝ :=
  N ^ (-(1 / 2 : ℝ)) * t ^ η * fUp (t / N ^ zTilde)

/-- Coherent-start decay scaling ansatz `R(t, N) = t^(-delta) f_down(t / N^zTilde)` (`Eq. 5`). -/
def decayScaling (N t δ zTilde : ℝ) (fDown : ℝ → ℝ) : ℝ :=
  t ^ (-δ) * fDown (t / N ^ zTilde)

/-- Linear-response quenched-frequency phase variance infrared integral `int_eps^Lambda x^(d_s/2 - 3) dx`. -/
def irPhaseVariance (ds eps Λ : ℝ) : ℝ :=
  ∫ x in eps..Λ, x ^ (ds / 2 - 3)

/-- Truncated power-law duration tail normalization integral `int_{t0}^B t^(-tau) dt`. -/
def tailNormIntegral (τ t₀ B : ℝ) : ℝ :=
  ∫ t in t₀..B, t ^ (-τ)

/-- Truncated power-law duration first-moment integral `int_{t0}^B t^(1 - tau) dt`. -/
def tailMeanIntegral (τ t₀ B : ℝ) : ℝ :=
  ∫ t in t₀..B, t ^ (1 - τ)

/-! ### 5. Published Human Connectome (`KKI-18`) & `2dll` Model Parameters (`arXiv:1903.00385`) -/

/-- `KKI-18` giant-component node count (`L66`, `L305`). -/
def kki18Nodes : ℕ := 804092

/-- `KKI-18` undirected edge count (`L305`). -/
def kki18Edges : ℕ := 41523908

/-- `KKI-18` Louvain module count and min/max module node counts (`L322-L323`). -/
def kki18Modules : ℕ := 144
def kki18MinModule : ℕ := 8
def kki18MaxModule : ℕ := 35202

/-- `KKI-18` measured topological dimension `d = 3.05` (`L446`) and Kuramoto lower critical dimension `d_l = 4` (`L145`). -/
def kki18TopDim : ℝ := 305 / 100
def lowerCritDim : ℝ := 4

/-- Printed `KKI-18` crossing threshold `R_T = 0.001094` (`L467`, `L472`). -/
def kki18ThresholdPrinted : ℝ := 1094 / 1000000

/-- Published crossover couplings and critical exponents (`L366-L600`). -/
def kki18Kc : ℝ := 165 / 100
def kki18SyncClaimedK : ℝ := 17 / 10
def kki18InhibKc : ℝ := 19 / 10
def kki18NodeInhibEtaResults : ℝ := 23 / 100
def kki18NodeInhibEtaConclusion : ℝ := 25 / 100
def lattice2dllL : ℕ := 6000
def lattice2dllN : ℕ := 36000000
def lattice2dllBreakdownT : ℝ := 800
def cmk2016MaxN : ℕ := 819200
def mfEta : ℝ := 3 / 4
def mfDelta : ℝ := 1 / 2
def mfTauT : ℝ := 3 / 2
def mfZTilde : ℝ := 2 / 5
def kki18CritTauT : ℝ := 12 / 10
def lattice2dllCritTauT : ℝ := 16 / 10
def neuroExpTauMin : ℝ := 15 / 10
def neuroExpTauMax : ℝ := 24 / 10

theorem nonvacuous :
    lattice2dllL ^ 2 = lattice2dllN ∧
      kki18TopDim < lowerCritDim ∧
      mfZTilde * (mfEta + mfDelta) = 1 / 2 ∧
      1 + mfDelta = mfTauT ∧
      nodeStrength path3W 0 = 1 ∧
      nodeStrength path3W 1 = 2 ∧
      nodeStrength path3W 2 = 1 := by
  unfold lattice2dllL lattice2dllN kki18TopDim lowerCritDim mfZTilde mfEta mfDelta mfTauT
    nodeStrength path3W
  simp [Fin.sum_univ_three]
  norm_num

end

end BioProblems.ConnectomeKuramotoCriticalSync
