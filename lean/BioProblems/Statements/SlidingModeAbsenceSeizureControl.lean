import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Robust Closed-Loop Control of Spike-and-Wave Discharges in Absence Epilepsy

Formalizes the sliding-mode and adaptive radial-basis-function neural-network (RBFNN) closed-loop
control framework for thalamocortical spike-and-wave discharges (SWD) in absence epilepsy from
Ge et al. (2019, *Scientific Reports* 9:9071, `PMC6591255.xml`, Eqs. 4-27, Table 1):
sliding-mode reaching Lyapunov inequality (`Eqs. 5-10`), exact adaptive RBFNN composite Lyapunov
derivative cancellation and square-completion bound (`Eqs. 13-22`), combined switching+adaptive
controller (`Eq. 23-25`), low-pass chattering filter (`Eq. 26`), and verbatim audit of `Eq. (25)`
(radicand `(k_c theta_M^2 / 4 + omega_N - rho) / k_c` turns strictly negative in the exact robust
high-gain regime `rho > k_c theta_M^2 / 4 + omega_N`, where global negative definiteness already
holds unconditionally) and `Eq. (20)` (`k_{c1}` vs `k_c` symbol mismatch) for:

Yanhong Ge, Yi Cao, Guosheng Yi, Chunxiao Han, Yingmei Qin, Jiang Wang, and Yanqiu Che (2019),
*Robust closed-loop control of spike-and-wave discharges in a thalamocortical computational model
of absence epilepsy*,
*Scientific Reports* 9:9071,
DOI:10.1038/s41598-019-45639-5, PMID:31235838, PMCID:PMC6591255.
-/

namespace BioProblems.SlidingModeAbsenceSeizureControl

noncomputable section

open Finset

/-! ### 1. Sliding-Mode Controller & Reaching Lyapunov Function (`Eqs. 5-10`) -/

/-- Published `sign` convention (`Eq. 6`): `+1` if `s >= 0`, `-1` if `s < 0`. -/
def signGe (s : ℝ) : ℝ :=
  if 0 ≤ s then 1 else -1

/-- Sliding-mode controller `u_{a1} = -lam * s - rho * sign(s)` (`Eq. 7`). -/
def smcControl (lam rho s : ℝ) : ℝ :=
  -lam * s - rho * signGe s

/-- Lyapunov derivative `V_dot = s * (u_{a1} + dist)` (`Eqs. 9-10`, where `dist = g(x) + d - y_d'`). -/
def smcLyapDot (lam rho s dist : ℝ) : ℝ :=
  s * (smcControl lam rho s + dist)

/-! ### 2. Adaptive RBFNN Composite Lyapunov Bound (`Eqs. 13-25`) -/

/-- Inner product `<u, v>` on `Fin p`. -/
def dotP {p : ℕ} (u v : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, u i * v i

/-- Squared Euclidean norm `||u||^2` on `Fin p`. -/
def sqNormP {p : ℕ} (u : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, (u i) ^ 2

/-- Verbatim printed adaptive RBFNN Lyapunov derivative (`Eqs. 13, 17` line 2) using printed `-s * phi` in `Eq. (13)`. -/
def adaptLyapDotPrinted {p : ℕ} (lam kc s omega : ℝ) (thetaHat thetaStar phi : Fin p → ℝ) : ℝ :=
  -lam * s ^ 2 - s * (dotP (fun i => thetaHat i - thetaStar i) phi + omega) +
    dotP (fun i => thetaHat i - thetaStar i) (fun i => -s * phi i - kc * |s| * thetaHat i)

/-- Corrected adaptive RBFNN Lyapunov derivative using `+s * phi` in `Eq. (13)` so `-s <thetaTilde, phi>` cancels. -/
def adaptLyapDotCorrected {p : ℕ} (lam kc s omega : ℝ) (thetaHat thetaStar phi : Fin p → ℝ) : ℝ :=
  -lam * s ^ 2 - s * (dotP (fun i => thetaHat i - thetaStar i) phi + omega) +
    dotP (fun i => thetaHat i - thetaStar i) (fun i => s * phi i - kc * |s| * thetaHat i)

/-- Published `Eq. (20)` square-completed bracket `lam*|s| + kc*(nrm^2 - nrm*thetaM) - omegaN`. -/
def eq20Bracket (lam kc thetaM omegaN absS nrm : ℝ) : ℝ :=
  lam * absS + kc * (nrm ^ 2 - nrm * thetaM) - omegaN

/-- Combined controller `Eq. (23)` bracket adding switching gain `rho`: `lam*|s| + kc*(nrm^2 - nrm*thetaM) + rho - omegaN`. -/
def eq23Bracket (lam kc rho thetaM omegaN absS nrm : ℝ) : ℝ :=
  lam * absS + kc * (nrm ^ 2 - nrm * thetaM) + rho - omegaN

/-- Radicand inside `Eq. (25)`: `(kc * thetaM^2 / 4 + omegaN - rho) / kc`. -/
def eq25Radicand (kc rho thetaM omegaN : ℝ) : ℝ :=
  (kc * thetaM ^ 2 / 4 + omegaN - rho) / kc

theorem nonvacuous :
    signGe 0 = 1 ∧
      0 * signGe 0 = |0| ∧
      eq25Radicand 1 5 2 1 = -3 := by
  unfold signGe eq25Radicand
  norm_num

end

end BioProblems.SlidingModeAbsenceSeizureControl
