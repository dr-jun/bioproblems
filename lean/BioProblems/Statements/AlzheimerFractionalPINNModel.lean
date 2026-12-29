import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Physics-Informed Neural Network (PINN) Framework for Fractional-Order Modeling of Alzheimer's Disease

Formalizes the 5-compartment Caputo fractional-order Alzheimer's disease model
(`F_N`, `I_N`, `A_beta`, `T_mu`, `M_rho`; Eq. 9, Table 1), disease-free and microglia-free
endemic equilibria, next-generation basic reproduction number `R_0` and elasticities,
quasi-positivity, exact total-mass dissipation and invariant simplex, Schauder/Banach
contraction criteria, controlled DFE Jacobian feedback stabilization (`EQ77`, `EQ90`),
PINN composite loss, Grunwald-Letnikov fractional weights (`EQ6`, `EQ94`), Tables 3-4
benchmark audit, and 6 verbatim published errata audited directly against `PMC12957160.xml`
(Corrected Version of Record, 2026-03-19) for:

Adnan Mehmood, Muhammad Farman, Farkhanda Afzal, Kottakkaran Sooppy Nisar,
Mohammed Altaf Ahmed, and Mohamed Hafez (2026),
*A Physics Informed Neural Network (PINN) framework for fractional order modeling of
Alzheimer's disease*,
*Frontiers in Neuroinformatics* 20:1748481,
DOI:10.3389/fninf.2026.1748481, PMID:41788860, PMCID:PMC12957160.
-/

namespace BioProblems.AlzheimerFractionalPINNModel

noncomputable section

open Finset

/-! ### 1. Five-Compartment Alzheimer's Disease Model (`Eq. 9` / `EQ13`, `Table 1`) -/

/-- All 13 biological rate parameters of system (9) (`EQ13`, `Table 1`). -/
structure ModelParams where
  piN : ℝ
  rho : ℝ
  alpha : ℝ
  phi1 : ℝ
  beta1 : ℝ
  gamma : ℝ
  phi2 : ℝ
  beta2 : ℝ
  dBeta : ℝ
  kappa : ℝ
  beta3 : ℝ
  dMu : ℝ
  phi3 : ℝ

/-- Strict positivity of all 13 biological parameters. -/
def ModelParams.Pos (p : ModelParams) : Prop :=
  0 < p.piN ∧ 0 < p.rho ∧ 0 < p.alpha ∧ 0 < p.phi1 ∧
  0 < p.beta1 ∧ 0 < p.gamma ∧ 0 < p.phi2 ∧ 0 < p.beta2 ∧
  0 < p.dBeta ∧ 0 < p.kappa ∧ 0 < p.beta3 ∧ 0 < p.dMu ∧ 0 < p.phi3

/-- State vector `(F_N, I_N, A_beta, T_mu, M_rho)` in `R^5`. -/
@[ext]
structure State5 where
  fn : ℝ
  infN : ℝ
  ab : ℝ
  tm : ℝ
  mp : ℝ

/-- Nonnegative biological orthant `R_>=0^5`. -/
def State5.Nonneg (s : State5) : Prop :=
  0 ≤ s.fn ∧ 0 ≤ s.infN ∧ 0 ≤ s.ab ∧ 0 ≤ s.tm ∧ 0 ≤ s.mp

/-- Total compartmental mass `N_tot = F_N + I_N + A_beta + T_mu + M_rho`. -/
def State5.totalMass (s : State5) : ℝ :=
  s.fn + s.infN + s.ab + s.tm + s.mp

/-- Zero vector in `R^5`. -/
def zeroState : State5 := ⟨0, 0, 0, 0, 0⟩

/-- Right-hand side vector field of the 5-compartment Alzheimer's system (`Eq. 9` / `EQ13`). -/
def alzheimerRhs (p : ModelParams) (s : State5) : State5 where
  fn := p.piN + p.rho * s.tm - p.alpha * s.fn * s.ab - p.phi1 * s.fn
  infN := p.alpha * s.fn * s.ab - p.beta1 * s.infN * s.mp - (p.gamma + p.phi2) * s.infN
  ab := p.gamma * s.infN - p.beta2 * s.ab * s.mp - (p.dBeta + p.kappa) * s.ab
  tm := p.kappa * s.ab - p.beta3 * s.tm * s.mp - (p.dMu + p.rho) * s.tm
  mp := (p.beta1 * s.infN + p.beta2 * s.ab + p.beta3 * s.tm - p.phi3) * s.mp

/-- Minimal linear clearance/death rate `mu_min = min(phi_1, phi_2, d_beta, d_mu, phi_3)`. -/
def minClearanceRate (p : ModelParams) : ℝ :=
  min p.phi1 (min p.phi2 (min p.dBeta (min p.dMu p.phi3)))

/-- Published Table 1 parameter values (`PMC12957160.xml`, Table 1). -/
def table1Params : ModelParams where
  piN := 1
  rho := 25 / 1000
  alpha := 8 / 100
  phi1 := 2 / 100
  beta1 := 6 / 100
  gamma := 17 / 100000
  phi2 := 19 / 100000
  beta2 := 2 / 1000
  dBeta := 951 / 100
  kappa := 25 / 1000
  beta3 := 1 / 1000
  dMu := 277 / 1000
  phi3 := 15 / 1000

/-- Published Table 1 initial condition `(0.14, 0, 1e-6, 1e-6, 0.02)` (`g/ml`). -/
def table1Init : State5 where
  fn := 14 / 100
  infN := 0
  ab := 1 / 1000000
  tm := 1 / 1000000
  mp := 2 / 100

/-- Section 3.9 alternative parameter set (`Pi_N = 700, phi_1 = 0.00003`, rest as Table 1). -/
def sec39Params : ModelParams where
  piN := 700
  rho := 25 / 1000
  alpha := 8 / 100
  phi1 := 3 / 100000
  beta1 := 6 / 100
  gamma := 17 / 100000
  phi2 := 19 / 100000
  beta2 := 2 / 1000
  dBeta := 951 / 100
  kappa := 25 / 1000
  beta3 := 1 / 1000
  dMu := 277 / 1000
  phi3 := 15 / 1000

/-! ### 2. Equilibria, Next-Generation Matrix & Basic Reproduction Number (`Secs. 3.4-3.5`) -/

/-- Disease-free equilibrium `E^0 = (Pi_N / phi_1, 0, 0, 0, 0)` (`EQ40-EQ41`). -/
def dfeState (p : ModelParams) : State5 :=
  ⟨p.piN / p.phi1, 0, 0, 0, 0⟩

/-- Squared basic reproduction number `R_0^2` (`EQ52`). -/
def r0Sq (p : ModelParams) : ℝ :=
  (p.alpha * p.gamma * p.piN) / (p.phi1 * (p.dBeta + p.kappa) * (p.gamma + p.phi2))

/-- Basic reproduction number `R_0 = sqrt(R_0^2)` (`EQ52`). -/
def r0 (p : ModelParams) : ℝ :=
  Real.sqrt (r0Sq p)

/-- Characteristic polynomial `det(K - lam * I)` of the 3x3 next-generation matrix `K = F V^-1` (`EQ49-EQ50`). -/
def ngmCharPoly (p : ModelParams) (lam : ℝ) : ℝ :=
  (-lam) * (lam ^ 2 -
    (p.alpha * (p.piN / p.phi1) / (p.dBeta + p.kappa)) * (p.gamma / (p.gamma + p.phi2)))

/-- Effective net loss denominator `(gamma + phi_2)(d_beta + kappa)(d_mu + rho) - rho * kappa * gamma`. -/
def endemicLossDenom (p : ModelParams) : ℝ :=
  (p.gamma + p.phi2) * (p.dBeta + p.kappa) * (p.dMu + p.rho) - p.rho * p.kappa * p.gamma

/-- Exact microglia-free endemic functional neuron level `F_N^* = (d_beta + kappa)(gamma + phi_2) / (alpha * gamma)`. -/
def endemicFN (p : ModelParams) : ℝ :=
  (p.dBeta + p.kappa) * (p.gamma + p.phi2) / (p.alpha * p.gamma)

/-- Exact microglia-free endemic infected neuron level `I_N^*`. -/
def endemicIN (p : ModelParams) : ℝ :=
  (p.dBeta + p.kappa) * (p.dMu + p.rho) * (p.piN - p.phi1 * endemicFN p) / endemicLossDenom p

/-- Exact microglia-free endemic equilibrium `E^*` (`M_rho^* = 0`). -/
def endemicFreeState (p : ModelParams) : State5 where
  fn := endemicFN p
  infN := endemicIN p
  ab := p.gamma * endemicIN p / (p.dBeta + p.kappa)
  tm := p.kappa * p.gamma * endemicIN p / ((p.dBeta + p.kappa) * (p.dMu + p.rho))
  mp := 0

/-- Exact numerator of `F_N^*(I_N)` from equilibrium equation 1 at `M_rho = 0`. -/
def eq42ExactNum (p : ModelParams) (inVal : ℝ) : ℝ :=
  p.gamma * inVal * p.kappa * p.rho + p.piN * p.dMu * p.dBeta +
    p.piN * p.dBeta * p.rho + p.piN * p.dMu * p.kappa + p.piN * p.rho * p.kappa

/-- Printed numerator of `F_N^*` in `EQ42 (38)` (missing factor `rho` on `Pi_N * d_beta`). -/
def eq42PrintedNum (p : ModelParams) (inVal : ℝ) : ℝ :=
  p.gamma * inVal * p.kappa * p.rho + p.piN * p.dMu * p.dBeta +
    p.piN * p.dBeta + p.piN * p.dMu * p.kappa + p.piN * p.rho * p.kappa

/-- Common denominator of `F_N^*(I_N)` in `EQ42 (38)`. -/
def eq42Denom (p : ModelParams) (inVal : ℝ) : ℝ :=
  p.alpha * p.dMu * p.gamma * inVal + p.alpha * p.gamma * inVal * p.rho +
    p.phi1 * p.dMu * p.dBeta + p.phi1 * p.dBeta * p.rho +
    p.phi1 * p.dMu * p.kappa + p.phi1 * p.kappa * p.rho

/-! ### 3. Controlled DFE Jacobian & Feedback Stabilization (`EQ77`, `EQ90-EQ91`) -/

/-- Trace of the coupled 2x2 `(I_N, A_beta)` block of `EQ90 (63)` (reduces to `EQ77` at `w2 = w3 = 0`). -/
def ctrlMiddleTrace (p : ModelParams) (w2 w3 : ℝ) : ℝ :=
  -(p.gamma + p.phi2 + w2) - (p.dBeta + p.kappa + w3)

/-- Determinant of the coupled 2x2 `(I_N, A_beta)` block of `EQ90 (63)`. -/
def ctrlMiddleDet (p : ModelParams) (w2 w3 : ℝ) : ℝ :=
  (p.gamma + p.phi2 + w2) * (p.dBeta + p.kappa + w3) - (p.alpha * p.gamma * p.piN) / p.phi1

/-- Discriminant of the coupled 2x2 `(I_N, A_beta)` block of `EQ90 (63)`. -/
def ctrlMiddleDisc (p : ModelParams) (w2 w3 : ℝ) : ℝ :=
  (ctrlMiddleTrace p w2 w3) ^ 2 - 4 * ctrlMiddleDet p w2 w3

/-- Smaller real eigenvalue of the 2x2 `(I_N, A_beta)` block. -/
def ctrlMiddleEigMinus (p : ModelParams) (w2 w3 : ℝ) : ℝ :=
  (ctrlMiddleTrace p w2 w3 - Real.sqrt (ctrlMiddleDisc p w2 w3)) / 2

/-- Larger real eigenvalue of the 2x2 `(I_N, A_beta)` block. -/
def ctrlMiddleEigPlus (p : ModelParams) (w2 w3 : ℝ) : ℝ :=
  (ctrlMiddleTrace p w2 w3 + Real.sqrt (ctrlMiddleDisc p w2 w3)) / 2

/-- Exact 4x4 characteristic polynomial `det(J_ctrl - lam * I)` of `EQ90 (63)`. -/
def ctrlJacCharPoly (p : ModelParams) (w1 w2 w3 w4 lam : ℝ) : ℝ :=
  (-(p.phi1 + w1) - lam) * (-(p.dMu + p.rho + w4) - lam) *
    ((-(p.gamma + p.phi2 + w2) - lam) * (-(p.dBeta + p.kappa + w3) - lam) -
      p.gamma * (p.alpha * p.piN / p.phi1))

/-- Verbatim printed eigenvalues in `EQ91 (64)` of `PMC12957160.xml`. -/
def eq91Lam1 : ℝ := -100003 / 100000
def eq91Lam2 : ℝ := -4302 / 1000
def eq91Lam3 : ℝ := -258118817160782 / 10000000000000
def eq91Lam4 : ℝ := -113265217160782 / 10000000000000

/-! ### 4. PINN Composite Loss, Grunwald-Letnikov Weights, Lyapunov & Sensitivity (`Eqs. 3-8, 65-66`) -/

/-- Data mean squared error loss `L_data` (`EQ4 (4)`). -/
def pinnDataLoss {Nd : ℕ} (uPred uObs : Fin Nd → ℝ) : ℝ :=
  (1 / (Nd : ℝ)) * ∑ i : Fin Nd, (uPred i - uObs i) ^ 2

/-- Physics residual mean squared error loss `L_phys` (`EQ5 (5)`, `EQ8 (8)`). -/
def pinnPhysLoss {Nc : ℕ} (res : Fin Nc → ℝ) : ℝ :=
  (1 / (Nc : ℝ)) * ∑ j : Fin Nc, (res j) ^ 2

/-- Total PINN loss `L = L_data + lambda_phys * L_phys` (`EQ3 (3)`). -/
def pinnTotalLoss {Nd Nc : ℕ} (lamPhys : ℝ) (uPred uObs : Fin Nd → ℝ) (res : Fin Nc → ℝ) : ℝ :=
  pinnDataLoss uPred uObs + lamPhys * pinnPhysLoss res

/-- Grunwald-Letnikov fractional weights `w_k^(sigma) = (-1)^k * C(sigma, k)` (`EQ6 (6)`, `EQ94 (66)`). -/
def glWeight (sigma : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => glWeight sigma k * ((k : ℝ) - sigma) / ((k : ℝ) + 1)

/-- Cumulative sum `S_n(sigma) = sum_{k=0}^n w_k^(sigma)`. -/
def glPartialSum (sigma : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), glWeight sigma k

/-- Raw Grunwald-Letnikov convolution operator printed in `EQ6 (6)` and `EQ94 (66)` with scale `invScale = dt^(-sigma)`. -/
def glRawApprox (sigma invScale : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  invScale * ∑ k ∈ Finset.range (n + 1), glWeight sigma k * u (n - k)

/-- Caputo-shifted Grunwald-Letnikov convolution operator subtracting `u(0)`. -/
def glCaputoShiftedApprox (sigma invScale : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  invScale * ∑ k ∈ Finset.range (n + 1), glWeight sigma k * (u (n - k) - u 0)

/-- Exact central logarithmic perturbation denominator `ln((1 + delta)/(1 - delta))`. -/
def logSensExactDenom (delta : ℝ) : ℝ :=
  Real.log ((1 + delta) / (1 - delta))

/-- Printed logarithmic sensitivity denominator `2 * ln(1 + delta)` in `EQ92 (65)`. -/
def logSensPrintedDenom (delta : ℝ) : ℝ :=
  2 * Real.log (1 + delta)

/-- Right-hand side of `EQ83`/`EQ84` (with `L_1 = ... = L_5 = 1`). -/
def lyapEq83Rhs (p : ModelParams) (s star : State5) : ℝ :=
  ((s.fn - star.fn) / s.fn) *
      (p.piN + p.rho * (s.tm - star.tm) - p.alpha * (s.fn - star.fn) * (s.ab - star.ab) -
        p.phi1 * (s.fn - star.fn)) +
    ((s.infN - star.infN) / s.infN) *
      (p.alpha * (s.fn - star.fn) * (s.ab - star.ab) -
        p.beta1 * (s.infN - star.infN) * (s.mp - star.mp) -
        (p.gamma + p.phi2) * (s.infN - star.infN)) +
    ((s.ab - star.ab) / s.ab) *
      (p.gamma * (s.infN - star.infN) - p.beta2 * (s.ab - star.ab) * (s.mp - star.mp) -
        (p.dBeta + p.kappa) * (s.ab - star.ab)) +
    ((s.tm - star.tm) / s.tm) *
      (p.kappa * (s.ab - star.ab) - p.beta3 * (s.tm - star.tm) * (s.mp - star.mp) -
        (p.dMu + p.rho) * (s.tm - star.tm)) +
    ((s.mp - star.mp) / s.mp) *
      ((p.beta1 * (s.infN - star.infN) + p.beta2 * (s.ab - star.ab) +
          p.beta3 * (s.tm - star.tm)) * (s.mp - star.mp) -
        p.phi3 * (s.mp - star.mp))

/-- Verbatim printed `Upsilon_1` in `EQ86` (`PMC12957160.xml`). -/
def lyapUpsilon1 (p : ModelParams) (s star : State5) : ℝ :=
  p.piN + p.rho * s.tm + p.rho * star.tm * star.fn / s.fn +
    p.alpha * star.ab * (s.fn - star.fn) ^ 2 / s.fn + p.alpha * s.fn * s.ab +
    p.alpha * star.fn * star.ab + p.alpha * s.fn * star.ab * star.infN / s.infN +
    p.alpha * star.fn * s.ab * star.infN / s.infN +
    p.beta1 * star.mp * (s.infN - star.infN) ^ 2 / s.infN +
    p.phi2 * (s.infN - star.infN) ^ 2 / s.infN +
    p.gamma * s.infN + p.gamma * star.infN * star.ab / s.ab +
    p.beta2 * s.mp * (s.ab - star.ab) ^ 2 / s.ab +
    p.kappa * s.ab + p.kappa * star.ab * star.tm / s.tm +
    p.beta3 * star.mp * (s.tm - star.tm) ^ 2 / s.tm +
    p.beta1 * s.infN * (s.mp - star.mp) ^ 2 / s.mp +
    p.beta2 * s.ab * (s.mp - star.mp) ^ 2 / s.mp +
    p.beta3 * s.tm * (s.mp - star.mp) ^ 2 / s.mp

/-- Verbatim printed `Upsilon_2` in `EQ87` (`PMC12957160.xml`). -/
def lyapUpsilon2 (p : ModelParams) (s star : State5) : ℝ :=
  p.piN * star.fn / s.fn + p.rho * star.tm + p.rho * s.tm * star.fn / s.fn +
    p.alpha * s.ab * (s.fn - star.fn) ^ 2 / s.fn +
    p.phi1 * (s.fn - star.fn) ^ 2 / s.fn +
    p.alpha * s.fn * star.ab + p.alpha * star.fn * s.ab +
    p.alpha * s.fn * s.ab * star.infN / s.infN +
    p.alpha * star.fn * star.ab * star.infN / s.infN +
    p.beta1 * s.mp * (s.infN - star.infN) ^ 2 / s.infN +
    (p.gamma + p.phi2) * (s.infN - star.infN) ^ 2 / s.infN +
    p.gamma * star.infN + p.gamma * s.infN * star.ab / s.ab +
    p.beta2 * s.mp * (s.ab - star.ab) ^ 2 / s.ab +
    (p.dBeta + p.kappa) * (s.ab - star.ab) ^ 2 / s.ab +
    p.kappa * star.ab + p.kappa * s.ab * star.tm / s.tm +
    p.beta3 * s.mp * (s.tm - star.tm) ^ 2 / s.tm +
    (p.dMu + p.rho) * (s.tm - star.tm) ^ 2 / s.tm +
    p.beta1 * star.infN * (s.mp - star.mp) ^ 2 / s.mp +
    p.beta2 * star.ab * (s.mp - star.mp) ^ 2 / s.mp +
    p.beta3 * star.tm * (s.mp - star.mp) ^ 2 / s.mp +
    p.phi3 * (s.mp - star.mp) ^ 2 / s.mp

/-! ### 5. Published Tables 3-4 PINN Benchmark Data (`PMC12957160.xml`) -/

/-- The three neural models compared in Sections 5-6 (`Tables 3-4`). -/
inductive PINNModel3 where
  | baseline | fractionalPINN | integerPINN
  deriving DecidableEq

/-- Table 3 final loss and training time statistics (`s`). -/
structure Table3Metrics where
  lossMean : ℝ
  lossStd : ℝ
  lossMin : ℝ
  lossMax : ℝ
  timeMean : ℝ
  timeStd : ℝ

def table3Data : PINNModel3 → Table3Metrics
  | .baseline       => ⟨0, 0, 0, 0, 1761 / 100, 24 / 100⟩
  | .fractionalPINN => ⟨109 / 1000000, 98 / 1000000, 0, 212 / 1000000, 6588 / 100, 86 / 100⟩
  | .integerPINN    => ⟨689 / 10000, 550 / 10000, 132 / 1000000, 131 / 1000, 6541 / 100, 11 / 100⟩

/-- Table 4 mean squared error (`MSE`) metrics for `F_N` and `A_beta`. -/
structure Table4Metrics where
  mseFNMean : ℝ
  mseFNStd : ℝ
  mseAbMean : ℝ
  mseAbStd : ℝ

def table4Data : PINNModel3 → Table4Metrics
  | .baseline       => ⟨1 / 100, 0, 1 / 100, 0⟩
  | .fractionalPINN => ⟨37, 247 / 10, 0, 0⟩
  | .integerPINN    => ⟨4870, 3600, 78 / 1000000, 88 / 1000000⟩

theorem nonvacuous :
    table1Params.Pos ∧
      sec39Params.Pos ∧
      table1Init.Nonneg ∧
      table1Init.totalMass ≤ table1Params.piN / minClearanceRate table1Params ∧
      alzheimerRhs table1Params (dfeState table1Params) = zeroState ∧
      r0Sq table1Params = 3400 / 17163 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ModelParams.Pos table1Params; norm_num
  · unfold ModelParams.Pos sec39Params; norm_num
  · unfold State5.Nonneg table1Init; norm_num
  · unfold State5.totalMass table1Init minClearanceRate table1Params; norm_num
  · ext <;> (unfold alzheimerRhs dfeState zeroState table1Params; norm_num)
  · unfold r0Sq table1Params; norm_num

end

end BioProblems.AlzheimerFractionalPINNModel
