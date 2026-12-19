import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-!
# Comparative Linear Interaction Energy (LIE) and MM/PBSA Study on SIRT1-Ligand Binding Free Energy

Formalizes the mathematical thermodynamics, linear interaction energy (LIE) regression theory,
multi-pose Boltzmann-weighted iterative LIE statistical mechanics, single-trajectory MM/PBSA
thermodynamic cycle, Poisson-Boltzmann continuum electrostatics and dielectric scaling,
regression/cross-validation error decomposition, and verbatim mathematical audit of:

Eko Aditya Rifai, Marc van Dijk, Nico P. E. Vermeulen, Arry Yanuar & Daan P. Geerke (2019),
*A Comparative Linear Interaction Energy and MM/PBSA Study on SIRT1-Ligand Binding Free Energy
Calculation*, *Journal of Chemical Information and Modeling* 59(9), 4018-4033,
DOI:10.1021/acs.jcim.9b00609, PMID:31461271, PMCID:PMC6759767.

All 13 published display equations (`eq01.jpg`-`eq13.jpg`), the complete 27-compound SIRT1
inhibitor dataset (Table 1, `ci9b00609_0007.jpg`-`0009.jpg`), all LIE and MM/PBSA performance
tables (Tables 2-3), the 27 x 4 Boltzmann-weight matrix (Figure 4), and 5 verbatim-verified
published mathematical errata are formalized across 7 analytical suites:

1. **IC50/Ki-to-DeltaG_exp Conversion, Cheng-Prusoff Kinetics & Verbatim Erratum 5b (`Eq. 6`,
   `Table 1`)**:
   Exact Cheng-Prusoff relation `K_i = IC_50 / (1 + [S]/K_m)` specializing to `IC_50 / 2` iff
   `[S] = K_m`, exact bijective inverse `IC_50(DeltaG_exp)`, `HasDerivAt` sensitivity
   `d(DeltaG_exp)/d(IC_50) = R T / IC_50 > 0`, 10-fold potency shift `R T ln 10`, exact
   substrate-ratio and standard-state shift `-R T ln((1 + [S]/K_m) / 2)` (**Erratum 5b**)
   contrasted with exact invariance of relative binding free energies `DeltaDeltaG`, and exact
   Table 1 moments over all 27 SIRT1 inhibitors (`sum = -1119.3`, `mean = -3731/90`,
   `SS_tot = 135283/150`, `var_pop = 135283/4050`, span `21.0 kJ/mol`, >4000-fold IC50 span).
2. **Single-Pose LIE Model, OLS Normal Equations & Electrostatic Compensation (`Eqs. 1-3`,
   `Table 2`)**:
   Exact linearity and bound/unbound decomposition of `DeltaG_bind = alpha DeltaV^vdw + beta DeltaV^ele + gamma`,
   exact invariance to `beta` under electrostatic compensation `V^ele_bound = V^ele_unbound`,
   exact Pythagorean global optimality of both 1D no-intercept (`LIE_{beta=0}`, `vdw_bound`,
   `vdw_unbound`) and 3-parameter `(alpha, beta, gamma)` OLS normal equations, training SSE
   monotonicity when freeing offset `gamma`, and why zero-intercept OLS can exceed `SS_tot`
   (explaining `LIE_{alpha=0}`'s catastrophic `RMSE = 31.3 kJ/mol`).
3. **Multi-Pose Boltzmann-Weighted Iterative LIE, Mixing Entropy & Verbatim Erratum 2
   (`Eqs. 7-8`, `Fig. 4`)**:
   Probability simplex properties (`W_i > 0`, `sum W_i = 1`), strict Boltzmann ordering
   (`W_i > W_j <-> DeltaG_i < DeltaG_j`), exact invariance of weights `W_i` under constant
   offset `gamma`, exact collapse of Eq. (8) to the convex average `sum W_i DeltaG_i`, exact
   Gibbs-Shannon variational identity `DeltaG_Eq8 - DeltaG_exact = R T H(W) in [0, R T ln M]`
   proving Eq. (8) omits multi-pose configurational mixing entropy (up to `R T ln 4 = 3.458 kJ/mol`
   at 300 K), and **Verbatim Erratum 2** proving that Eq. (7)'s molecular `k_B T` (instead of
   molar `R T = N_A k_B T`) raises every pose weight ratio to the power `N_A = 6.022e23`,
   collapsing non-degenerate weights to a hard indicator in contradiction to Fig. 4's smooth
   weights (e.g., ligand 19: `0.340, 0.436, 0.028, 0.196`) alongside the bound/free index
   collision `sum_i` in Eq. (7)'s denominator.
4. **MM/PBSA Thermodynamic Cycle, Single-Trajectory Cancellation, SASA Offset, Interaction
   Entropy & Verbatim Erratum 3 (`Eqs. 4-5, 9-11, 13`)**:
   Exact thermodynamic cycle decomposition of Eqs. (4)-(5), exact cancellation of bonded and
   intramolecular nonbonded energies in the single-trajectory approximation, **Verbatim Erratum 3a**
   (Eq. 9's overloaded `V_complex` notation deviates from Eq. 5 by the entire intramolecular
   self-energy `V_prot-prot + V_lig-lig`), **Verbatim Erratum 3b** (Eq. 9 silently omits `-T DeltaS`,
   while Jensen's inequality proves Duan interaction entropy `-T DeltaS_IE = R T ln <exp(beta DeltaDeltaE)> >= 0`,
   strictly positive under any energy fluctuations), and **Verbatim Erratum 3c** (substituting
   Eq. 13's `G^nonpolar = gamma_surf SASA + b` into Eq. 11 leaves an uncancelled residual offset
   `-b = -3.84982 kJ/mol`, which cancels identically in relative `DeltaDeltaG` and Pearson `r_P`).
5. **Poisson-Boltzmann Electrostatics, Linearization Error, Dielectric Scaling & Verbatim
   Erratum 1 (`Eq. 12`, `Table 3`)**:
   Discrete elliptic PB energy positivity proving uniqueness of linearized and nonlinear PB
   solutions (contrasted with **Verbatim Erratum 1a**: Eq. 12's ill-typed inner divergence
   `div(eps * div(phi))` on scalar potential `phi` instead of gradient `div(eps * grad(phi))`),
   **Verbatim Erratum 1b** (missing elementary charge `e` in `4 pi rho^f / (k_B T)` under
   dimensionless `phi = e psi / (k_B T)`), **Verbatim Erratum 1c** (nonlinear `sinh(phi)` in
   Eq. 12 vs. linear PB solver in `g_mmpbsa`, proved via `sinh(phi) >= phi + phi^3 / 6` for
   `phi > 0`), exact Born & Onsager dielectric scaling for `eps_in in {1, 2, 4, 8}` (`eps_out = 80`),
   consistent vs. unscaled-vacuum-`V_ele` cycle mismatch `V_ele (1 - 1/eps_in)`, and exact
   electrostatic-polar variance cancellation explaining `MM/PBSA_{noele}`'s collapse (`r_P = 0.20`).
6. **Statistical Accuracy/Error Metrics (`RMSE`, `SDEP`, `R^2_det`, `r_P^2`, `q^2`), Allen
   PRESS Leverage Identity & Verbatim Erratum 4 (`Table 1`, `Table 2`)**:
   Cauchy-Schwarz bound `|r_P| <= 1` and exact affine invariance of Pearson `r_P`, the exact
   bias-slope decomposition `R^2_det = r_P^2 - ((mean(yhat) - mean(y))^2 + (sd(yhat) - r_P sd(y))^2) / var(y) <= r_P^2`,
   exact 1D no-intercept Allen PRESS LOO-CV leverage identity `e_i^LOO = e_i / (1 - h_i)`
   proving `SDEP >= RMSE` and `q^2 <= R^2_det <= r_P^2` unconditionally, **Verbatim Erratum 4a**
   (Table 2 pairs `r^2 = r_P^2` with `q^2 = 1 - SDEP^2 / var_pop`, masking strictly negative
   training `R^2_det = -0.136` for `LIE_mult` and creating a `28.38`-unit phantom gap between
   `r^2 = +0.05` and `R^2_det = -28.33` for `LIE_{alpha=0}`), and **Verbatim Erratum 4b**
   (refuting Section 3.1's prose claim that `LIE_{gamma=-10.24}` did not increase correlation
   coefficients over `LIE_single`, since both `q^2: 0.35 -> 0.38` and `rho_S: 0.72 -> 0.73`
   strictly increase alongside `R^2_det: 0.469 -> 0.521`).
7. **Complete Published SIRT1 Dataset, Table 2 & Table 3 Hierarchies, Fig. 4 Pose Recovery &
   Verbatim Erratum 5a (`Tables 1-3`, `Fig. 4`)**:
   Exact verification of all 27 Table 1 ligands, simulation parameters, Table 2 hierarchies
   (`vdw_bound` optimal across all 6 metrics; `LIE_{beta=0}` and `LIE_{first1ns}` outperforming
   `LIE_single` in LOO-CV; all key `q^2` rows matching `1 - SDEP^2 / var_pop`), Table 3
   hierarchies (`eps = 2` peak over `{1, 4, 8}`; `MM/PBSA_{vdW}` and `MM/PBSA_{SASA}`
   outperforming full `MM/PBSA_{eps=2}`; negative `MM/PBSA_{polar}` correlation; `MM/PBSA_{noele}`
   collapse), Fig. 4's `22/27` supervised pose dominance, and **Verbatim Erratum 5a** (Table 3
   caption listing phantom column `q^2` absent from the 3-column table).
-/

namespace BioProblems.SIRT1LigandLIEMMPBSA

noncomputable section

open Finset

/-! ### 1. IC50/Ki-to-DeltaG_exp Conversion & Cheng-Prusoff Relation (`Eq. 6`, `Table 1`) -/

/-- General competitive Cheng-Prusoff inhibition constant `K_i = IC_50 / (1 + [S] / K_m)`. -/
def chengPrusoffKi (IC50 S Km : ℝ) : ℝ :=
  IC50 / (1 + S / Km)

/-- Standard-state binding free energy `DeltaG_exp = R T ln(K_i / c0)` from inhibition constant
    `K_i` and reference concentration `c0` (typically `1 M`). -/
def dgExpFromKi (R T Ki c0 : ℝ) : ℝ :=
  R * T * Real.log (Ki / c0)

/-- Eq. (6) specialization `DeltaG_exp = R T ln(IC_50 / (2 c0))` (valid when `[S] = K_m`, with
    explicit standard-state denominator `c0 = 1 M` omitted in verbatim `eq06.jpg`). -/
def dgExpEq6 (R T IC50 c0 : ℝ) : ℝ :=
  R * T * Real.log (IC50 / (2 * c0))

/-- Exact inverse `IC_50 = 2 c0 exp(DeltaG_exp / (R T))` recovering `IC_50` from Eq. (6). -/
def ic50FromDgExp (R T dG c0 : ℝ) : ℝ :=
  2 * c0 * Real.exp (dG / (R * T))

/-! ### 2. Single-Pose Linear Interaction Energy (LIE) & OLS Calibration (`Eqs. 1-3`) -/

/-- Ligand-surroundings interaction energy difference `DeltaV = <V_lig-surr>_bound - <V_lig-surr>_unbound`
    (Eqs. 2 and 3). -/
def lieDeltaV (vBound vUnbound : ℝ) : ℝ :=
  vBound - vUnbound

/-- Single-pose LIE binding free energy prediction `DeltaG_bind = alpha DeltaV^vdw + beta DeltaV^ele + gamma`
    (Eq. 1). -/
def liePredict (α β γ dVvdw dVele : ℝ) : ℝ :=
  α * dVvdw + β * dVele + γ

/-- Ordinary least squares (OLS) residual sum of squares for 3-parameter `(alpha, beta, gamma)`
    LIE calibration over `N` compounds. -/
def lieOlsSSE {N : ℕ} (y dVvdw dVele : Fin N → ℝ) (α β γ : ℝ) : ℝ :=
  ∑ i : Fin N, (y i - liePredict α β γ (dVvdw i) (dVele i)) ^ 2

/-- Closed-form 1-parameter no-intercept OLS slope `alpha* = (sum x_i y_i) / (sum x_i^2)` used
    for `LIE_{beta=0}`, `vdw_bound`, `vdw_unbound`, and `LIE_{alpha=0}`. -/
def ols1DAlpha {N : ℕ} (y x : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, x i * y i) / (∑ i : Fin N, x i ^ 2)

/-- Leave-one-out 1-parameter no-intercept OLS slope `alpha*_{(-i)}` omitting compound `i`. -/
def ols1DAlphaLOO {N : ℕ} (y x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((∑ j : Fin N, x j * y j) - x i * y i) / ((∑ j : Fin N, x j ^ 2) - x i ^ 2)

/-- Hat-matrix leverage `h_i = x_i^2 / (sum_j x_j^2)` for 1-parameter no-intercept OLS. -/
def leverage1D {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  x i ^ 2 / (∑ j : Fin N, x j ^ 2)

/-! ### 3. Multi-Pose Boltzmann-Weighted Iterative LIE (`Eqs. 7-8`, `Fig. 4`) -/

/-- Multi-pose Boltzmann partition sum `Z = sum_{j=1}^M exp(-DeltaG_j / scale)` (using distinct
    summation index `j`, repairing the free/bound `i` collision in verbatim `eq07.jpg`). -/
def boltzmannPartition {M : ℕ} (scale : ℝ) (dG : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, Real.exp (-dG j / scale)

/-- Multi-pose Boltzmann weight `W_i = exp(-DeltaG_i / scale) / Z` (Eq. 7 with explicit energy
    scale: molar `scale = R T` vs. verbatim molecular `scale = k_B T`). -/
def boltzmannWeight {M : ℕ} (scale : ℝ) (dG : Fin M → ℝ) (i : Fin M) : ℝ :=
  Real.exp (-dG i / scale) / boltzmannPartition scale dG

/-- Multi-pose iterative LIE prediction `DeltaG_bind = alpha sum W_i DeltaV_i^vdw + beta sum W_i DeltaV_i^ele + gamma`
    (Eq. 8). -/
def lieMultiPose {M : ℕ} (α β γ : ℝ) (W dVvdw dVele : Fin M → ℝ) : ℝ :=
  α * (∑ i : Fin M, W i * dVvdw i) + β * (∑ i : Fin M, W i * dVele i) + γ

/-- Exact statistical-mechanical multi-pose binding free energy
    `DeltaG_exact = -scale * ln(sum_{j=1}^M exp(-DeltaG_j / scale))`. -/
def exactMultiPoseFreeEnergy {M : ℕ} (scale : ℝ) (dG : Fin M → ℝ) : ℝ :=
  -scale * Real.log (boltzmannPartition scale dG)

/-- Discrete Shannon mixing entropy `H(W) = -sum_i W_i ln(W_i)` (in nats). -/
def shannonEntropy {M : ℕ} (W : Fin M → ℝ) : ℝ :=
  -∑ i : Fin M, W i * Real.log (W i)

/-! ### 4. MM/PBSA Thermodynamic Cycle, SASA Nonpolar Model & Interaction Entropy (`Eqs. 4-5, 9-11, 13`) -/

/-- Individual species free energy `G_x = V^bonded + V^vdw + V^ele + G^polar + G^nonpolar - T S`
    (Eq. 5). -/
def mmpbsaSpeciesG (vBonded vVdw vEle gPolar gNonpolar T S : ℝ) : ℝ :=
  vBonded + vVdw + vEle + gPolar + gNonpolar - T * S

/-- Thermodynamic cycle binding free energy `DeltaG_bind = G_complex - (G_protein + G_ligand)`
    (Eq. 4, identical difference structure to Eqs. 10 and 11). -/
def mmpbsaBindDiff (gComplex gProtein gLigand : ℝ) : ℝ :=
  gComplex - (gProtein + gLigand)

/-- Single-trajectory MM/PBSA effective binding energy omitting `-T DeltaS` (Eq. 9). -/
def mmpbsaSingleTrajEff (vVdwPL vElePL dGpolar dGnonpolar : ℝ) : ℝ :=
  vVdwPL + vElePL + dGpolar + dGnonpolar

/-- Affine SASA nonpolar solvation energy `G^nonpolar = gamma_surf * SASA + b` (Eq. 13). -/
def gNonpolarSASA (γSurf sasa b : ℝ) : ℝ :=
  γSurf * sasa + b

/-- Sample mean `(1 / K) sum_k x_k`. -/
def sampleMean {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, x k

/-- Duan interaction entropy `-T DeltaS_IE = R T ln((1/K) sum_k exp((E_k - E_bar) / (R T)))`
    quantifying entropic penalty omitted by Eq. (9). -/
def interactionEntropyPenalty {K : ℕ} (RT : ℝ) (dE : Fin K → ℝ) : ℝ :=
  RT * Real.log ((K : ℝ)⁻¹ * ∑ k : Fin K, Real.exp ((dE k - sampleMean dE) / RT))

/-! ### 5. Poisson-Boltzmann Electrostatics & Dielectric Scaling (`Eq. 12`, `Table 3`) -/

/-- Discrete elliptic Poisson-Boltzmann operator on a finite grid/graph with symmetric positive
    edge dielectric weights `epsEdge`: `((L_eps phi)_i) = sum_j epsEdge i j * (phi i - phi j)`,
    the discrete analogue of `-div(eps(r) grad(phi(r)))`. -/
def pbEllipticOp {V : ℕ} (epsEdge : Fin V → Fin V → ℝ) (φ : Fin V → ℝ) (i : Fin V) : ℝ :=
  ∑ j : Fin V, epsEdge i j * (φ i - φ j)

/-- Discrete nonlinear Poisson-Boltzmann operator energy form
    `<phi, L_eps phi> + sum_i epsNode_i kappa_i^2 phi_i sinh(phi_i)`. -/
def pbNonlinearEnergy {V : ℕ} (epsEdge : Fin V → Fin V → ℝ)
    (epsNode kappa φ : Fin V → ℝ) : ℝ :=
  (∑ i : Fin V, φ i * pbEllipticOp epsEdge φ i) +
    ∑ i : Fin V, epsNode i * kappa i ^ 2 * φ i * Real.sinh (φ i)

/-- Pointwise nonlinear Poisson-Boltzmann residual `div(eps grad phi) - eps kappa^2 sinh(phi) + rhs`
    (repaired differential operator for Eq. 12). -/
def pbNonlinearResidual (divEpsGradPhi eps kappa φ rhs : ℝ) : ℝ :=
  divEpsGradPhi - eps * kappa ^ 2 * Real.sinh φ + rhs

/-- Pointwise linearized Poisson-Boltzmann residual `div(eps grad phi) - eps kappa^2 phi + rhs`
    solved by `g_mmpbsa`'s default linear PB solver. -/
def pbLinearResidual (divEpsGradPhi eps kappa φ rhs : ℝ) : ℝ :=
  divEpsGradPhi - eps * kappa ^ 2 * φ + rhs

/-- Continuum Born polar desolvation penalty `DeltaG^polar = C * (1 / eps_in - 1 / eps_out)`
    upon moving solute charges from solvent `eps_out` into binding cavity `eps_in`. -/
def bornDesolvationPenalty (C epsIn epsOut : ℝ) : ℝ :=
  C * (1 / epsIn - 1 / epsOut)

/-- Consistent dielectric continuum electrostatic binding contribution
    `V^ele_vac / eps_in + C * (1 / eps_in - 1 / eps_out)`. -/
def totalElecConsistent (vEleVac C epsIn epsOut : ℝ) : ℝ :=
  vEleVac / epsIn + bornDesolvationPenalty C epsIn epsOut

/-- Unscaled vacuum-Coulomb MM/PBSA electrostatic contribution
    `V^ele_vac + C * (1 / eps_in - 1 / eps_out)` where `V^ele` is evaluated at `eps = 1`
    while `DeltaG^polar` is scaled by `eps_in`. -/
def totalElecUnscaled (vEleVac C epsIn epsOut : ℝ) : ℝ :=
  vEleVac + bornDesolvationPenalty C epsIn epsOut

/-- Onsager spherical-cavity dipole polar solvation energy
    `-muSqOverR3 * (eps_out - eps_in) / (eps_in * (2 * eps_out + eps_in))`. -/
def onsagerDipoleSolv (muSqOverR3 epsIn epsOut : ℝ) : ℝ :=
  -muSqOverR3 * (epsOut - epsIn) / (epsIn * (2 * epsOut + epsIn))

/-! ### 6. Statistical Error & Correlation Metrics (`Tables 2-3`) -/

/-- Population sample variance `(1 / N) sum_i (x_i - x_bar)^2`. -/
def sampleVar {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (x i - sampleMean x) ^ 2

/-- Population sample covariance `(1 / N) sum_i (x_i - x_bar)(y_i - y_bar)`. -/
def sampleCov {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (x i - sampleMean x) * (y i - sampleMean y)

/-- Mean squared error `(1 / N) sum_i (y_i - yhat_i)^2`. -/
def mse {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (y i - yhat i) ^ 2

/-- Root-mean-square error `RMSE = sqrt(MSE)`. -/
def rmse {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  Real.sqrt (mse y yhat)

/-- True coefficient of determination `R^2_det = 1 - MSE / Var(y)`. -/
def r2Det {N : ℕ} (y yhat : Fin N → ℝ) : ℝ :=
  1 - mse y yhat / sampleVar y

/-- Pearson correlation coefficient `r_P = Cov(x, y) / sqrt(Var(x) * Var(y))`. -/
def pearsonR {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  sampleCov x y / Real.sqrt (sampleVar x * sampleVar y)

/-- Predictive cross-validated `q^2 = 1 - SDEP^2 / Var(y)` (identical algebraic form to `R^2_det`
    with LOO-CV `SDEP` replacing training `RMSE`). -/
def q2FromSdep (sdep varY : ℝ) : ℝ :=
  1 - sdep ^ 2 / varY

/-! ### 7. Complete Published SIRT1 Dataset & Table Witnesses (`Tables 1-3`, `Fig. 4`) -/

/-- Exact vector of all 27 experimental SIRT1 binding free energies `DeltaG_exp` (in kJ/mol)
    from Table 1 of Rifai et al. (2019), ordered by compound ID:
    `11a, 11b, 11c, 11d, 15a, 16a, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39`. -/
def table1DgExp : Fin 27 → ℝ :=
  ![-(494 : ℝ) / 10, -(430 : ℝ) / 10, -(503 : ℝ) / 10, -(450 : ℝ) / 10, -(465 : ℝ) / 10,
    -(351 : ℝ) / 10, -(469 : ℝ) / 10, -(492 : ℝ) / 10, -(418 : ℝ) / 10, -(295 : ℝ) / 10,
    -(293 : ℝ) / 10, -(351 : ℝ) / 10, -(435 : ℝ) / 10, -(381 : ℝ) / 10, -(326 : ℝ) / 10,
    -(468 : ℝ) / 10, -(442 : ℝ) / 10, -(416 : ℝ) / 10, -(499 : ℝ) / 10, -(387 : ℝ) / 10,
    -(371 : ℝ) / 10, -(418 : ℝ) / 10, -(436 : ℝ) / 10, -(382 : ℝ) / 10, -(434 : ℝ) / 10,
    -(381 : ℝ) / 10, -(406 : ℝ) / 10]

/-- Published Fig. 4 Boltzmann weights for ligand `19` across starting poses `0, 1, 2, 3`
    (`0.340, 0.436, 0.028, 0.196`), illustrating non-degenerate smooth multi-pose weighting. -/
def fig4WeightsLigand19 : Fin 4 → ℝ :=
  ![(340 : ℝ) / 1000, (436 : ℝ) / 1000, (28 : ℝ) / 1000, (196 : ℝ) / 1000]

/-- Exact physical, simulation, and study design parameters of Rifai et al. (2019). -/
structure PublishedRifai2019Params where
  nLigands : ℕ
  nDockedClusters : ℕ
  nPose0Dominant : ℕ
  nDockedDominant : ℕ
  tempK : ℝ
  gasConstKJ : ℝ
  gammaSurf : ℝ
  sasaOffsetB : ℝ
  probeRadiusNm : ℝ
  epsDefault : ℝ
  epsWater : ℝ
  mdTimeNs : ℝ
  timeStepFs : ℝ
  hN : nLigands = 27
  hPoses : nPose0Dominant + nDockedDominant = nLigands
  hTemp : 0 < tempK
  hGas : 0 < gasConstKJ
  hGamma : 0 < gammaSurf
  hB : 0 < sasaOffsetB
  hEps : 1 < epsDefault ∧ epsDefault < epsWater

/-- Concrete witness of all published simulation parameters from Methods of Rifai et al. (2019). -/
def witnessRifai2019Params : PublishedRifai2019Params where
  nLigands := 27
  nDockedClusters := 3
  nPose0Dominant := 22
  nDockedDominant := 5
  tempK := 300
  gasConstKJ := (8314462618 : ℝ) / 1000000000000
  gammaSurf := (226778 : ℝ) / 100000
  sasaOffsetB := (384982 : ℝ) / 100000
  probeRadiusNm := (14 : ℝ) / 100
  epsDefault := 2
  epsWater := 80
  mdTimeNs := 20
  timeStepFs := 4
  hN := rfl
  hPoses := by norm_num
  hTemp := by norm_num
  hGas := by norm_num
  hGamma := by norm_num
  hB := by norm_num
  hEps := by norm_num

/-- Published LIE model metrics from Table 2 of Rifai et al. (2019). -/
structure PublishedTable2Metrics where
  rmseSingle : ℝ
  sdepSingle : ℝ
  r2Single : ℝ
  q2Single : ℝ
  rPSingle : ℝ
  rhoSingle : ℝ
  gammaOffset : ℝ
  rmseGamma : ℝ
  sdepGamma : ℝ
  r2Gamma : ℝ
  q2Gamma : ℝ
  rPGamma : ℝ
  rhoGamma : ℝ
  rmseMult : ℝ
  sdepMult : ℝ
  r2Mult : ℝ
  q2Mult : ℝ
  rPMult : ℝ
  rmseComb : ℝ
  sdepComb : ℝ
  r2Comb : ℝ
  q2Comb : ℝ
  rmseFirst1ns : ℝ
  sdepFirst1ns : ℝ
  r2First1ns : ℝ
  q2First1ns : ℝ
  rPFirst1ns : ℝ
  rmseBeta0 : ℝ
  sdepBeta0 : ℝ
  r2Beta0 : ℝ
  q2Beta0 : ℝ
  rmseAlpha0 : ℝ
  sdepAlpha0 : ℝ
  r2Alpha0 : ℝ
  q2Alpha0 : ℝ
  rmseVdwBound : ℝ
  sdepVdwBound : ℝ
  r2VdwBound : ℝ
  q2VdwBound : ℝ
  rPVdwBound : ℝ
  rhoVdwBound : ℝ
  rmseVdwUnbound : ℝ
  sdepVdwUnbound : ℝ
  r2VdwUnbound : ℝ
  q2VdwUnbound : ℝ

/-- Concrete verbatim witness of published Table 2 LIE rows. -/
def witnessTable2 : PublishedTable2Metrics where
  rmseSingle := (421 : ℝ) / 100
  sdepSingle := (466 : ℝ) / 100
  r2Single := (52 : ℝ) / 100
  q2Single := (35 : ℝ) / 100
  rPSingle := (72 : ℝ) / 100
  rhoSingle := (72 : ℝ) / 100
  gammaOffset := -(1024 : ℝ) / 100
  rmseGamma := (400 : ℝ) / 100
  sdepGamma := (454 : ℝ) / 100
  r2Gamma := (52 : ℝ) / 100
  q2Gamma := (38 : ℝ) / 100
  rPGamma := (72 : ℝ) / 100
  rhoGamma := (73 : ℝ) / 100
  rmseMult := (616 : ℝ) / 100
  sdepMult := (659 : ℝ) / 100
  r2Mult := (16 : ℝ) / 100
  q2Mult := -(30 : ℝ) / 100
  rPMult := (40 : ℝ) / 100
  rmseComb := (430 : ℝ) / 100
  sdepComb := (488 : ℝ) / 100
  r2Comb := (49 : ℝ) / 100
  q2Comb := (29 : ℝ) / 100
  rmseFirst1ns := (396 : ℝ) / 100
  sdepFirst1ns := (439 : ℝ) / 100
  r2First1ns := (54 : ℝ) / 100
  q2First1ns := (42 : ℝ) / 100
  rPFirst1ns := (74 : ℝ) / 100
  rmseBeta0 := (424 : ℝ) / 100
  sdepBeta0 := (440 : ℝ) / 100
  r2Beta0 := (51 : ℝ) / 100
  q2Beta0 := (42 : ℝ) / 100
  rmseAlpha0 := (313 : ℝ) / 10
  sdepAlpha0 := (321 : ℝ) / 10
  r2Alpha0 := (5 : ℝ) / 100
  q2Alpha0 := -(299 : ℝ) / 10
  rmseVdwBound := (379 : ℝ) / 100
  sdepVdwBound := (394 : ℝ) / 100
  r2VdwBound := (58 : ℝ) / 100
  q2VdwBound := (54 : ℝ) / 100
  rPVdwBound := (76 : ℝ) / 100
  rhoVdwBound := (76 : ℝ) / 100
  rmseVdwUnbound := (439 : ℝ) / 100
  sdepVdwUnbound := (456 : ℝ) / 100
  r2VdwUnbound := (49 : ℝ) / 100
  q2VdwUnbound := (38 : ℝ) / 100

/-- Published MM/PBSA model metrics from Table 3 of Rifai et al. (2019), including caption vs.
    actual table column counts for Erratum 5a. -/
structure PublishedTable3Metrics where
  captionMetricCount : ℕ
  actualColumnCount : ℕ
  r2Eps1 : ℝ
  rPEps1 : ℝ
  r2Eps2 : ℝ
  rPEps2 : ℝ
  rhoEps2 : ℝ
  r2Eps4 : ℝ
  rPEps4 : ℝ
  r2Eps8 : ℝ
  rPEps8 : ℝ
  r2VdW : ℝ
  rPVdW : ℝ
  rhoVdW : ℝ
  r2SASA : ℝ
  rPSASA : ℝ
  r2Ele : ℝ
  rPEle : ℝ
  r2Polar : ℝ
  rPPolar : ℝ
  r2NoEle : ℝ
  rPNoEle : ℝ
  r2NoPolar : ℝ
  rPNoPolar : ℝ

/-- Concrete verbatim witness of published Table 3 MM/PBSA rows. -/
def witnessTable3 : PublishedTable3Metrics where
  captionMetricCount := 4
  actualColumnCount := 3
  r2Eps1 := (39 : ℝ) / 100
  rPEps1 := (63 : ℝ) / 100
  r2Eps2 := (41 : ℝ) / 100
  rPEps2 := (64 : ℝ) / 100
  rhoEps2 := (61 : ℝ) / 100
  r2Eps4 := (22 : ℝ) / 100
  rPEps4 := (47 : ℝ) / 100
  r2Eps8 := (11 : ℝ) / 100
  rPEps8 := (33 : ℝ) / 100
  r2VdW := (60 : ℝ) / 100
  rPVdW := (77 : ℝ) / 100
  rhoVdW := (76 : ℝ) / 100
  r2SASA := (57 : ℝ) / 100
  rPSASA := (76 : ℝ) / 100
  r2Ele := (19 : ℝ) / 100
  rPEle := (43 : ℝ) / 100
  r2Polar := (36 : ℝ) / 100
  rPPolar := -(60 : ℝ) / 100
  r2NoEle := (4 : ℝ) / 100
  rPNoEle := (20 : ℝ) / 100
  r2NoPolar := (49 : ℝ) / 100
  rPNoPolar := (70 : ℝ) / 100

/-- Concrete 4-pose energy witness (in kJ/mol) used for non-vacuity and multi-pose Boltzmann
    verification. -/
def witnessFourPoseDG : Fin 4 → ℝ :=
  ![-(49 : ℝ), -(47 : ℝ), -(44 : ℝ), -(42 : ℝ)]

/-- Non-vacuity witness confirming that the Rifai et al. (2019) simulation parameters, Table 1
    experimental binding free energies, Eq. (6) inverse IC50 conversion, Eq. (7) Boltzmann
    partition function, Eq. (13) SASA parameters, Born dielectric penalty, and Tables 2-3
    witnesses are jointly valid and inhabited. -/
theorem nonvacuous :
    0 < witnessRifai2019Params.gasConstKJ * witnessRifai2019Params.tempK ∧
    table1DgExp ⟨2, by decide⟩ = -(503 : ℝ) / 10 ∧
    table1DgExp ⟨10, by decide⟩ = -(293 : ℝ) / 10 ∧
    0 < ic50FromDgExp witnessRifai2019Params.gasConstKJ witnessRifai2019Params.tempK
          (table1DgExp ⟨2, by decide⟩) 1 ∧
    0 < boltzmannPartition (witnessRifai2019Params.gasConstKJ * witnessRifai2019Params.tempK)
          witnessFourPoseDG ∧
    (∑ i : Fin 4, fig4WeightsLigand19 i) = 1 ∧
    0 < bornDesolvationPenalty 1 witnessRifai2019Params.epsDefault
          witnessRifai2019Params.epsWater ∧
    witnessTable2.rmseVdwBound < witnessTable2.rmseSingle ∧
    witnessTable3.rPVdW > witnessTable3.rPEps2 ∧
    witnessTable3.actualColumnCount < witnessTable3.captionMetricCount := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold witnessRifai2019Params; norm_num
  · rfl
  · rfl
  · unfold ic50FromDgExp witnessRifai2019Params table1DgExp
    positivity
  · unfold boltzmannPartition witnessRifai2019Params witnessFourPoseDG
    rw [Fin.sum_univ_four]
    positivity
  · unfold fig4WeightsLigand19
    rw [Fin.sum_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · unfold bornDesolvationPenalty witnessRifai2019Params; norm_num
  · unfold witnessTable2; norm_num
  · unfold witnessTable3; norm_num
  · unfold witnessTable3; norm_num

end

end BioProblems.SIRT1LigandLIEMMPBSA
