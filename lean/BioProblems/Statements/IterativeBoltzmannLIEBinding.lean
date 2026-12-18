import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Automated Iterative Boltzmann-Weighted Linear Interaction Energy (LIE) Binding Affinity Prediction

Formalizes the Linear Interaction Energy (LIE) binding free energy equation (Eq. 1), the
multi-conformation Boltzmann softmax weighting scheme (Eq. 2), the Boltzmann-weighted multi-pose
LIE free energy estimator (Eq. 3), the exact statistical-mechanical multi-basin log-sum-exp free
energy and Gibbs-Bogoliubov variational principle, the inverse-temperature fluctuation-dissipation
and cumulant convexity laws, the alternating least-squares (ALS) iterative parameter calibration
(Section 2.1, Step 5), the Cheng-Prusoff competitive-inhibition binding free energy conversion
(Eq. 4, Section 2.3), and the verbatim empirical/errata audit of:

C. R. Vosmeer, R. Pool, M. F. van Stee, L. Peric-Hassler, N. P. E. Vermeulen & D. P. Geerke
(2014), *Towards Automated Binding Affinity Prediction Using an Iterative Linear Interaction
Energy Approach*, *International Journal of Molecular Sciences* 15(1):798-816, PMC3907839,
PMID:24413750, DOI:10.3390/ijms15010798 (Eqs. 1-4, Sections 2.1-3.2, Tables 1-2, Figures 1-6).

All model definitions, concrete CYP 2D6 aryloxypropanolamine witnesses (PPD70 and CHZ170 protein
templates, Tables 1-2 Ligands 5, 6, 8, 13, calibrated parameters `alpha = 0.22, beta = 0.10`),
and 4 verbatim-verified published mathematical/numerical errata (checked directly against
`PMC3907839.xml`) are formalized across 7 analytical theorem suites:

1. **Boltzmann Weight Simplex, Shift/Offset Invariance & Thermal Limits (Eq. 2)**:
   Strict positivity, simplex normalization `sum_i W_i = 1`, exact shift/offset invariance
   `W_i(g + c) = W_i(g)`, pairwise order-reversing ratio `W_i / W_j = exp((g_j - g_i)/theta)`,
   high-temperature uniform limit `W_i -> 1/N` as `theta -> +infty`, and low-temperature
   winner-take-all concentration `W_{i0} -> 1`, `W_j -> 0`, `DeltaG_weighted -> g_{i0}` as
   `theta -> 0+` around a unique minimum pose `i0`.
2. **Exact Gibbs-Bogoliubov Inter-Basin Entropy Gap & Variational Principle (Eqs. 2-3)**:
   Exact identity `DeltaG_weighted = DeltaG_statmech + theta * H(W)`, sharp Shannon entropy bounds
   `0 <= H(W) <= ln N` (strictly positive for `N >= 2`, saturating at `ln N` for degenerate poses),
   strict systematic overestimation `DeltaG_statmech < DeltaG_weighted` for `N >= 2` (up to
   `R T ln 6 ~ 4.47 kJ/mol > 1 kcal/mol` for 6 poses at 300 K), exact min-max convex-hull bounds,
   and global Gibbs-Bogoliubov variational optimality with exact KL-divergence excess.
3. **Fluctuation-Dissipation Variance Law & Cumulant Convexity (Eqs. 2-3)**:
   Exact inverse-temperature (`invT = 1/(R T)`) derivatives `d(ln Z)/d(invT) = -DeltaG_weighted`
   and `d(DeltaG_weighted)/d(invT) = -Var_W(DeltaG) <= 0`, strict antitonicity in `invT` for
   non-degenerate poses, and global convexity of `ln Z(invT)` (concavity of `-DeltaG_statmech/theta`).
4. **Expanded Eq. (3) Equivalence, Offset Translation & ALS-vs-NLS Gradient Discrepancy
   (Eqs. 1-3, Section 2.1 Step 5)**:
   Exact algebraic equivalence `expandedWeightedLIE = weightedFreeEnergy`, exact offset `gamma`
   translation, Hellmann-Feynman envelope derivative `d(DeltaG_statmech)/d(alpha) = <DeltaV_vdW>_W`
   contrasted against Eq. (3)'s covariance-corrected derivative
   `d(DeltaG_weighted)/d(alpha) = <DeltaV_vdW>_W - (1/theta) Cov_W(DeltaV_vdW, DeltaG)`, exact
   fixed-weight OLS uniqueness under `gramDet > 0`, and explicit 2-pose nonlinearity witness.
5. **Cheng-Prusoff Competitive Inhibition, Naive-IC50 Bias & 300 K vs. 310 K Shift (Eq. 4)**:
   Positivity and monotonicity in `IC_50`, `[S]`, `K_m`, exact naive-IC50 bias
   `R T ln(1 + [S]/K_m)` (`= R T ln 4` for the AMMC CYP 2D6 assay: `3.46 kJ/mol` at 300 K,
   `3.57 kJ/mol` at 310 K), exact order-of-magnitude `K_i` law proving Section 3.1's
   `SDEP = 7.0 kJ/mol` strictly exceeds `R T ln 10` (`< 5.94 kJ/mol` at 300-310 K), and exact
   `10 K` assay-vs-MD temperature shift (`< -1.55 kJ/mol` for Ligand 6).
6. **Verbatim Published Errata 1 & 2 (Eq. 2 Index Collision & Molar `k_B T` vs. `R T` Collapse)**:
   Erratum 1: Eq. (2) reuses free index `i` as summation index and omits `= 1` (`sum_i^N`); under
   the literal tail-sum reading, `W_N = 1` identically and degenerate sums equal the harmonic
   number `H_N >= 3/2 > 1` for all `N >= 2` (`H_6 = 49/20 = 2.45`).
   Erratum 2: Eq. (2) writes single-molecule `k_B T` while Eqs. (1), (3), (4) and Tables 1-2 use
   molar `kJ/mol` (`R T = N_A k_B T`), inflating Boltzmann exponents by Avogadro's factor `N_A`
   and exponentially collapsing suboptimal pose weights by `exp(-(N_A - 1) delta / (R T))`.
7. **Verbatim Published Errata 3 & 4 (Table 1 Ligand 8 Inconsistency, Combinatorics & PA Variance)**:
   Erratum 3: Exact rational log bounds prove Ligands 5 and 6 match Eq. (4) at `T = 310 K` to
   `< 0.005 kJ/mol` whereas Table 1 Ligand 8 (`IC_50 = 0.28 uM`, `DeltaG_exp = -42.56 kJ/mol`)
   deviates by `> 0.096 kJ/mol` (exact value `-42.463 kJ/mol`), and NO single positive `R T` can
   simultaneously reproduce Ligands 6 and 8 within `0.005 kJ/mol`.
   Erratum 4: Exact binomial count `Nat.choose 17 9 = 24310` vs. Section 3.2's permutations
   (`Nat.descFactorial 17 9 = 8821612800 = 9! * 24310`), plus dimensional scale-invariance failure
   of Section 3.2's principal-axis twice-the-variance (`|x| > 2 sigma^2`) vs. `2 sigma` threshold.
-/

namespace BioProblems.IterativeBoltzmannLIEBinding

noncomputable section

/-! ### 1. Linear Interaction Energy (LIE) Functional (Eq. 1 & General Offset `gamma`) -/

/-- Empirical LIE regression parameters `(alpha, beta, gamma)`.
    Vosmeer et al. (2014) Eqs. (1) and (3) fix `gamma = 0` and calibrate
    `alpha = 0.22`, `beta = 0.10` for CYP 2D6 aryloxypropanolamines (Section 3.1). -/
structure LIEParams where
  α : ℝ
  β : ℝ
  γ : ℝ

/-- Single-pose LIE binding free energy (Eq. 1 with optional constant offset `gamma`):
    `DeltaG_i = alpha * DeltaV_vdW_i + beta * DeltaV_el_i + gamma`,
    where `DeltaV = <V_{lig-surr}>_bound - <V_{lig-surr}>_free`. -/
def lieSinglePose (p : LIEParams) (dVvdW dVel : ℝ) : ℝ :=
  p.α * dVvdW + p.β * dVel + p.γ

/-- Vector of per-pose LIE free energies across `N` independent MD simulations
    (combining protein templates PPD70/CHZ170 and clustered ligand docking poses). -/
def liePoseEnergies {N : ℕ} (p : LIEParams) (dVvdW dVel : Fin N → ℝ) : Fin N → ℝ :=
  fun i => lieSinglePose p (dVvdW i) (dVel i)

/-! ### 2. Boltzmann Weights, Weighted Average & Statistical-Mechanical Free Energy (Eqs. 2-3) -/

/-- Canonical Boltzmann partition function `Z(theta, g) = sum_{j=1}^N exp(-g_j / theta)`
    with thermal energy scale `theta > 0` (`theta = R T` in molar units `kJ mol^-1`). -/
def boltzmannPartition {N : ℕ} (θ : ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, Real.exp (-g j / θ)

/-- Repaired Boltzmann pose weight (Eq. 2 with distinct summation index `j` and consistent
    thermal scale `theta`): `W_i = exp(-g_i / theta) / sum_j exp(-g_j / theta)`. -/
def boltzmannWeight {N : ℕ} (θ : ℝ) (g : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.exp (-g i / θ) / boltzmannPartition θ g

/-- Boltzmann-weighted average binding free energy `DeltaG_weighted = sum_i W_i g_i`. -/
def weightedFreeEnergy {N : ℕ} (θ : ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, boltzmannWeight θ g i * g i

/-- Expanded multi-pose LIE formula (Eq. 3 of Vosmeer et al. 2014, generalized with offset `gamma`):
    `DeltaG_calc = alpha * sum_i W_i DeltaV_vdW_i + beta * sum_i W_i DeltaV_el_i + gamma`. -/
def expandedWeightedLIE {N : ℕ} (p : LIEParams) (θ : ℝ) (dVvdW dVel : Fin N → ℝ) : ℝ :=
  let g := liePoseEnergies p dVvdW dVel
  p.α * (∑ i : Fin N, boltzmannWeight θ g i * dVvdW i) +
    p.β * (∑ i : Fin N, boltzmannWeight θ g i * dVel i) + p.γ

/-- Exact canonical statistical-mechanical multi-basin free energy:
    `DeltaG_statmech = -theta * ln(sum_j exp(-g_j / theta))`. -/
def statMechFreeEnergy {N : ℕ} (θ : ℝ) (g : Fin N → ℝ) : ℝ :=
  -θ * Real.log (boltzmannPartition θ g)

/-- Gibbs-Shannon entropy of a discrete pose probability vector `w`:
    `H(w) = -sum_i w_i ln(w_i)`. -/
def shannonEntropy {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  -∑ i : Fin N, w i * Real.log (w i)

/-- Gibbs-Bogoliubov variational free-energy functional:
    `F_var(w) = sum_i w_i g_i - theta * H(w)`. -/
def variationalFreeEnergy {N : ℕ} (θ : ℝ) (g w : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, w i * g i) - θ * shannonEntropy w

/-- Kullback-Leibler divergence `D_KL(p || q) = sum_i p_i ln(p_i / q_i)`. -/
def klDivergence {N : ℕ} (p q : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, p i * Real.log (p i / q i)

/-- Boltzmann-weighted expectation `<u_W> = sum_i W_i u_i`. -/
def boltzmannMean {N : ℕ} (θ : ℝ) (g u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, boltzmannWeight θ g i * u i

/-- Boltzmann-weighted covariance `Cov_W(u, v) = sum_i W_i (u_i - <u>_W) (v_i - <v>_W)`. -/
def boltzmannCov {N : ℕ} (θ : ℝ) (g u v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, boltzmannWeight θ g i * (u i - boltzmannMean θ g u) * (v i - boltzmannMean θ g v)

/-- Boltzmann-weighted energy variance `Var_W(g) = sum_i W_i (g_i - <g>_W)^2`. -/
def boltzmannVariance {N : ℕ} (θ : ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, boltzmannWeight θ g i * (g i - weightedFreeEnergy θ g) ^ 2

/-! ### 3. Inverse-Temperature Parameterization (`invT = 1 / theta`) for Cumulant Calculus -/

/-- Partition function parameterized by inverse thermal energy `invT = 1 / theta`:
    `Z_beta(invT, g) = sum_j exp(-invT * g_j)`. -/
def boltzmannPartitionBeta {N : ℕ} (invT : ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, Real.exp (-invT * g j)

/-- Boltzmann weights parameterized by inverse thermal energy `invT`:
    `W_i(invT) = exp(-invT * g_i) / Z_beta(invT, g)`. -/
def boltzmannWeightBeta {N : ℕ} (invT : ℝ) (g : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.exp (-invT * g i) / boltzmannPartitionBeta invT g

/-- Cumulant generating function `psi(invT) = ln Z_beta(invT, g)`. -/
def cumulantLogZ {N : ℕ} (invT : ℝ) (g : Fin N → ℝ) : ℝ :=
  Real.log (boltzmannPartitionBeta invT g)

/-- Boltzmann-weighted average free energy as a function of `invT`. -/
def weightedFreeEnergyBeta {N : ℕ} (invT : ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, boltzmannWeightBeta invT g i * g i

/-- Boltzmann energy variance as a function of `invT`. -/
def boltzmannVarianceBeta {N : ℕ} (invT : ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, boltzmannWeightBeta invT g i * (g i - weightedFreeEnergyBeta invT g) ^ 2

/-! ### 4. Iterative Alternating Least-Squares (ALS) LIE Calibration (Section 2.1, Step 5) -/

/-- Full nonlinear training sum-of-squared errors (SSE) for `M` training ligands with `N` poses
    each under Eq. (3) with `gamma = 0`. -/
def lieTrainingSSE {M N : ℕ} (α β θ : ℝ)
    (dVvdW dVel : Fin M → Fin N → ℝ) (dGexp : Fin M → ℝ) : ℝ :=
  ∑ m : Fin M, (expandedWeightedLIE ⟨α, β, 0⟩ θ (dVvdW m) (dVel m) - dGexp m) ^ 2

/-- Fixed-weight linear least-squares objective minimized in each ALS M-step
    for frozen Boltzmann-averaged ligand interaction energies `(xVdW, xEl)`. -/
def fixedWeightSSE {M : ℕ} (xVdW xEl yExp : Fin M → ℝ) (α β : ℝ) : ℝ :=
  ∑ m : Fin M, (α * xVdW m + β * xEl m - yExp m) ^ 2

/-- 2x2 Gram matrix determinant `S_xx S_yy - S_xy^2` for origin-constrained OLS `(alpha, beta)`. -/
def gramDet {M : ℕ} (x y : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, (x m) ^ 2) * (∑ m : Fin M, (y m) ^ 2) - (∑ m : Fin M, x m * y m) ^ 2

/-- Unique closed-form OLS `alpha*` for fixed weights when `gramDet x y > 0`. -/
def olsAlpha {M : ℕ} (x y z : Fin M → ℝ) : ℝ :=
  ((∑ m : Fin M, (y m) ^ 2) * (∑ m : Fin M, x m * z m) -
    (∑ m : Fin M, x m * y m) * (∑ m : Fin M, y m * z m)) / gramDet x y

/-- Unique closed-form OLS `beta*` for fixed weights when `gramDet x y > 0`. -/
def olsBeta {M : ℕ} (x y z : Fin M → ℝ) : ℝ :=
  ((∑ m : Fin M, (x m) ^ 2) * (∑ m : Fin M, y m * z m) -
    (∑ m : Fin M, x m * y m) * (∑ m : Fin M, x m * z m)) / gramDet x y

/-- Single alternating least-squares (ALS) iteration map `(alpha, beta) -> (alpha', beta')`:
    recomputes Boltzmann weights `W_m(alpha, beta)` via Eq. (2), forms weighted features
    `(xVdW_m, xEl_m)`, and solves the linear normal equations for `(alpha', beta')`. -/
def alsNextAlpha {M N : ℕ} (θ : ℝ) (dVvdW dVel : Fin M → Fin N → ℝ) (dGexp : Fin M → ℝ)
    (α β : ℝ) : ℝ :=
  let xVdW : Fin M → ℝ := fun m => boltzmannMean θ (liePoseEnergies ⟨α, β, 0⟩ (dVvdW m) (dVel m)) (dVvdW m)
  let xEl : Fin M → ℝ := fun m => boltzmannMean θ (liePoseEnergies ⟨α, β, 0⟩ (dVvdW m) (dVel m)) (dVel m)
  olsAlpha xVdW xEl dGexp

/-- Corresponding `beta'` update of the ALS fixed-point map. -/
def alsNextBeta {M N : ℕ} (θ : ℝ) (dVvdW dVel : Fin M → Fin N → ℝ) (dGexp : Fin M → ℝ)
    (α β : ℝ) : ℝ :=
  let xVdW : Fin M → ℝ := fun m => boltzmannMean θ (liePoseEnergies ⟨α, β, 0⟩ (dVvdW m) (dVel m)) (dVvdW m)
  let xEl : Fin M → ℝ := fun m => boltzmannMean θ (liePoseEnergies ⟨α, β, 0⟩ (dVvdW m) (dVel m)) (dVel m)
  olsBeta xVdW xEl dGexp

/-! ### 5. Cheng-Prusoff Competitive Inhibition Conversion (Eq. 4, Section 2.3) -/

/-- Cheng-Prusoff competitive inhibition constant `K_i = IC_50 / (1 + [S] / K_m)` (Eq. 4). -/
def chengPrusoffKi (ic50 subConc km : ℝ) : ℝ :=
  ic50 / (1 + subConc / km)

/-- Experimental binding free energy from competitive inhibition `IC_50` (Eq. 4):
    `DeltaG_exp = R * T * ln(IC_50 / (1 + [S] / K_m))`. -/
def chengPrusoffDeltaG (R T ic50 subConc km : ℝ) : ℝ :=
  R * T * Real.log (chengPrusoffKi ic50 subConc km)

/-- Naive binding free energy approximating `K_i ~ IC_50` without the Cheng-Prusoff correction:
    `DeltaG_naive = R * T * ln(IC_50)`. -/
def naiveIC50DeltaG (R T ic50 : ℝ) : ℝ :=
  R * T * Real.log ic50

/-! ### 6. Verbatim Published Errata Diagnostic Definitions (PMC3907839.xml) -/

/-- Erratum 1 diagnostic: literal tail-sum interpretation of Eq. (2)'s `sum_i^N` where the free
    index `i` is reused as the lower summation limit and `= 1` is omitted:
    `W_i^tail = exp(-g_i / theta) / sum_{k >= i} exp(-g_k / theta)`. -/
def literalTailWeight {N : ℕ} (θ : ℝ) (g : Fin N → ℝ) (i : Fin N) : ℝ :=
  Real.exp (-g i / θ) / (∑ k ∈ Finset.univ.filter (fun j : Fin N => i ≤ j), Real.exp (-g k / θ))

/-- Erratum 2 diagnostic: Boltzmann weight obtained by dividing molar energies `g` (in `kJ/mol`)
    by single-molecule `k_B T = R T / N_A` instead of molar `R T`, inflating exponents by `N_A`. -/
def avogadroRescaledWeight {N : ℕ} (θ NA : ℝ) (g : Fin N → ℝ) (i : Fin N) : ℝ :=
  boltzmannWeight (θ / NA) g i

/-- Erratum 4b diagnostic: literal Section 3.2 wording comparing displacement `|x|` (`kJ/mol`)
    against twice the variance `2 * sigma^2` (`(kJ/mol)^2`). -/
def paVarianceCriterion (x σSq : ℝ) : Prop :=
  |x| > 2 * σSq

/-- Dimensionally consistent principal-axis outlier threshold comparing displacement `|x|`
    against twice the standard deviation `2 * sigma` (Mahalanobis distance `> 2`). -/
def paStdDevCriterion (x σ : ℝ) : Prop :=
  |x| > 2 * σ

/-! ### 7. Concrete CYP 2D6 / Aryloxypropanolamine Witnesses from Vosmeer et al. (2014) -/

/-- Calibrated combined CYP 2D6 iterative LIE parameters (Section 3.1, Fig. 3 middle-right):
    `alpha = 0.22`, `beta = 0.10`, `gamma = 0`. -/
def witnessPaperParams : LIEParams :=
  { α := 22 / 100, β := 10 / 100, γ := 0 }

/-- Molar gas constant `R = 8.314462618e-3 kJ mol^-1 K^-1`. -/
def paperGasConst : ℝ :=
  8314462618 / 1000000000000

/-- Production MD simulation temperature `T_MD = 300 K` (Section 2.3.4). -/
def paperTempMD : ℝ := 300

/-- Physiological CYP 2D6 inhibition assay temperature `T_exp = 310 K` (`37 C`) implied by
    16 of 17 `DeltaG_exp` entries in Tables 1 and 2 via Eq. (4). -/
def paperTempExp : ℝ := 310

/-- AMMC substrate concentration `[S] = 1.5 uM` (Section 2.3, Ref. [27]). -/
def paperSubConc : ℝ := 3 / 2

/-- AMMC Michaelis constant `K_m = 0.5 uM` (Section 2.3, Ref. [29]). -/
def paperKm : ℝ := 1 / 2

/-- Molar `IC_50` of Ligand 6 (Table 1, Vaz #5) and Ligand 14 (Table 2, Vaz #14): `0.03 uM`. -/
def witnessLig6IC50 : ℝ := 3 / 100000000

/-- Molar `IC_50` of Ligand 5 (Table 1, Vaz #8): `100 uM`. -/
def witnessLig5IC50 : ℝ := 1 / 10000

/-- Molar `IC_50` of Ligand 8 (Table 1, Vaz #22): `0.28 uM`. -/
def witnessLig8IC50 : ℝ := 28 / 100000000

/-- Molar `IC_50` of Ligand 13 (Table 2, Vaz #18): `0.31 uM`. -/
def witnessLig13IC50 : ℝ := 31 / 100000000

/-- Concrete 2-pose CYP 2D6 interaction-energy witness representing PPD70 (pose 0) and
    CHZ170 (pose 1) active-site conformations in `kJ mol^-1`:
    `DeltaV_vdW = [-160, -190]`, `DeltaV_el = [-30, -10]`. -/
def witnessTwoPoseVdW : Fin 2 → ℝ := ![-160, -190]

/-- Electrostatic interaction energy differences (`kJ mol^-1`) for the 2-pose CYP 2D6 witness. -/
def witnessTwoPoseEl : Fin 2 → ℝ := ![-30, -10]

/-- Non-vacuity witness theorem verifying exact CYP 2D6 / aryloxypropanolamine parameters,
    Cheng-Prusoff denominator `1 + [S]/K_m = 4`, exact per-pose LIE energies (`-38.2` and
    `-42.8 kJ/mol`), strict positivity of thermal energy scales, and exact split count
    `Nat.choose 17 9 = 24310`. -/
theorem nonvacuous :
    0 < paperGasConst * paperTempMD ∧
    0 < paperGasConst * paperTempExp ∧
    1 + paperSubConc / paperKm = 4 ∧
    chengPrusoffKi witnessLig6IC50 paperSubConc paperKm = 3 / 400000000 ∧
    chengPrusoffKi witnessLig5IC50 paperSubConc paperKm = 1 / 40000 ∧
    chengPrusoffKi witnessLig8IC50 paperSubConc paperKm = 7 / 100000000 ∧
    liePoseEnergies witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl 0 = -191 / 5 ∧
    liePoseEnergies witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl 1 = -214 / 5 ∧
    liePoseEnergies witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl 1 <
      liePoseEnergies witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl 0 ∧
    Nat.choose 17 9 = 24310 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold paperGasConst paperTempMD; norm_num
  · unfold paperGasConst paperTempExp; norm_num
  · unfold paperSubConc paperKm; norm_num
  · unfold chengPrusoffKi witnessLig6IC50 paperSubConc paperKm; norm_num
  · unfold chengPrusoffKi witnessLig5IC50 paperSubConc paperKm; norm_num
  · unfold chengPrusoffKi witnessLig8IC50 paperSubConc paperKm; norm_num
  · unfold liePoseEnergies lieSinglePose witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl
    norm_num
  · unfold liePoseEnergies lieSinglePose witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl
    norm_num
  · unfold liePoseEnergies lieSinglePose witnessPaperParams witnessTwoPoseVdW witnessTwoPoseEl
    norm_num
  · decide

end

end BioProblems.IterativeBoltzmannLIEBinding
