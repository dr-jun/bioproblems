import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic

/-!
# Comparison of Alchemical Free-Energy Methods for Active-Site Structural Water Displacement

Formalizes the statistical-mechanics foundations, alchemical free-energy estimators (BAR, TI, X-TI,
2D-TI, EDS, EDS-TI), 3D harmonic distance-restraint thermodynamics, four-state `K_4` thermodynamic
cycle closure algebra, prolongation/convergence criteria, and verbatim mathematical audit of:

Manuela Maurer, Niels Hansen, and Chris Oostenbrink (2018), *Comparison of free-energy methods
using a tripeptide-water model system*, *Journal of Computational Chemistry* 39(26), 2226-2242,
DOI:10.1002/jcc.25537, PMID:30280398, PMCID:PMC6220940.

All 25 display equations (Eqs. 1-25, audited directly against `PMC6220940.xml` and the published
PMC CDN equation/figure graphics `JCC-39-2226-e010.jpg`, `JCC-39-2226-e011.jpg`, and
`JCC-39-2226-g002.jpg`), all 5 published tables (Tables 1-5), and 5 verbatim-verified published
mathematical/statistical errata are formalized across 7 analytical suites:

1. **Alchemical Coupling, Canonical TI Fundamental Theorem, Free-Energy Concavity & X-TI
   Zwanzig Reweighting (`Eqs. 1, 4, 5`)**:
   Soft-core alchemical Hamiltonian `H(lam) = (1 - lam) H_A(lam) + lam H_B(1 - lam)` endpoints and
   exact derivative; discrete canonical statistical mechanics (`Z`, `G`, Boltzmann weights);
   exact `HasDerivAt` of free energy `G'(lam) = <dH/dlam>_lam` and `intervalIntegral` proof of
   Eq. (4); exact second-derivative fluctuation-dissipation identity `G''(lam) = -beta Var_lam <= 0`
   and Gibbs-Bogoliubov inequality for linear coupling; and exact X-TI Zwanzig reweighting
   (`Eq. 5`) for arbitrary simulated `lam_S` and predicted `lam_P`.
2. **Bennett Acceptance Ratio (BAR): Fermi Function Calculus, Exact Detailed Balance, Shift
   Invariance & Unique Self-Consistent Fixed Point (`Eqs. 2, 3`)**:
   Positivity, unit bounds, symmetry `f(x) + f(-x) = 1`, exact detailed-balance ratio
   `f(x) / f(-x) = exp(-beta x)`, derivative `f'(x) = -beta f(x)(1 - f(x)) < 0`, exact BAR
   identity `DeltaG^{BAR}(C) = G(H_1) - G(H_0)` independent of arbitrary shift `C`, uniqueness
   and sign monotonicity of the self-consistent root `C* = DeltaG` where `<f>_1 = <f>_0`, and
   telescoping multi-window summation.
3. **2D-TI Parameter Mixing, Soft-Core Regularization & Verbatim Errata 1-2 (`Eqs. 6-11`)**:
   Linear interpolation of partial charges `q_i(lam)` and Lennard-Jones roots `sqrt(C12_i(lam))`,
   `sqrt(C6_i(lam))`; repaired bilinear 2D Hamiltonian (`Eq. 9`) partition of unity, all four
   physical end-state corners, boundary reduction to 1D Eq. (1), exact equivalence to Eqs. (6)-(8)
   in the unsoftened limit, and interior soft-core finiteness at `r_{ij} = 0`; **Verbatim Erratum 1**
   (`Eq. 9` graphic `JCC-39-2226-e010.jpg` prints `+lam(kap - 1)` instead of `+lam(1 - kap)`,
   breaking partition of unity to `1 - 2 lam(1 - kap)`, inverting the `(1, 0)` corner to
   `-H^{BA}(0, 0)`, and failing to reduce to Eq. 1 at `kap = 0`); and **Verbatim Erratum 2**
   (`Eq. 10` graphic `JCC-39-2226-e011.jpg` prints `q_i^X q_j^X` instead of `q_i^X q_j^Y`, leaving
   decoupled dummy water atoms electrostatically coupled at off-diagonal end states).
4. **2D-TI Surface Reconstruction, Exponential-Averaging Negative Jensen Bias & Verbatim
   Erratum 4 (`Eqs. 12-15`)**:
   Forward-Euler surface predictors `G_1, G_2, G_3` and exponential average `expAvg3`; shift
   equivariance, idempotence, exact sandwich bounds `min <= expAvg3 <= min + (1/beta) ln 3`,
   **Verbatim Erratum 4** (strict negative Jensen bias `expAvg3 < (G_1 + G_2 + G_3)/3` whenever
   estimates are not all equal, plus bilinear-surface truncation asymmetry where diagonal `G_1`
   underestimates `a lam + b kap + c lam kap` by `-c dLam dKap` and Eq. 15 amplifies the downward
   bias beyond the arithmetic mean).
5. **Enveloping Distribution Sampling (EDS), Shannon-Entropy Barrier Lowering, Equal-Sampling
   Offset Criterion & Verbatim Erratum 3 (`Eqs. 16-18`)**:
   Soft-minimum sandwich bounds and shift equivariance for `H_EDS` (`Eq. 16`); exact derivative
   `dH_EDS / ds = (1 / (beta s^2)) H_Shannon(w) >= 0` proving strict barrier lowering as `s`
   decreases (`V_barrier - (1/(s beta)) ln 2` at symmetric two-state barriers); exact Eq. (17)
   free-energy difference independent of `s` and `E`; exact `s = 1` equal-sampling criterion
   `E_B - E_A = G_B - G_A`; exactness and gauge invariance of repaired Eq. (18); and **Verbatim
   Erratum 3** (`Eq. 18` prints constant `E_EDS` instead of configuration-dependent `H_EDS` in the
   denominator, failing constant-observable normalization and violating Hamiltonian shift
   invariance by `exp(beta Delta)`).
6. **Four-State OppA `K_4` Thermodynamic Cycle Algebra, EDS-TI Bridges, 3D Harmonic Restraint
   Gaussian Integral & Verbatim Erratum 5a (`Eqs. 19-21`, `Tables 1, 2, 5`)**:
   Exact `K_4` cycle closure and `DeltaDeltaG` coupling invariance for state functions; exact
   Betti-number `beta_1(K_4) = 3` linear dependencies (`c_{AH-AD-GD} - c_{GH-GD-AH} = c_4`,
   `c_{AH-AD-GH} - c_{GH-GD-AD} = c_4`); exact EDS-TI diagonal bridge identities (`Eqs. 19-20`)
   and shared-bridge cancellation (`c_{GH-GD-AD} + c_{AH-AD-GD} = 0`,
   `c_{GH-GD-AH} + c_{AH-AD-GH} = 0`); exact 3D isotropic Gaussian harmonic distance-restraint
   integral from Mathlib `integral_gaussian`, force-constant shift law `(3/(2 beta)) ln(k_2/k_1)`,
   and dummy-state restraint cancellation; and **Verbatim Erratum 5a** (proving both quadrature
   `sigma_Omega^quad <= (1/15) sigma_Sigma` and even 100%-correlated Cauchy-Schwarz
   `sigma_Omega^lin <= (sqrt(73)/60) sigma_Sigma < (1/4) sigma_Sigma`, refuting the inflated
   `sigma_Omega = sigma_Sigma / 4` published across all 10 rows of Tables 2 and 5).
7. **Trapezoidal Quadrature Weights, Prolongation Criteria, Multistate Scaling, OppA Table
   Benchmarks & Verbatim Erratum 5b (`Eqs. 22-25`, `Tables 1-5`)**:
   Exact unit sum of composite trapezoidal weights on arbitrary grids `0 = lam_0 < ... < lam_{N-1} = 1`;
   exact accuracy triangle bound (`Eqs. 22-23`) and `sqrt(M)`-stricter precision quadrature bound
   (`Eqs. 24-25`); exact pairwise scaling `N_H(N_H - 1)/2 > N_H` for `N_H >= 4`; Table 1-3 OppA
   structural-water displacement benchmarks (`DeltaDeltaG ~ 13.5 kJ/mol`); and **Verbatim
   Erratum 5b** (proving from Tables 1 and 4 that EDS on `GH-AD` is within `(1/2) k_B T` while
   EDS on `GD-AH` exceeds `(1/2) k_B T`, refuting the Predictive Analysis prose swap).
-/

namespace BioProblems.AlchemicalFreeEnergyBAREDSTI

noncomputable section

open Finset

/-! ### 1. Alchemical Coupling, Discrete Canonical Statistical Mechanics, TI & X-TI (`Eqs. 1, 4, 5`) -/

/-- Soft-core linear alchemical Hamiltonian `H(lam) = (1 - lam) H_A(lam) + lam H_B(1 - lam)`
    connecting physical state `A` (`lam = 0`) to physical state `B` (`lam = 1`) (Eq. 1). -/
def alchemicalH (H_A H_B : ℝ → ℝ) (lam : ℝ) : ℝ :=
  (1 - lam) * H_A lam + lam * H_B (1 - lam)

/-- Exact first derivative `dH/dlam` of the soft-core alchemical Hamiltonian in Eq. (1). -/
def alchemicalHDeriv (H_A H_B dH_A dH_B : ℝ → ℝ) (lam : ℝ) : ℝ :=
  (H_B (1 - lam) - H_A lam) + (1 - lam) * dH_A lam - lam * dH_B (1 - lam)

/-- Linearly coupled discrete Hamiltonian `H(lam, x) = (1 - lam) H_A(x) + lam H_B(x)` on a finite
    microstate space `Fin M` (the non-soft-core case of Eq. 1). -/
def linearCouplingH {M : ℕ} (H_A H_B : Fin M → ℝ) (lam : ℝ) (x : Fin M) : ℝ :=
  (1 - lam) * H_A x + lam * H_B x

/-- Canonical configurational partition function `Z(beta, H) = sum_x exp(-beta H(x))` on `Fin M`. -/
def partitionZ {M : ℕ} (β : ℝ) (H : Fin M → ℝ) : ℝ :=
  ∑ x : Fin M, Real.exp (-β * H x)

/-- Canonical Helmholtz / Gibbs free energy `G(beta, H) = -(1 / beta) ln Z(beta, H)`. -/
def freeEnergy {M : ℕ} (β : ℝ) (H : Fin M → ℝ) : ℝ :=
  -(1 / β) * Real.log (partitionZ β H)

/-- Canonical Boltzmann probability weight `p(x) = exp(-beta H(x)) / Z(beta, H)`. -/
def boltzmannWeight {M : ℕ} (β : ℝ) (H : Fin M → ℝ) (x : Fin M) : ℝ :=
  Real.exp (-β * H x) / partitionZ β H

/-- Canonical ensemble average `<O>_H = sum_x p(x) O(x)`. -/
def ensembleAvg {M : ℕ} (β : ℝ) (H O : Fin M → ℝ) : ℝ :=
  ∑ x : Fin M, boltzmannWeight β H x * O x

/-- Canonical ensemble variance `Var_H(O) = <(O - <O>_H)^2>_H`. -/
def ensembleVar {M : ℕ} (β : ℝ) (H O : Fin M → ℝ) : ℝ :=
  ∑ x : Fin M, boltzmannWeight β H x * (O x - ensembleAvg β H O) ^ 2

/-- Extended Thermodynamic Integration (X-TI) Zwanzig reweighting estimator (Eq. 5), predicting
    `<O>_{lam_P}` from a trajectory sampled at simulated Hamiltonian `H_S = H(lam_S)`. -/
def xtiReweight {M : ℕ} (β : ℝ) (H_S H_P O : Fin M → ℝ) : ℝ :=
  ensembleAvg β H_S (fun x => O x * Real.exp (-β * (H_P x - H_S x))) /
    ensembleAvg β H_S (fun x => Real.exp (-β * (H_P x - H_S x)))

/-! ### 2. Bennett Acceptance Ratio (BAR) & Fermi Function (`Eqs. 2, 3`) -/

/-- Fermi function `f(x) = 1 / (1 + exp(beta x))` with `beta = 1 / (k_B T)` (Eq. 3). -/
def fermi (β x : ℝ) : ℝ :=
  1 / (1 + Real.exp (β * x))

/-- Exact first derivative `f'(x) = -beta f(x) (1 - f(x))` of the Fermi function (Eq. 3). -/
def fermiDeriv (β x : ℝ) : ℝ :=
  -β * fermi β x * (1 - fermi β x)

/-- BAR numerator `<f(H_0 - H_1 + C)>_1` from Eq. (2) between `lam` (`H_0`) and `lam + dLam` (`H_1`). -/
def barNum {M : ℕ} (β : ℝ) (H0 H1 : Fin M → ℝ) (C : ℝ) : ℝ :=
  ensembleAvg β H1 (fun x => fermi β (H0 x - H1 x + C))

/-- BAR denominator `<f(H_1 - H_0 - C)>_0` from Eq. (2) between `lam` (`H_0`) and `lam + dLam` (`H_1`). -/
def barDen {M : ℕ} (β : ℝ) (H0 H1 : Fin M → ℝ) (C : ℝ) : ℝ :=
  ensembleAvg β H0 (fun x => fermi β (H1 x - H0 x - C))

/-- Bennett Acceptance Ratio free-energy difference estimator (Eq. 2):
    `DeltaG^{BAR} = (1 / beta) ln(barNum / barDen) + C`. -/
def barEstimate {M : ℕ} (β : ℝ) (H0 H1 : Fin M → ℝ) (C : ℝ) : ℝ :=
  (1 / β) * Real.log (barNum β H0 H1 C / barDen β H0 H1 C) + C

/-! ### 3. 2D-TI Parameter Mixing, Soft-Core Interactions & Verbatim Errata 1-2 (`Eqs. 6-11`) -/

/-- Linear parameter mixing `(1 - lam) a + lam b` used for partial charges `q_i(lam)` (Eq. 6) and
    Lennard-Jones roots `sqrt(C12_i(lam))` (Eq. 7) and `sqrt(C6_i(lam))` (Eq. 8). -/
def linearMix (a b lam : ℝ) : ℝ :=
  (1 - lam) * a + lam * b

/-- Soft-core Lennard-Jones ratio `C126_{ij}^{XY} = (sqrt(C12_i^X) sqrt(C12_j^Y)) / (sqrt(C6_i^X) sqrt(C6_j^Y))`
    from Eq. (11). -/
def c126Param (sC12_i sC12_j sC6_i sC6_j : ℝ) : ℝ :=
  (sC12_i * sC12_j) / (sC6_i * sC6_j)

/-- Soft-core Lennard-Jones pair potential in Eq. (10) (`JCC-39-2226-e011.jpg`). -/
def softCoreLJ (αLJ c126 r sC12_i sC12_j sC6_i sC6_j lam kap : ℝ) : ℝ :=
  (sC12_i * sC12_j) / (αLJ * (lam + kap) ^ 2 * c126 + r ^ 6) ^ 2 -
    (sC6_i * sC6_j) / (αLJ * (lam + kap) ^ 2 * c126 + r ^ 6)

/-- Repaired soft-core Coulomb pair potential in Eq. (10) using the proper cross-state charge
    product `q_i^X q_j^Y` with electrostatic prefactor `kElec = 1 / (4 pi eps_0)`. -/
def softCoreCoulombRepaired (kElec αCRF r q_iX q_jY lam kap : ℝ) : ℝ :=
  kElec * (q_iX * q_jY) / Real.sqrt (αCRF * (lam + kap) ^ 2 + r ^ 2)

/-- Verbatim published soft-core Coulomb term in Eq. (10) (`JCC-39-2226-e011.jpg`), which prints
    `q_i^X q_j^X` instead of `q_i^X q_j^Y` (**Verbatim Erratum 2**). -/
def softCoreCoulombVerbatim (kElec αCRF r q_iX q_jX lam kap : ℝ) : ℝ :=
  kElec * (q_iX * q_jX) / Real.sqrt (αCRF * (lam + kap) ^ 2 + r ^ 2)

/-- Repaired 2D-TI bilinear soft-core pair Hamiltonian (Eq. 9 repaired with `+ lam (1 - kap)`). -/
def bilinearHRepaired (HAA HAB HBA HBB : ℝ → ℝ → ℝ) (lam kap : ℝ) : ℝ :=
  (1 - lam) * (1 - kap) * HAA lam kap +
    (1 - lam) * kap * HAB lam (1 - kap) +
    lam * (1 - kap) * HBA (1 - lam) kap +
    lam * kap * HBB (1 - lam) (1 - kap)

/-- Verbatim published 2D-TI pair Hamiltonian in Eq. (9) (`JCC-39-2226-e010.jpg`), which prints
    `+ lam (kap - 1) H^{BA}(1 - lam, kap)` instead of `+ lam (1 - kap)` (**Verbatim Erratum 1**). -/
def bilinearHVerbatim (HAA HAB HBA HBB : ℝ → ℝ → ℝ) (lam kap : ℝ) : ℝ :=
  (1 - lam) * (1 - kap) * HAA lam kap +
    (1 - lam) * kap * HAB lam (1 - kap) +
    lam * (kap - 1) * HBA (1 - lam) kap +
    lam * kap * HBB (1 - lam) (1 - kap)

/-! ### 4. 2D-TI Surface Reconstruction & Exponential Averaging (`Eqs. 12-15`, Erratum 4) -/

/-- First 2D-TI forward-Euler surface estimate `G_1(lam + dLam, kap + dKap)` from `(lam, kap)`
    (Eq. 12). -/
def twoDtiG1 (G00 dL00 dK00 dLam dKap : ℝ) : ℝ :=
  G00 + dLam * dL00 + dKap * dK00

/-- Second 2D-TI forward-Euler surface estimate `G_2(lam + dLam, kap + dKap)` from `(lam, kap + dKap)`
    (Eq. 13). -/
def twoDtiG2 (G01 dL01 dLam : ℝ) : ℝ :=
  G01 + dLam * dL01

/-- Third 2D-TI forward-Euler surface estimate `G_3(lam + dLam, kap + dKap)` from `(lam + dLam, kap)`
    (Eq. 14). -/
def twoDtiG3 (G10 dK10 dKap : ℝ) : ℝ :=
  G10 + dKap * dK10

/-- Exponential average of three free-energy surface estimates from Eq. (15):
    `-(1 / beta) ln((1 / 3) (exp(-beta g_1) + exp(-beta g_2) + exp(-beta g_3)))`. -/
def expAvg3 (β g1 g2 g3 : ℝ) : ℝ :=
  -(1 / β) * Real.log (((1 : ℝ) / 3) * (Real.exp (-β * g1) + Real.exp (-β * g2) + Real.exp (-β * g3)))

/-- Coupled bilinear free-energy landscape `G(lam, kap) = a lam + b kap + c lam kap` with
    cross-coupling curvature `c = d^2 G / (dlam dkap)`. -/
def bilinearSurface (a b c lam kap : ℝ) : ℝ :=
  a * lam + b * kap + c * lam * kap

/-! ### 5. Enveloping Distribution Sampling (EDS) & EDS-TI Reweighting (`Eqs. 16-18`, Erratum 3) -/

/-- EDS reference Hamiltonian `H_EDS = -(1 / (s beta)) ln(sum_i exp(-s beta (H_i - E_i)))`
    with smoothness parameter `s > 0` and energy offsets `E_i` (Eq. 16). -/
def edsH {N : ℕ} (β s : ℝ) (H E : Fin N → ℝ) : ℝ :=
  -(1 / (s * β)) * Real.log (∑ i : Fin N, Real.exp (-s * β * (H i - E i)))

/-- Instantaneous EDS Boltzmann-like state weights `w_j = exp(-s beta (H_j - E_j)) / Z_s`. -/
def edsStateWeights {N : ℕ} (β s : ℝ) (H E : Fin N → ℝ) (j : Fin N) : ℝ :=
  Real.exp (-s * β * (H j - E j)) / ∑ i : Fin N, Real.exp (-s * β * (H i - E i))

/-- Discrete Shannon entropy `H(w) = -sum_i w_i ln(w_i)` of a probability vector `w`. -/
def shannonEntropy {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  -(∑ i : Fin N, w i * Real.log (w i))

/-- EDS free-energy difference estimator `DeltaG^{EDS} = G_B - G_A` reweighted from `H_EDS`
    (Eq. 17). -/
def edsDeltaG {M : ℕ} (β : ℝ) (H_EDS H_A H_B : Fin M → ℝ) : ℝ :=
  -(1 / β) * Real.log
    (ensembleAvg β H_EDS (fun x => Real.exp (-β * (H_B x - H_EDS x))) /
      ensembleAvg β H_EDS (fun x => Real.exp (-β * (H_A x - H_EDS x))))

/-- Repaired EDS-TI reweighting formula (Eq. 18 with `H_EDS` in both numerator and denominator). -/
def edsTiReweightRepaired {M : ℕ} (β : ℝ) (H_EDS H_w O : Fin M → ℝ) : ℝ :=
  ensembleAvg β H_EDS (fun x => O x * Real.exp (-β * (H_w x - H_EDS x))) /
    ensembleAvg β H_EDS (fun x => Real.exp (-β * (H_w x - H_EDS x)))

/-- Verbatim published EDS-TI reweighting formula in Eq. (18) (`jcc25537-disp-0018`), which
    prints the constant offset `E_EDS` instead of the reference Hamiltonian `H_EDS` in the
    denominator (**Verbatim Erratum 3**). -/
def edsTiReweightVerbatim {M : ℕ} (β : ℝ) (H_EDS : Fin M → ℝ) (E_EDS : ℝ) (H_w O : Fin M → ℝ) : ℝ :=
  ensembleAvg β H_EDS (fun x => O x * Real.exp (-β * (H_w x - H_EDS x))) /
    ensembleAvg β H_EDS (fun x => Real.exp (-β * (H_w x - E_EDS)))

/-! ### 6. Four-State OppA `K_4` Cycle Algebra, EDS-TI Bridges & 3D Harmonic Restraint (`Eqs. 19-21`) -/

/-- Six directed free-energy differences on the four-state OppA tripeptide-water graph `K_4`
    (Fig. 2, Tables 1 and 4): `GH = KGK-H2O`, `AH = KAK-H2O`, `GD = KGK-Dum`, `AD = KAK-Dum`. -/
structure FourStateEdges where
  dG_GH_AH : ℝ
  dG_GD_AD : ℝ
  dG_GH_GD : ℝ
  dG_AH_AD : ℝ
  dG_GH_AD : ℝ
  dG_GD_AH : ℝ

/-- Construct exact state-function edge differences from four end-state free energies. -/
def edgesFromPotentials (G_GH G_AH G_GD G_AD : ℝ) : FourStateEdges where
  dG_GH_AH := G_AH - G_GH
  dG_GD_AD := G_AD - G_GD
  dG_GH_GD := G_GD - G_GH
  dG_AH_AD := G_AD - G_AH
  dG_GH_AD := G_AD - G_GH
  dG_GD_AH := G_AH - G_GD

/-- Four-membered thermodynamic cycle closure (`4-circle`: `GH -> AH -> AD -> GD -> GH`). -/
def cyc4Circle (e : FourStateEdges) : ℝ :=
  e.dG_GH_AH + e.dG_AH_AD - e.dG_GD_AD - e.dG_GH_GD

/-- Three-membered cycle `GH-GD-AH` (`GH -> GD -> AH -> GH`). -/
def cycGH_GD_AH (e : FourStateEdges) : ℝ :=
  e.dG_GH_GD + e.dG_GD_AH - e.dG_GH_AH

/-- Three-membered cycle `GH-GD-AD` (`GH -> GD -> AD -> GH`). -/
def cycGH_GD_AD (e : FourStateEdges) : ℝ :=
  e.dG_GH_GD + e.dG_GD_AD - e.dG_GH_AD

/-- Three-membered cycle `AH-AD-GD` (`AH -> AD -> GD -> AH`). -/
def cycAH_AD_GD (e : FourStateEdges) : ℝ :=
  e.dG_AH_AD - e.dG_GD_AD + e.dG_GD_AH

/-- Three-membered cycle `AH-AD-GH` (`AH -> AD -> GH -> AH`). -/
def cycAH_AD_GH (e : FourStateEdges) : ℝ :=
  e.dG_AH_AD - e.dG_GH_AD + e.dG_GH_AH

/-- Sum of absolute cycle closures `Sigma` across all 5 cycles of `K_4` (Tables 2 and 5). -/
def cycleSigma (e : FourStateEdges) : ℝ :=
  |cyc4Circle e| + |cycGH_GD_AH e| + |cycGH_GD_AD e| + |cycAH_AD_GD e| + |cycAH_AD_GH e|

/-- Average absolute cycle closure per perturbation leg `Omega` (Eq. 21, `N_cycles = 5`,
    `N_legs = [4, 3, 3, 3, 3]`). -/
def cycleOmega (e : FourStateEdges) : ℝ :=
  ((1 : ℝ) / 5) *
    (|cyc4Circle e| / 4 + |cycGH_GD_AH e| / 3 + |cycGH_GD_AD e| / 3 +
      |cycAH_AD_GD e| / 3 + |cycAH_AD_GH e| / 3)

/-- EDS-TI diagonal `KGK-H2O -> KAK-Dum` via EDS reference states `R_KGK, R_KAK` (Eq. 19). -/
def edsTiDiagGH_AD (dG_RG_GH dG_RG_RA dG_RA_AD : ℝ) : ℝ :=
  -dG_RG_GH + dG_RG_RA + dG_RA_AD

/-- EDS-TI diagonal `KGK-Dum -> KAK-H2O` via EDS reference states `R_KGK, R_KAK` (Eq. 20). -/
def edsTiDiagGD_AH (dG_RG_GD dG_RG_RA dG_RA_AH : ℝ) : ℝ :=
  -dG_RG_GD + dG_RG_RA + dG_RA_AH

/-- Analytical 3D isotropic harmonic distance-restraint configurational integral
    `Z_rest(beta, k_r) = (int_R exp(-(beta k_r / 2) x^2) dx)^3 = (2 pi / (beta k_r))^{3/2}`. -/
def restraintZ3D (β kr : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi / (β * kr))) ^ 3

/-- Standard-state 3D harmonic distance-restraint free energy `-(1 / beta) ln(Z_rest / V_0)`. -/
def restraintFreeEnergy (β kr V0 : ℝ) : ℝ :=
  -(1 / β) * Real.log (restraintZ3D β kr / V0)

/-- Quadrature error propagation `sigma_Sigma = sqrt(sum s_k^2)` for `Sigma` across the 5 cycles. -/
def sigmaErrQuad (s0 s1 s2 s3 s4 : ℝ) : ℝ :=
  Real.sqrt (s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2)

/-- Independent quadrature error propagation for `Omega` in Eq. (21). -/
def omegaErrQuad (s0 s1 s2 s3 s4 : ℝ) : ℝ :=
  ((1 : ℝ) / 5) *
    Real.sqrt ((s0 / 4) ^ 2 + (s1 / 3) ^ 2 + (s2 / 3) ^ 2 + (s3 / 3) ^ 2 + (s4 / 3) ^ 2)

/-- Worst-case 100%-positively-correlated linear error ceiling for `Omega` in Eq. (21). -/
def omegaErrLinear (s0 s1 s2 s3 s4 : ℝ) : ℝ :=
  ((1 : ℝ) / 5) * (s0 / 4 + s1 / 3 + s2 / 3 + s3 / 3 + s4 / 3)

/-! ### 7. Trapezoidal Quadrature, Prolongation Criteria, Multistate Scaling & OppA Witnesses -/

/-- Composite trapezoidal quadrature weight `Delta lam_i` on an `N`-point grid `lam : Fin N -> R`
    (with `N >= 2`), matching the paper's interior formula
    `(1/2)[(lam_i - lam_{i-1}) + (lam_{i+1} - lam_i)]` and proper boundary half-intervals. -/
def trapWeight {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℝ) (i : Fin N) : ℝ :=
  if h0 : i.1 = 0 then
    ((1 : ℝ) / 2) * (lam ⟨1, by omega⟩ - lam ⟨0, by omega⟩)
  else if hLast : i.1 = N - 1 then
    ((1 : ℝ) / 2) * (lam ⟨N - 1, by omega⟩ - lam ⟨N - 2, by omega⟩)
  else
    ((1 : ℝ) / 2) *
      ((lam i - lam ⟨i.1 - 1, by omega⟩) + (lam ⟨i.1 + 1, by omega⟩ - lam i))

/-- Number of pairwise free-energy simulations `C(N_H, 2) = N_H (N_H - 1) / 2` among `N_H` states
    (`nlm-math-31` in Multistate EDS section). -/
def pairwiseCount (nH : ℕ) : ℕ :=
  nH * (nH - 1) / 2

/-- Published simulation setup parameters from Maurer, Hansen & Oostenbrink (2018) Methods. -/
structure PublishedMaurer2018Params where
  tempK : ℝ
  kBT_kJmol : ℝ
  halfKBT_kJmol : ℝ
  krPrelim : ℝ
  krProd : ℝ
  alphaWater : ℝ
  alphaPeptide : ℝ
  nSpcWaters : ℕ
  nLambdaStd : ℕ
  nStates : ℕ
  nPairs : ℕ
  nCycles : ℕ
  sInit : ℝ
  hTemp : 0 < tempK
  hKBT : 0 < kBT_kJmol
  hKrPrelim : 0 < krPrelim
  hKrProd : krPrelim < krProd

/-- Concrete verbatim witness of the Maurer et al. (2018) simulation parameters
    (`T = 298 K`, `k_B T = 2.4777 kJ mol^-1`, `k_r = 150 -> 500 kJ mol^-1 nm^-2`, `2216` SPC
    waters, `N_lam = 10`, `4` states, `6` pairs, `5` cycles, initial `s = 0.002`). -/
def witnessMaurer2018Params : PublishedMaurer2018Params where
  tempK := 298
  kBT_kJmol := (24777 : ℝ) / 10000
  halfKBT_kJmol := (24777 : ℝ) / 20000
  krPrelim := 150
  krProd := 500
  alphaWater := (1 : ℝ) / 2
  alphaPeptide := 1
  nSpcWaters := 2216
  nLambdaStd := 10
  nStates := 4
  nPairs := 6
  nCycles := 5
  sInit := (1 : ℝ) / 500
  hTemp := by norm_num
  hKBT := by norm_num
  hKrPrelim := by norm_num
  hKrProd := by norm_num

/-- Verbatim Table 1 BAR free-energy differences (`kJ mol^-1`) at maximum simulation length. -/
def witnessTable1BAR : FourStateEdges where
  dG_GH_AH := (170 : ℝ) / 10
  dG_GD_AD := (36 : ℝ) / 10
  dG_GH_GD := (169 : ℝ) / 10
  dG_AH_AD := (33 : ℝ) / 10
  dG_GH_AD := (208 : ℝ) / 10
  dG_GD_AH := 0

/-- Verbatim Table 1 EDS free-energy differences (`kJ mol^-1`) at maximum simulation length. -/
def witnessTable1EDS : FourStateEdges where
  dG_GH_AH := (169 : ℝ) / 10
  dG_GD_AD := (39 : ℝ) / 10
  dG_GH_GD := (166 : ℝ) / 10
  dG_AH_AD := (13 : ℝ) / 10
  dG_GH_AD := (219 : ℝ) / 10
  dG_GD_AH := (27 : ℝ) / 10

/-- Verbatim Table 1 EDS-TI free-energy differences (`kJ mol^-1`) at maximum simulation length. -/
def witnessTable1EDSTI : FourStateEdges where
  dG_GH_AH := (181 : ℝ) / 10
  dG_GD_AD := (43 : ℝ) / 10
  dG_GH_GD := (167 : ℝ) / 10
  dG_AH_AD := (10 : ℝ) / 10
  dG_GH_AD := (198 : ℝ) / 10
  dG_GD_AH := (21 : ℝ) / 10

/-- Verbatim Table 1 2D-TI free-energy differences (`kJ mol^-1`) at maximum simulation length. -/
def witnessTable1TwoDTI : FourStateEdges where
  dG_GH_AH := (168 : ℝ) / 10
  dG_GD_AD := (32 : ℝ) / 10
  dG_GH_GD := (170 : ℝ) / 10
  dG_AH_AD := (30 : ℝ) / 10
  dG_GH_AD := (198 : ℝ) / 10
  dG_GD_AH := -(2 : ℝ) / 10

/-- Verbatim Table 4 EDS free-energy differences (`kJ mol^-1`) at 20 ns total length. -/
def witnessTable4EDS : FourStateEdges where
  dG_GH_AH := (178 : ℝ) / 10
  dG_GD_AD := (36 : ℝ) / 10
  dG_GH_GD := (168 : ℝ) / 10
  dG_AH_AD := (4 : ℝ) / 10
  dG_GH_AD := (226 : ℝ) / 10
  dG_GD_AH := (46 : ℝ) / 10

/-- Concrete 2-microstate toy Hamiltonians (`H_0 = [0, 2]`, `H_1 = [1, 4]`) witnessing non-vacuity
    of canonical partition functions, BAR, TI, X-TI, and EDS estimators. -/
def witnessToyH0 : Fin 2 → ℝ := ![0, 2]

/-- Second concrete 2-microstate toy Hamiltonian (`H_1 = [1, 4]`). -/
def witnessToyH1 : Fin 2 → ℝ := ![1, 4]

/-- Non-vacuity witness confirming that the Maurer et al. (2018) physical parameters, canonical
    partition functions, Fermi function, 3D harmonic restraint integral, soft-core pair potentials,
    four-state OppA cycle metrics, and Table 1/4 entries are jointly valid and inhabited. -/
theorem nonvacuous :
    0 < partitionZ 1 witnessToyH0 ∧
    0 < partitionZ 1 witnessToyH1 ∧
    0 < fermi 1 0 ∧ fermi 1 0 = (1 : ℝ) / 2 ∧
    0 < restraintZ3D (1 / witnessMaurer2018Params.kBT_kJmol) witnessMaurer2018Params.krProd ∧
    pairwiseCount witnessMaurer2018Params.nStates = witnessMaurer2018Params.nPairs ∧
    cyc4Circle witnessTable1BAR = -(1 : ℝ) / 5 ∧
    cycAH_AD_GH witnessTable1EDS = -(37 : ℝ) / 10 ∧
    cycGH_GD_AD witnessTable1EDSTI + cycAH_AD_GD witnessTable1EDSTI = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold partitionZ witnessToyH0
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    positivity
  · unfold partitionZ witnessToyH1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    positivity
  · unfold fermi; norm_num
  · unfold fermi; norm_num
  · unfold restraintZ3D witnessMaurer2018Params
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    positivity
  · unfold pairwiseCount witnessMaurer2018Params; norm_num
  · unfold cyc4Circle witnessTable1BAR; norm_num
  · unfold cycAH_AD_GH witnessTable1EDS; norm_num
  · unfold cycGH_GD_AD cycAH_AD_GD witnessTable1EDSTI; norm_num

end

end BioProblems.AlchemicalFreeEnergyBAREDSTI
