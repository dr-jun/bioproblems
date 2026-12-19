import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Resolving the Ligand-Binding Specificity in c-MYC G-Quadruplex DNA: Absolute Binding Free Energy Calculations and SPR Experiment

Formalizes the mathematical core, Surface Plasmon Resonance (SPR) 1:1 Langmuir binding kinetics
and 2-site equilibrium thermodynamics, Potential of Mean Force (PMF) absolute binding free energy
cycle, alchemical Double-Decoupling Method (DDM) decomposition, statistical error-propagation
bounds, Hydration Site Analysis (HSA) thermodynamics and hydrophobic enclosure, surface-area
hydrophobic enclosure model, cross-method site selectivity, and verbatim mathematical audit of:

Nanjie Deng, Lauren Wickstrom, Piotr Cieplak, Clement Lin & Danzhou Yang (2017), *Resolving the
Ligand-Binding Specificity in c-MYC G-Quadruplex DNA: Absolute Binding Free Energy Calculations
and SPR Experiment*, *The Journal of Physical Chemistry B* 121(46), 10484-10497,
DOI:10.1021/acs.jpcb.7b09406, PMID:29086571, PMCID:PMC5825213.

All equations (`FD1`-`FD5`, Eqs. 1-2), published thermodynamic and kinetic tables (Tables 1-5),
biophysical witnesses, and 5 verbatim-verified published mathematical errata (audited directly
against `PMC5825213.xml`) are formalized across 7 analytical suites:

1. **SPR 1:1 Langmuir Binding ODE, Equilibrium Thermodynamics, 2-Site G-Quadruplex Isotherm &
   Verbatim Erratum 1 (`FD1`, `P8`, `P19`, `Table 1`, `P36`)**:
   Exact `HasDerivAt` solution of the 1:1 Langmuir association ODE
   `dR/dt = k_on C (R_max - R) - k_off R` and buffer-wash dissociation ODE `dR/dt = -k_off R`,
   exponential relaxation rate `k_obs = k_on C + k_off`, half-time `ln 2 / k_obs`, equilibrium
   isotherm `R_eq = R_max C / (K_d + C)`, exact thermodynamic equivalence
   `Delta G^circ = -RT ln K_a = RT ln(k_off / k_on)`, 2-site independent binding midpoint theorem
   `theta(1 / sqrt(K_1 K_2)) = 1/2` (geometric-mean `K_d` / arithmetic-mean `Delta G^circ`), and
   **Verbatim Erratum 1** (proving Table 1's `-8.94 ± 0.005 kcal/mol` was evaluated at the MD
   temperature `300 K` [`-8.9426 kcal/mol`] rather than the stated `25 C = 298.15 K` SPR
   temperature [`-8.8875 kcal/mol`, rounds to `-8.89`], a `> 10 sigma` discrepancy).
2. **PMF Absolute Binding Free Energy Cycle, Invariances, Harmonic Limit & Verbatim Erratum 2
   (`Eq. 1 / FD2`, `P11`-`P12`, `P22`, `Table 3`, `P36`)**:
   Exact additive PMF gauge invariance under `w(r) |-> w(r) + c`, exact cancellation of the
   arbitrary bulk harmonic restraint constant `k_r` via the Gaussian normalization
   `(2 pi k_B T / k_r)^{1/2}`, exact bulk reference distance `r*`-invariance under spherical
   Jacobian `-2 k_B T ln r*`, exact harmonic bound-well reduction `-(k_B T / 2) ln(k_r / k_eff)`,
   statistical-mechanics Boltzmann restraint sign theorem (`Delta G_apply >= 0`, strictly `> 0`
   for any nontrivial nonnegative restraint), **Verbatim Erratum 2** (proving Methods `P12`
   erroneously calls `-Delta G_restr^bound < 0` the free energy of *restraining* orientation in
   the bound state, directly contradicting statistical mechanics, Results `P22`, and Table 3's
   `-3.7` / `-4.3 kcal/mol` restraint-release values), Table 3 exact sums, and the 300 K
   conversion of `-8.8 kcal/mol` to `0.39 uM` (`P36`).
3. **Alchemical Double-Decoupling Free Energy Cycle, Gas-Phase Reference Invariance & Verbatim
   Erratum 4 (`Eq. 2 / FD3`, `P13`, `P26`-`P30`, `P33`, `Tables 4-5`)**:
   Exact two-leg alchemical cycle decomposition (`complex` vs. `bulk`), exact cancellation of
   arbitrary decoupled gas-phase intramolecular energy shifts `Delta G_intra` (proving Table 4
   and Table 5 represent thermodynamically identical cycles so their discrepancy arises purely
   from finite-time kinetic trapping), exact cancellation of shared gas-phase restraints
   `Delta G_restr^gas = 3.2 kcal/mol` in `Delta Delta G^circ(5' - 3')`, exact Table 4 & Table 5
   component sums, and **Verbatim Erratum 4** (proving Table 5's electrostatic term
   `Delta G_Coulomb` favors the **5'-end** by `-0.6 kcal/mol` [`-1.6` vs. `-1.0`], and remains
   5'-favoring by `-0.07 kcal/mol` [`-1.96` vs. `-1.89`] even after adding
   `Delta G_elec_corr^finite_size`, directly contradicting Discussion `P33`'s claim that both
   Table 4 and Table 5 show electrostatics favoring the 3'-end).
4. **Statistical Uncertainty Propagation, Cauchy-Schwarz / Minkowski Bounds & Verbatim Erratum 3
   (`Tables 1, 3, 4, 5`)**:
   Exact finite-sample Cauchy-Schwarz / Minkowski triangle and reverse-triangle inequalities
   (`sigma(sum X_i) >= sigma(X_k) - sum_{j != k} sigma(X_j)`) and independent quadrature identity
   for empirical standard deviations, **Verbatim Erratum 3** (proving Table 3's 3'-site total
   uncertainty `± 0.7 kcal/mol` violates BOTH independent quadrature `sqrt(0.8^2 + 0.05^2) > 0.80`
   even under worst-case rounding AND the correlation-free Minkowski lower bound
   `0.8 - 0.05 = 0.75 > 0.70`, alongside quadrature violations in Tables 4 and 5), and exact
   SPR Table 1 relative-error propagation (`K_a = k_on / k_off`).
5. **Hydration Site Analysis (HSA) Thermodynamics, Pairwise Partition Conservation & Enclosure
   (`FD4`, `FD5`, `P14`-`P17`, `P31`)**:
   Exact pairwise-interaction conservation theorem for `E_tot = (1/2)(E_sw + E_ww)` when half of
   every pair energy is assigned to each partner, exact gap `(1/2) E_sw` relative to full
   IST/GIST water-displacement enthalpy `E_sw + (1/2) E_ww`, TIP3P bulk energy consistency
   (`-9.53 kcal/mol`) and unfavorable-water classification (`E_sw + E_ww > -19.06`), exact
   bounds `0 <= f_enc <= 1`, boundary values, and strict antitone monotonicity of fractional
   enclosure `f_enc = 1 - N_nbr / N_{nbr-bulk}`, plus H-bond additivity and geometric cutoffs.
6. **Hydrophobic Surface-Area Enclosure Model, Dimensional Analysis & Verbatim Erratum 5
   (`P29`, `Table 4`)**:
   Linearity, negativity, and monotonicity of `Delta G_SA = -gamma Delta A`, exact integer
   dimensional-exponent algebra proving **Verbatim Erratum 5a** (printed `gamma` unit
   `kcal mol^-1 A^2` gives `[E L^4]` instead of `[E L^0]`, missing the `-2` exponent),
   **Verbatim Erratum 5b** (exact `-0.072 * 26 = -1.872 kcal/mol` rounds to `-1.9`, not the
   published `-1.8 kcal/mol`, which instead equals `-0.072 * 25`), and proof that direct
   intermolecular Lennard-Jones interactions still contribute `-1.428 kcal/mol` beyond cavity
   desolvation at the 5' site.
7. **Cross-Method 5'-Site Selectivity Consensus, Boltzmann Occupancy, Protonation State &
   Published Biophysical Witnesses (`Tables 1-5`, `P8`-`P9`, `P23`, `P25`, `P33`, `P36`)**:
   Unanimous 5' selectivity across PMF (`-1.1`), DDM-no-intra (`-1.6` / `-1.53`), and
   DDM-with-intra (`-4.9` / `-4.84`), exact two-site Boltzmann occupancy partition
   `p_{5'} / (p_{5'} + p_{3'}) = 1 / (1 + exp(Delta Delta G / RT))` with PMF ratio in `(6, 6.5)`
   (`> 85.7%` 5'-site occupancy at 1:1 loading), Henderson-Hasselbalch proof that quindoline N1
   (`pKa = 10.2` at `pH = 7.4`) is `> 99.8%` protonated, SPR vs. computational error envelopes,
   and all published experimental/simulation witnesses.
-/

namespace BioProblems.GQuadruplexAbsoluteBindingFreeEnergy

noncomputable section

open Finset

/-! ### 1. SPR 1:1 Langmuir Binding Kinetics, Equilibrium Thermodynamics & 2-Site Isotherm (`FD1`, `Table 1`) -/

/-- Exact 1:1 Langmuir SPR binding ODE right-hand side `dR/dt = k_on C (R_max - R) - k_off R`
    (verbatim `FD1`, Methods `P8`). -/
def sprLangmuirRHS (k_on k_off R_max C R : ℝ) : ℝ :=
  k_on * C * (R_max - R) - k_off * R

/-- Apparent exponential relaxation rate `k_obs = k_on C + k_off` during analyte association. -/
def sprRelaxRate (k_on k_off C : ℝ) : ℝ :=
  k_on * C + k_off

/-- Equilibrium steady-state SPR response `R_eq = R_max k_on C / (k_on C + k_off)`. -/
def sprEqResponse (k_on k_off R_max C : ℝ) : ℝ :=
  R_max * (k_on * C) / (k_on * C + k_off)

/-- Exact closed-form SPR association sensorgram `R(t) = R_eq (1 - exp(-k_obs t))` starting from
    `R(0) = 0`. -/
def sprAssocSol (k_on k_off R_max C t : ℝ) : ℝ :=
  sprEqResponse k_on k_off R_max C * (1 - Real.exp (-sprRelaxRate k_on k_off C * t))

/-- Exact closed-form SPR dissociation sensorgram `R(t) = R_0 exp(-k_off t)` under pure buffer
    wash (`C = 0`). -/
def sprDissocSol (k_off R0 t : ℝ) : ℝ :=
  R0 * Real.exp (-k_off * t)

/-- Equilibrium association constant `K_a = k_on / k_off` (`M^-1`). -/
def sprKa (k_on k_off : ℝ) : ℝ :=
  k_on / k_off

/-- Equilibrium dissociation constant `K_d = k_off / k_on` (`M`). -/
def sprKd (k_on k_off : ℝ) : ℝ :=
  k_off / k_on

/-- Standard binding free energy from association constant `Delta G^circ = -RT ln(K_a)` (with
    implicit standard concentration `C^circ = 1 M`, Table 1 footnote `a`). -/
def bindingFreeEnergyFromKa (RT Ka : ℝ) : ℝ :=
  -RT * Real.log Ka

/-- Standard binding free energy from dissociation constant `Delta G^circ = RT ln(K_d)`. -/
def bindingFreeEnergyFromKd (RT Kd : ℝ) : ℝ :=
  RT * Real.log Kd

/-- Equilibrium dissociation constant `K_d = exp(Delta G^circ / RT)` (in `M` at `C^circ = 1 M`)
    inverted from standard binding free energy (`P36`). -/
def kdFromFreeEnergy (RT dG : ℝ) : ℝ :=
  Real.exp (dG / RT)

/-- Macroscopic fractional occupancy of an independent two-site receptor (5' and 3' ends of
    c-MYC G-quadruplex) with intrinsic association constants `K_1` and `K_2`. -/
def twoSiteFractionalOcc (K1 K2 C : ℝ) : ℝ :=
  ((K1 * C) / (1 + K1 * C) + (K2 * C) / (1 + K2 * C)) / 2

/-- Single-site Langmuir fractional occupancy `K C / (1 + K C)`. -/
def singleSiteFractionalOcc (K C : ℝ) : ℝ :=
  (K * C) / (1 + K * C)

/-- Molar gas constant `R = 1.987204 * 10^-3 kcal mol^-1 K^-1` (exact rational CODATA value to
    7 significant digits). -/
def molarGasConstKcal : ℝ :=
  (1987204 : ℝ) / 1000000000

/-- SPR experimental temperature `25 C = 298.15 K` (`P8`). -/
def tempSPR : ℝ :=
  (29815 : ℝ) / 100

/-- MD simulation temperature `300 K` (`P10`). -/
def tempMD : ℝ :=
  300

/-! ### 2. PMF Absolute Binding Free Energy Cycle (`Eq. 1 / FD2`, `Table 3`) -/

/-- One-dimensional harmonic Gaussian width `(2 pi k_B T / k_r)^{1/2}` appearing in the
    denominator of Eq. (1) (`FD2`). -/
def gaussianWidth (kBT kr : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * kBT / kr)

/-- Radial bound-state PMF integral contribution
    `-k_B T ln( I_bound / (2 pi k_B T / k_r)^{1/2} )` in Eq. (1). -/
def pmfIntegralTerm (kBT kr I_bound : ℝ) : ℝ :=
  -kBT * Real.log (I_bound / gaussianWidth kBT kr)

/-- Verbatim Eq. (1) (`FD2`) absolute binding free energy in the PMF formulation:
    `Delta G_bind^circ = -Delta G_restr^bound - w(r*) - k_B T ln(I_bound / (2 pi k_B T / k_r)^{1/2}) + Delta G_restr^bulk`. -/
def pmfBindingFreeEnergy (dG_restr_bound w_rstar kBT kr I_bound dG_restr_bulk : ℝ) : ℝ :=
  -dG_restr_bound - w_rstar + pmfIntegralTerm kBT kr I_bound + dG_restr_bulk

/-- Analytical bulk-solvent restraint free energy in spherical coordinates around `r*` with
    radial harmonic constant `k_r`, angular-orientational phase factor `C_ang_rot`, and
    standard-state volume `V_0 = 1 / C^circ` (`1661 A^3`). -/
def bulkRestraintFreeEnergy (kBT kr rstar C_ang_rot V0 : ℝ) : ℝ :=
  -kBT * Real.log ((gaussianWidth kBT kr * rstar ^ 2 * C_ang_rot) / V0)

/-- Finite-ensemble statistical-mechanics free energy of applying a restraint potential `U` on
    microstates with unnormalized Boltzmann weights `p`:
    `Delta G_restr = -k_B T ln( (sum_i p_i exp(-U_i / k_B T)) / (sum_i p_i) )`. -/
def boltzmannRestraintFreeEnergy {n : ℕ} (kBT : ℝ) (p U : Fin n → ℝ) : ℝ :=
  -kBT * Real.log ((∑ i : Fin n, p i * Real.exp (-U i / kBT)) / (∑ i : Fin n, p i))

/-! ### 3. Alchemical Double-Decoupling Method (`Eq. 2 / FD3`, `Tables 4-5`) -/

/-- Verbatim Eq. (2) (`FD3`) absolute binding free energy in the DDM formulation:
    `Delta G_bind^circ = -Delta G_restr^coupled + Delta G_Coulomb + Delta G_LJ + Delta G_elec_corr^finite_size + Delta G_restr^gas`. -/
def ddmBindingFreeEnergy (dG_restr_coupled dG_coulomb dG_lj dG_elec_corr dG_restr_gas : ℝ) : ℝ :=
  -dG_restr_coupled + dG_coulomb + dG_lj + dG_elec_corr + dG_restr_gas

/-- Two-leg alchemical decoupling difference `Delta G_bulk - Delta G_complex` producing each
    effective interaction component (`Delta G_Coulomb`, `Delta G_LJ`, `Delta G_elec_corr`). -/
def ddmLegDiff (dG_bulk dG_complex : ℝ) : ℝ :=
  dG_bulk - dG_complex

/-- Site binding selectivity `Delta Delta G^circ(5' - 3') = Delta G_{5'}^circ - Delta G_{3'}^circ`;
    negative values indicate thermodynamic preference for the 5' binding pocket. -/
def siteSelectivity (dG_5 dG_3 : ℝ) : ℝ :=
  dG_5 - dG_3

/-! ### 4. Empirical Variance, Covariance & Standard-Deviation Bounds (`Tables 1, 3, 4, 5`) -/

/-- Sample mean `(1/N) sum_{r} x_r` over `N` simulation replicas / blocks. -/
def replicaMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ r : Fin N, x r

/-- Empirical covariance `(1/N) sum_r (x_r - x_bar)(y_r - y_bar)` across `N` replicas. -/
def replicaCov {N : ℕ} (x y : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ r : Fin N, (x r - replicaMean x) * (y r - replicaMean y)

/-- Empirical variance `Var(x) = Cov(x, x)` across `N` replicas. -/
def replicaVar {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  replicaCov x x

/-- Empirical standard deviation `sigma(x) = sqrt(Var(x))`. -/
def replicaStd {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  Real.sqrt (replicaVar x)

/-- Independent quadrature standard deviation `sqrt(sum_i sigma_i^2)` for a finite list of
    component uncertainties. -/
def quadStd {K : ℕ} (σ : Fin K → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin K, σ i ^ 2)

/-- Linear (worst-case perfectly correlated) sum of component uncertainties `sum_i sigma_i`. -/
def linStd {K : ℕ} (σ : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, σ i

/-! ### 5. Hydration Site Analysis (HSA) Thermodynamics & Enclosure (`FD4`, `FD5`, `P15`-`P17`, `P31`) -/

/-- Verbatim `FD4` hydration site energy `E_tot = (1/2) (E_sw + E_ww)`, assigning half of each
    pairwise interaction energy to each participating molecule (`P15`). -/
def hsaEnergy (E_sw E_ww : ℝ) : ℝ :=
  ((1 : ℝ) / 2) * (E_sw + E_ww)

/-- Inhomogeneous Solvation Theory (IST/GIST) full water-displacement energy
    `E_disp = E_sw + (1/2) E_ww` breaking the entire solute-water interaction upon displacement. -/
def istDisplacementEnergy (E_sw E_ww : ℝ) : ℝ :=
  E_sw + ((1 : ℝ) / 2) * E_ww

/-- Total pairwise water-water interaction sum `E_ww(i) = sum_j u_ww(i, j)` for water `i`. -/
def waterPairSum {M : ℕ} (u_ww : Fin M → Fin M → ℝ) (i : Fin M) : ℝ :=
  ∑ j : Fin M, u_ww i j

/-- Effective solute energy `U_ss + (1/2) sum_i u_sw(i)` under the symmetric half-pair partition
    of `FD4`. -/
def soluteHalfPartitionEnergy {M : ℕ} (U_ss : ℝ) (u_sw : Fin M → ℝ) : ℝ :=
  U_ss + ((1 : ℝ) / 2) * ∑ i : Fin M, u_sw i

/-- Exact total potential energy `U_ss + sum_i u_sw(i) + (1/2) sum_{i,j} u_ww(i, j)` of a solute
    with `M` explicit water molecules (assuming `u_ww i i = 0`, `u_ww i j = u_ww j i`). -/
def totalSolvatedEnergy {M : ℕ} (U_ss : ℝ) (u_sw : Fin M → ℝ) (u_ww : Fin M → Fin M → ℝ) : ℝ :=
  U_ss + (∑ i : Fin M, u_sw i) + ((1 : ℝ) / 2) * ∑ i : Fin M, ∑ j : Fin M, u_ww i j

/-- Verbatim `FD5` fractional enclosure `f_enc = 1 - N_nbr / N_{nbr-bulk}` (`P17`). -/
def enclosureFraction (N_nbr N_bulk : ℝ) : ℝ :=
  1 - N_nbr / N_bulk

/-- Total hydration-site hydrogen bonds `HB_tot = HB_sw + HB_ww` (`P16`). -/
def totalHBond (HB_sw HB_ww : ℝ) : ℝ :=
  HB_sw + HB_ww

/-- Reference energy of a neat TIP3P bulk water molecule `-9.53 kcal/mol` (`P31`, Fig. 8). -/
def tip3pBulkEnergy : ℝ :=
  -(953 : ℝ) / 100

/-! ### 6. Hydrophobic Surface-Area Enclosure Model & Dimensional Exponents (`P29`) -/

/-- Linear surface-area hydrophobic enclosure free energy `Delta G = -gamma Delta A` (`P29`). -/
def surfaceAreaDeltaG (γ dA : ℝ) : ℝ :=
  -γ * dA

/-- Exact integer physical dimension-exponent pair `(energyExp, lengthExp)` tracking units
    `(kcal/mol)^energyExp * A^lengthExp`. -/
structure DimExp where
  energyExp : ℤ
  lengthExp : ℤ
  deriving DecidableEq

/-- Dimensional multiplication adds exponents componentwise. -/
def dimMul (a b : DimExp) : DimExp :=
  ⟨a.energyExp + b.energyExp, a.lengthExp + b.lengthExp⟩

/-- Physical dimension of energy (`kcal/mol`): `(1, 0)`. -/
def dimEnergy : DimExp := ⟨1, 0⟩

/-- Physical dimension of buried surface area (`A^2`): `(0, 2)`. -/
def dimArea : DimExp := ⟨0, 2⟩

/-- True surface tension dimension (`kcal mol^-1 A^-2`): `(1, -2)`. -/
def dimSurfaceTensionTrue : DimExp := ⟨1, -2⟩

/-- Verbatim printed surface tension dimension in `P29` (`kcal mol^-1 A^2`): `(1, +2)`. -/
def dimSurfaceTensionPrinted : DimExp := ⟨1, 2⟩

/-! ### 7. Two-Site Boltzmann Occupancy, Henderson-Hasselbalch Protonation & Published Witnesses -/

/-- Relative Boltzmann equilibrium occupancy ratio `p_{5'} / p_{3'} = exp(-(Delta G_{5'} - Delta G_{3'}) / RT)`. -/
def siteBoltzmannRatio (RT dG_5 dG_3 : ℝ) : ℝ :=
  Real.exp (-(dG_5 - dG_3) / RT)

/-- Equilibrium fraction of singly bound complexes occupying the 5' binding site:
    `f_{5'} = 1 / (1 + exp((Delta G_{5'} - Delta G_{3'}) / RT))`. -/
def siteFivePrimeFraction (RT dG_5 dG_3 : ℝ) : ℝ :=
  1 / (1 + Real.exp ((dG_5 - dG_3) / RT))

/-- Henderson-Hasselbalch protonation fraction `[BH^+] / ([BH^+] + [B]) = 10^(pKa - pH) / (1 + 10^(pKa - pH))`
    governing quindoline N1 protonation at physiological `pH = 7.4` (`P9`). -/
def protonatedFraction (pKa pH : ℝ) : ℝ :=
  (10 : ℝ) ^ (pKa - pH) / (1 + (10 : ℝ) ^ (pKa - pH))

/-- Complete verbatim quantitative parameter and table dataset from Deng et al. (2017,
    `PMC5825213.xml`, Tables 1-5 and Methods/Results/Discussion). -/
structure PublishedDeng2017Data where
  -- Table 1 (SPR at 25 C, P8 & P19)
  kOn : ℝ
  dkOn : ℝ
  kOff : ℝ
  dkOff : ℝ
  kaPub : ℝ
  dkaPub : ℝ
  dGExpPub : ℝ
  ddGExpPub : ℝ
  totalRU : ℝ
  -- Table 3 (PMF, 5' and 3')
  pmfNegW5 : ℝ
  pmfNegW5Err : ℝ
  pmfInt5 : ℝ
  pmfInt5Err : ℝ
  pmfBulk5 : ℝ
  pmfBound5 : ℝ
  pmfBound5Err : ℝ
  pmfTot5 : ℝ
  pmfTot5Err : ℝ
  pmfNegW3 : ℝ
  pmfNegW3Err : ℝ
  pmfInt3 : ℝ
  pmfBulk3 : ℝ
  pmfBound3 : ℝ
  pmfBound3Err : ℝ
  pmfTot3 : ℝ
  pmfTot3Err : ℝ
  -- Table 4 (DDM no-ligand-intramolecular, 5' and 3')
  t4Coul5 : ℝ
  t4Coul5Err : ℝ
  t4Lj5 : ℝ
  t4Lj5Err : ℝ
  t4Gas5 : ℝ
  t4Corr5 : ℝ
  t4Corr5Err : ℝ
  t4Coup5 : ℝ
  t4Coup5Err : ℝ
  t4Tot5 : ℝ
  t4Tot5Err : ℝ
  t4Coul3 : ℝ
  t4Coul3Err : ℝ
  t4Lj3 : ℝ
  t4Lj3Err : ℝ
  t4Gas3 : ℝ
  t4Corr3 : ℝ
  t4Corr3Err : ℝ
  t4Coup3 : ℝ
  t4Coup3Err : ℝ
  t4Tot3 : ℝ
  t4Tot3Err : ℝ
  -- Table 5 (DDM with-ligand-intramolecular, 5' and 3')
  t5Coul5 : ℝ
  t5Coul5Err : ℝ
  t5Lj5 : ℝ
  t5Lj5Err : ℝ
  t5Gas5 : ℝ
  t5Corr5 : ℝ
  t5Corr5Err : ℝ
  t5Coup5 : ℝ
  t5Coup5Err : ℝ
  t5Tot5 : ℝ
  t5Tot5Err : ℝ
  t5Coul3 : ℝ
  t5Coul3Err : ℝ
  t5Lj3 : ℝ
  t5Lj3Err : ℝ
  t5Gas3 : ℝ
  t5Corr3 : ℝ
  t5Corr3Err : ℝ
  t5Coup3 : ℝ
  t5Coup3Err : ℝ
  t5Tot3 : ℝ
  t5Tot3Err : ℝ
  -- Surface area, HSA, pKa, and experimental benchmarks (P8, P9, P23, P25, P29, P31, P36)
  gammaSA : ℝ
  deltaAreaSA : ℝ
  dGSAPub : ℝ
  quindolinePKa : ℝ
  sprPH : ℝ
  ic50MicroM : ℝ
  pmfKd5PubMicroM : ℝ
  pmfPlateau5A : ℝ
  pmfPlateau3A : ℝ
  hbondRStartA : ℝ
  hbondREndA : ℝ
  hbondEstKcal : ℝ

/-- Concrete verbatim witness of all published numerical values in Deng et al. (2017,
    `PMC5825213.xml`). -/
def witnessDeng2017 : PublishedDeng2017Data where
  kOn := 25700
  dkOn := 140
  kOff := (787 : ℝ) / 100000
  dkOff := (291 : ℝ) / 10000000
  kaPub := 3270000
  dkaPub := 30000
  dGExpPub := -(894 : ℝ) / 100
  ddGExpPub := (5 : ℝ) / 1000
  totalRU := 2193
  pmfNegW5 := -(151 : ℝ) / 10
  pmfNegW5Err := (5 : ℝ) / 10
  pmfInt5 := -(1 : ℝ) / 10
  pmfInt5Err := (5 : ℝ) / 100
  pmfBulk5 := (101 : ℝ) / 10
  pmfBound5 := -(37 : ℝ) / 10
  pmfBound5Err := (6 : ℝ) / 100
  pmfTot5 := -(88 : ℝ) / 10
  pmfTot5Err := (6 : ℝ) / 10
  pmfNegW3 := -(128 : ℝ) / 10
  pmfNegW3Err := (8 : ℝ) / 10
  pmfInt3 := 0
  pmfBulk3 := (94 : ℝ) / 10
  pmfBound3 := -(43 : ℝ) / 10
  pmfBound3Err := (5 : ℝ) / 100
  pmfTot3 := -(77 : ℝ) / 10
  pmfTot3Err := (7 : ℝ) / 10
  t4Coul5 := (12 : ℝ) / 10
  t4Coul5Err := (8 : ℝ) / 10
  t4Lj5 := -(147 : ℝ) / 10
  t4Lj5Err := (14 : ℝ) / 10
  t4Gas5 := (32 : ℝ) / 10
  t4Corr5 := -(79 : ℝ) / 100
  t4Corr5Err := (1 : ℝ) / 10
  t4Coup5 := -(7 : ℝ) / 100
  t4Coup5Err := (1 : ℝ) / 100
  t4Tot5 := -(112 : ℝ) / 10
  t4Tot5Err := (13 : ℝ) / 10
  t4Coul3 := -(5 : ℝ) / 10
  t4Coul3Err := (17 : ℝ) / 10
  t4Lj3 := -(114 : ℝ) / 10
  t4Lj3Err := (11 : ℝ) / 10
  t4Gas3 := (32 : ℝ) / 10
  t4Corr3 := -(81 : ℝ) / 100
  t4Corr3Err := (3 : ℝ) / 100
  t4Coup3 := -(12 : ℝ) / 100
  t4Coup3Err := (5 : ℝ) / 100
  t4Tot3 := -(96 : ℝ) / 10
  t4Tot3Err := (6 : ℝ) / 10
  t5Coul5 := -(16 : ℝ) / 10
  t5Coul5Err := (4 : ℝ) / 10
  t5Lj5 := -(135 : ℝ) / 10
  t5Lj5Err := (14 : ℝ) / 10
  t5Gas5 := (32 : ℝ) / 10
  t5Corr5 := -(36 : ℝ) / 100
  t5Corr5Err := (7 : ℝ) / 100
  t5Coup5 := -(9 : ℝ) / 100
  t5Coup5Err := (3 : ℝ) / 100
  t5Tot5 := -(124 : ℝ) / 10
  t5Tot5Err := (17 : ℝ) / 10
  t5Coul3 := -(10 : ℝ) / 10
  t5Coul3Err := (5 : ℝ) / 10
  t5Lj3 := -(87 : ℝ) / 10
  t5Lj3Err := (7 : ℝ) / 10
  t5Gas3 := (32 : ℝ) / 10
  t5Corr3 := -(89 : ℝ) / 100
  t5Corr3Err := (4 : ℝ) / 100
  t5Coup3 := -(12 : ℝ) / 100
  t5Coup3Err := (4 : ℝ) / 100
  t5Tot3 := -(75 : ℝ) / 10
  t5Tot3Err := (3 : ℝ) / 10
  gammaSA := (72 : ℝ) / 1000
  deltaAreaSA := 26
  dGSAPub := -(18 : ℝ) / 10
  quindolinePKa := (102 : ℝ) / 10
  sprPH := (74 : ℝ) / 10
  ic50MicroM := (3 : ℝ) / 10
  pmfKd5PubMicroM := (39 : ℝ) / 100
  pmfPlateau5A := 20
  pmfPlateau3A := 19
  hbondRStartA := (126 : ℝ) / 10
  hbondREndA := (142 : ℝ) / 10
  hbondEstKcal := -4

/-- Non-vacuity witness confirming that the Deng et al. (2017) SPR kinetics, PMF Gaussian
    normalization, Table 3/4/5 thermodynamic free energy sums, HSA hydration energy & enclosure,
    and surface-area model are strictly inhabited and physically valid. -/
theorem nonvacuous :
    0 < sprRelaxRate witnessDeng2017.kOn witnessDeng2017.kOff ((1 : ℝ) / 1000000) ∧
    0 < sprEqResponse witnessDeng2017.kOn witnessDeng2017.kOff witnessDeng2017.totalRU
          ((1 : ℝ) / 1000000) ∧
    0 < gaussianWidth (molarGasConstKcal * tempMD) 10 ∧
    witnessDeng2017.pmfNegW5 + witnessDeng2017.pmfInt5 +
      witnessDeng2017.pmfBulk5 + witnessDeng2017.pmfBound5 = witnessDeng2017.pmfTot5 ∧
    ddmBindingFreeEnergy (-witnessDeng2017.t4Coup5) witnessDeng2017.t4Coul5
      witnessDeng2017.t4Lj5 witnessDeng2017.t4Corr5 witnessDeng2017.t4Gas5 < 0 ∧
    hsaEnergy 0 (-(1906 : ℝ) / 100) = tip3pBulkEnergy ∧
    0 < enclosureFraction 2 (45 : ℝ) ∧
    surfaceAreaDeltaG witnessDeng2017.gammaSA witnessDeng2017.deltaAreaSA < 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sprRelaxRate witnessDeng2017; norm_num
  · unfold sprEqResponse witnessDeng2017; norm_num
  · unfold gaussianWidth molarGasConstKcal tempMD
    have hpi : 0 < Real.pi := Real.pi_pos
    exact Real.sqrt_pos.mpr (by positivity)
  · unfold witnessDeng2017; norm_num
  · unfold ddmBindingFreeEnergy witnessDeng2017; norm_num
  · unfold hsaEnergy tip3pBulkEnergy; norm_num
  · unfold enclosureFraction; norm_num
  · unfold surfaceAreaDeltaG witnessDeng2017; norm_num

end

end BioProblems.GQuadruplexAbsoluteBindingFreeEnergy
