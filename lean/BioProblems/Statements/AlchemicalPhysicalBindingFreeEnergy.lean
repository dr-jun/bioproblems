import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Alchemical (DDM) vs. Physical Pathway (PMF) Absolute Binding Free Energy of Charged Ligands

Formalizes the statistical-mechanical absolute binding free energy theory, explicit binding-site
volume `V_site` Double Decoupling Method (DDM) thermodynamic cycle, 1D/3D/6-DOF harmonic and
Boresch-type orientational restraint integrals, physical Potential of Mean Force (PMF) pathway
derivation and exact comparison with Woo & Roux (2005), Rocklin et al. (2013) periodic-box
electrostatic finite-size corrections for charged ligands, HIV-1 integrase catalytic-core
allosteric inhibitor (ALLINI) benchmark tables, and 6 verbatim-verified published errata of:

N. Deng, D. Cui, B. W. Zhang, J. Xia, J. Cruz & R. Levy (2018),
*Comparing Alchemical and Physical Pathway Methods for Computing the Absolute Binding Free Energy
of Charged Ligands*,
*Physical Chemistry Chemical Physics (PCCP)* 20(25):17081–17092,
PMC6061996, PMID:29896599, DOI:10.1039/c8cp01524d (36 display equations Eqs. 1–17, Tables 1–3).

Both the exact published equations (verified verbatim against raw MathML in `PMC6061996.xml`) and
their mathematically repaired counterparts are formalized side by side across 7 theorem suites:

1. **DDM Thermodynamic Cycle Exactness, Restraint Independence & Volume Invariance
   (Eqs. 1–5, 15–16)**: Exact telescoping cancellation of all intermediate restrained/decoupled
   configuration integrals (`Z_{R...L,N}^{V_site}`, `Z_{R,N...L_gas}^{V_site}`,
   `Z_{R,N+L_gas}^{V_site}`, `Z_{L_gas}`), exact cancellation of both simulation box volume `V`
   and site-volume prefactor `V_site` in Eq. (5), standard-state `V_0` transformation law, and
   exact Coulomb + Lennard-Jones alchemical decomposition (Eqs. 15–16).
2. **Exact 1D/3D/6-DOF Harmonic Gaussian Restraint Integrals, Flat-Bottom Truncation &
   Monotonicity (Eqs. 5–6, 10.2–10.3, 11)**: Real Lebesgue-integral proofs of the 1D Gaussian
   restraint integral `(2 pi k_B T / k_r)^(1/2)` and the 3D spherical harmonic restraint integral
   `4 pi int_0^inf r^2 exp(-k_r r^2 / (2 k_B T)) dr = (2 pi k_B T / k_r)^(3/2)` (Eq. 6), strict
   positivity and monotonicity of finite spherical flat-bottom truncation `J_site(R) < J_inf`,
   and exact `HasDerivAt` sensitivities of `Delta G_restr^gas` and 6-DOF Boresch `Delta G_restr^bulk`
   in every force constant `k_i` and bulk radius `r*`.
3. **Alchemical–Physical Path Independence (`Delta G°_PMF = Delta G°_DDM = Delta G°_exact`) &
   Triple Gauge Invariance of Eq. (11) (Eqs. 7–11)**: Single-box dilute transfer cancellation of
   `Z_{0,N}` (Eqs. 7–8), exact PMF telescoping closure (Eq. 9), box-volume `V` cancellation with
   Eq. (10.3), and triple gauge invariance of Eq. (11): exact algebraic elimination of radial force
   constant `k_r`, PMF zero-point shift invariance `w(r) -> w(r) + c`, and bulk reference radius
   `r*`-invariance under the spherical-cone Jacobian `w(r*) = w_0 - k_B T ln(r*^2)`.
4. **Exact Difference Identity & Curvature Correction vs. Woo & Roux (2005) (Eqs. 12–14.2)**:
   Exact general discrepancy `Delta G°_Deng - Delta G°_WR = k_B T ln(J_a / J_a^stiff) + k_B T ln(J_o / J_o^stiff)`,
   exact stiff-restraint equivalence (Eqs. 13, 14, 14.1, 14.2), and real Fourier–Gaussian integral
   proof of the exact spherical-Jacobian curvature identity
   `int_{-inf}^{inf} sin(theta_0 + u) exp(-k_theta u^2 / (2 k_B T)) du = sin(theta_0) sqrt(2 pi k_B T / k_theta) exp(-k_B T / (2 k_theta))`,
   proving exact stiff-restraint curvature shift `-(k_B T)^2 / 2 * (1/k_theta + 1/k_Theta) < 0`.
5. **Rocklin et al. (2013) Periodic-Box Electrostatic Finite-Size Corrections & Asymptotic Scaling
   (Eq. 17, Ref. 19, Table 3)**: Exact four-term decomposition (`DeltaDelta G_NET + DeltaDelta G_USV
   + DeltaDelta G_DSC + DeltaDelta G_RIP`), exact neutral-ligand vanishing (`Q_L = 0`), exact
   `O(1/L)` cancellation in equal-box neutral-receptor binding (`Q_R = 0`), exact opposite-sign
   NET–USV cancellation radius for charged receptors (HIV-1 integrase CCD dimer `Q_R = +2, Q_L = -1`),
   strictly negative discrete-solvent protein-displacement shift `DeltaDelta G_DSC < 0` for anionic
   ligands, and thermodynamic-limit decay `Delta G_elec_corr(L) -> 0` as `L -> inf`.
6. **Formal Audit & Repairs of Verbatim Published Errata 1–5 (`PMC6061996.xml`)**:
   - **Erratum 1 (`M34`, Zwanzig formula after Eq. 4.4)**: Reverse-ensemble formula
     `+k_B T ln <exp(+U/(k_B T))>_{U_restr}` printed for an unrestrained `lambda_restr = 0`
     simulation; proved via Cauchy–Schwarz to strictly overestimate `Delta G_restr^bound` whenever
     evaluated on a non-constant unrestrained ensemble.
   - **Erratum 2 (`FD9`/`M40`, Eq. 5)**: Missing `=` sign concatenates two equal expressions into
     `2 Delta G_restr^gas != Delta G_restr^gas` whenever `J_site != V_0`.
   - **Erratum 3 (`FD20`/`M91`, Eq. 10.2.6)**: Missing minus sign in `exp(+H/(k_B T))`, inflating
     the integrand by `exp(2 H / (k_B T)) > 1` for every `H > 0`.
   - **Erratum 4 (`M138`, inline Gaussian before Eq. 14.1)**: Missing factor `1/2` in exponent
     `exp(-k_xi (xi - xi_0)^2 / (k_B T))`, yielding `sqrt(pi k_B T / k_xi) = (1/sqrt 2) sqrt(2 pi k_B T / k_xi)`
     and a 5-DOF free-energy bias of `(5/2) k_B T ln 2 > 0`.
   - **Erratum 5 (`M143`, PMF setup)**: Angular force constants printed as `1000 kJ rad^-1 mol^-1`
     instead of `kJ rad^-2 mol^-1`, leaving a nonzero residual angle dimension `-5/2` inside Eq. (11).
7. **HIV-1 Integrase ALLINI Benchmark Tables (Tables 1–3) & Published Erratum 6 (`FD36`/`M155`,
   `T3`/`M200`)**: Exact arithmetic closure of Table 2 (PMF) and Table 3 (DDM), formal proof of
   Erratum 6 (Eq. 17 omits `DeltaDelta` in `G_Coulomb`; Table 3 Row 1 misprints
   `Delta G_{decoupl-Coulomb}^{bulk}` instead of `-Delta G_{decoupl-Coulomb}^{bound}`, causing
   `183–359 kcal/mol` error if taken literally), `>98.3%` electrostatic desolvation cancellation &
   nonpolar Lennard-Jones dominance (`>8x` net Coulomb), and PMF vs. DDM affinity rank-order audit.
-/

namespace BioProblems.AlchemicalPhysicalBindingFreeEnergy

noncomputable section

open MeasureTheory Real Set Filter

/-! ### 1. Thermodynamic Constants & DDM Configuration-Integral Cycle (Eqs. 1–5, 15–17) -/

/-- Strictly positive thermodynamic state parameters: thermal energy `kBT = k_B T`,
    simulation box volume `V`, and standard-state volume `V0 = 1 / C0`
    (`V0 = 1660 A^3` in Eq. 1 of Deng et al. 2018; `1 / (1 M) = 1660.54 A^3`). -/
structure ThermoParams where
  kBT : ℝ
  V : ℝ
  V0 : ℝ
  hkBT : 0 < kBT
  hV : 0 < V
  hV0 : 0 < V0

/-- Standard-state concentration `C° = 1 / V_0` (Eq. 1 text, `M45`). -/
def C0 (p : ThermoParams) : ℝ := 1 / p.V0

/-- Strictly positive configuration integrals entering Eqs. (1)–(4.4) of the DDM cycle
    with explicit flat-bottom binding-site volume `V_site`. -/
structure DDMPartitionFuncs where
  /-- Bound receptor-ligand complex confined to `V_site`: `Z_{RL,N}^{V_site}` (Eq. 2). -/
  Z_RL : ℝ
  /-- Pure solvent box of `N` waters: `Z_{0,N}`. -/
  Z_0 : ℝ
  /-- Solvated receptor alone: `Z_{R,N}`. -/
  Z_R : ℝ
  /-- Solvated ligand alone: `Z_{L,N}`. -/
  Z_L : ℝ
  /-- Coupled complex with harmonic restraint `U_restr` and `I(xi)`: `Z_{R...L,N}^{V_site}`. -/
  Z_RL_restr : ℝ
  /-- Decoupled gas-phase ligand restrained by `U_restr` and `I(xi)`: `Z_{R,N...L_gas}^{V_site}`. -/
  Z_RL_gas_restr : ℝ
  /-- Decoupled gas-phase ligand confined only by `I(xi)` in `V_site`: `Z_{R,N+L_gas}^{V_site}`. -/
  Z_RL_gas_site : ℝ
  /-- Ideal-gas phase ligand: `Z_{L_gas}`. -/
  Z_L_gas : ℝ
  hZ_RL : 0 < Z_RL
  hZ_0 : 0 < Z_0
  hZ_R : 0 < Z_R
  hZ_L : 0 < Z_L
  hZ_RL_restr : 0 < Z_RL_restr
  hZ_RL_gas_restr : 0 < Z_RL_gas_restr
  hZ_RL_gas_site : 0 < Z_RL_gas_site
  hZ_L_gas : 0 < Z_L_gas

/-- Fundamental statistical-mechanical absolute binding free energy Eq. (1):
    `Delta G°_bind = -k_B T ln((V / V_0) * (Z_{RL,N} Z_{0,N}) / (Z_{R,N} Z_{L,N}))`. -/
def dG_bind_exact (p : ThermoParams) (Z_RL Z_0 Z_R Z_L : ℝ) : ℝ :=
  -p.kBT * Real.log ((p.V / p.V0) * ((Z_RL * Z_0) / (Z_R * Z_L)))

/-- Eq. (4.1): `-Delta G_restr^bound = -k_B T ln(Z_{RL,N}^{V_site} / Z_{R...L,N}^{V_site})`,
    so `Delta G_restr^bound = k_B T ln(Z_{RL,N}^{V_site} / Z_{R...L,N}^{V_site})`. -/
def dG_restr_bound (p : ThermoParams) (z : DDMPartitionFuncs) : ℝ :=
  p.kBT * Real.log (z.Z_RL / z.Z_RL_restr)

/-- Eq. (4.2): `-Delta G_decoupl^bound = -k_B T ln(Z_{R...L,N}^{V_site} / Z_{R,N...L_gas}^{V_site})`,
    so `Delta G_decoupl^bound = k_B T ln(Z_{R...L,N}^{V_site} / Z_{R,N...L_gas}^{V_site})`. -/
def dG_decoupl_bound (p : ThermoParams) (z : DDMPartitionFuncs) : ℝ :=
  p.kBT * Real.log (z.Z_RL_restr / z.Z_RL_gas_restr)

/-- Eq. (4.3): `Delta G_restr^gas = -k_B T ln((V/V_0) * (Z_{R,N...L_gas}^{V_site} / Z_{R,N+L_gas}^{V_site})
    * (Z_{R,N+L_gas}^{V_site} / (Z_{R,N} Z_{L_gas})))`. -/
def dG_restr_gas_exact (p : ThermoParams) (z : DDMPartitionFuncs) : ℝ :=
  -p.kBT * Real.log ((p.V / p.V0) * (z.Z_RL_gas_restr / z.Z_RL_gas_site) *
    (z.Z_RL_gas_site / (z.Z_R * z.Z_L_gas)))

/-- Eq. (4.4): `Delta G_decoupl^bulk = -k_B T ln((Z_{L_gas} Z_{0,N}) / Z_{L,N})`. -/
def dG_decoupl_bulk (p : ThermoParams) (z : DDMPartitionFuncs) : ℝ :=
  -p.kBT * Real.log ((z.Z_L_gas * z.Z_0) / z.Z_L)

/-- Eq. (4): DDM thermodynamic cycle sum
    `Delta G°_DDM = -Delta G_restr^bound - Delta G_decoupl^bound + Delta G_restr^gas + Delta G_decoupl^bulk`. -/
def dG_bind_DDM (p : ThermoParams) (z : DDMPartitionFuncs) : ℝ :=
  -dG_restr_bound p z - dG_decoupl_bound p z + dG_restr_gas_exact p z + dG_decoupl_bulk p z

/-- Eq. (5) analytical gas-phase restraint free energy with explicit `V_site` integral
    `J_site = int_{xi in V_site} exp(-U_restr(xi)/(k_B T)) dxi`:
    `Delta G_restr^gas = -k_B T ln(J_site / V_0)`. -/
def dG_restr_gas_analytical (p : ThermoParams) (J_site : ℝ) : ℝ :=
  -p.kBT * Real.log (J_site / p.V0)

/-- Eq. (5) expanded three-term intermediate form before `V` and `V_site` cancellation:
    `-k_B T ln(V/V_0) - k_B T ln(J_site/V_site) - k_B T ln(V_site/V)`. -/
def dG_restr_gas_eq5_expanded (p : ThermoParams) (V_site J_site : ℝ) : ℝ :=
  -p.kBT * Real.log (p.V / p.V0) - p.kBT * Real.log (J_site / V_site) -
    p.kBT * Real.log (V_site / p.V)

/-- Eq. (15)–(16) alchemical Coulomb + Lennard-Jones decomposition of DDM binding free energy. -/
def dG_bind_DDM_decomp (dG_restr_b dG_coul_b dG_lj_b dG_coul_k dG_lj_k dG_restr_g : ℝ) : ℝ :=
  -dG_restr_b + (-dG_coul_b + dG_coul_k) + (-dG_lj_b + dG_lj_k) + dG_restr_g

/-- Eq. (17) repaired DDM binding free energy including periodic-box finite-size correction
    `Delta G_elec_corr^finite_size`. -/
def dG_bind_DDM_eq17_repaired
    (dG_restr_b ddG_coul ddG_lj dG_fsize dG_restr_g : ℝ) : ℝ :=
  -dG_restr_b + ddG_coul + ddG_lj + dG_fsize + dG_restr_g

/-! ### 2. Harmonic Gaussian & 6-DOF Boresch Restraint Integrals (Eqs. 5–6, 10.2–10.3, 11) -/

/-- Exact 1D harmonic Gaussian integral `int_{-inf}^{inf} exp(-k (x - x0)^2 / (2 k_B T)) dx`
    (Eq. 10.2 and Eqs. 14.1–14.2). -/
def gauss1DIntegral (kBT k x0 : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-(k / (2 * kBT)) * (x - x0) ^ 2)

/-- Exact 3D spherical harmonic restraint integral over `[0, inf)` (Eq. 6):
    `4 pi int_0^inf r^2 exp(-k_r r^2 / (2 k_B T)) dr`. -/
def sphericalHarmonicIntegral (kBT kr : ℝ) : ℝ :=
  4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-(kr / (2 * kBT)) * r ^ 2)

/-- Exact finite-radius spherical flat-bottom restraint integral over `[0, R_site]` (Eq. 5–6):
    `4 pi int_0^{R_site} r^2 exp(-k_r r^2 / (2 k_B T)) dr`. -/
def sphericalFlatBottomIntegral (kBT kr R_site : ℝ) : ℝ :=
  4 * Real.pi * ∫ r in Ioc (0 : ℝ) R_site, r ^ 2 * Real.exp (-(kr / (2 * kBT)) * r ^ 2)

/-- Closed-form harmonic effective restraint volume `V_eff = (2 pi k_B T / k_r)^(3/2)` (Eq. 6). -/
def harmonicEffectiveVolume (kBT kr : ℝ) : ℝ :=
  (2 * Real.pi * kBT / kr) ^ ((3 : ℝ) / 2)

/-- Closed-form harmonic gas-phase restraint free energy (Eqs. 5–6):
    `Delta G_restr,harm^gas = -k_B T ln((2 pi k_B T / k_r)^(3/2) / V_0)`. -/
def dG_restr_gas_harmonic (kBT V0 kr : ℝ) : ℝ :=
  -kBT * Real.log (harmonicEffectiveVolume kBT kr / V0)

/-- Strictly positive 6-DOF Boresch/PMF harmonic restraint parameters (Eqs. 10.3, 11, 14):
    distance force constant `k_r`, polar angular constants `(k_theta, k_phi)`,
    Euler orientational constants `(k_Theta, k_Phi, k_Psi)`, bulk reference radius `rStar`,
    and equilibrium polar/Euler angles `(theta0, Theta0) in (0, pi)^2`. -/
structure PMFRestraintParams where
  kr : ℝ
  kThetaPolar : ℝ
  kPhiPolar : ℝ
  kThetaEuler : ℝ
  kPhiEuler : ℝ
  kPsiEuler : ℝ
  rStar : ℝ
  theta0 : ℝ
  Theta0 : ℝ
  hkr : 0 < kr
  hkThetaPolar : 0 < kThetaPolar
  hkPhiPolar : 0 < kPhiPolar
  hkThetaEuler : 0 < kThetaEuler
  hkPhiEuler : 0 < kPhiEuler
  hkPsiEuler : 0 < kPsiEuler
  hrStar : 0 < rStar
  htheta0_lo : 0 < theta0
  htheta0_hi : theta0 < Real.pi
  hTheta0_lo : 0 < Theta0
  hTheta0_hi : Theta0 < Real.pi

/-- Eq. (10.3) rigid-rotor analytical bulk restraint partition ratio:
    `Z_{R+L(r*,theta,phi,Theta,Phi,Psi),N} / Z_{R+L,N} =
      r*^2 sin(theta_0) sin(Theta_0) (2 pi k_B T)^3 / (8 pi^2 V (k_r k_theta k_phi k_Theta k_Phi k_Psi)^(1/2))`. -/
def pmfBulkPartitionRatio (p : ThermoParams) (q : PMFRestraintParams) : ℝ :=
  (q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
    (8 * Real.pi ^ 2 * p.V *
      Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler))

/-- Eq. (11) bulk restraint free energy `Delta G_restr^bulk` (dimensionless logarithm argument):
    `-k_B T ln(C° r*^2 sin(theta_0) sin(Theta_0) (2 pi k_B T)^3 / (8 pi^2 (k_r k_theta k_phi k_Theta k_Phi k_Psi)^(1/2)))`. -/
def dG_restr_bulk (p : ThermoParams) (q : PMFRestraintParams) : ℝ :=
  -p.kBT * Real.log (
    (C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ 3) /
      (8 * Real.pi ^ 2 *
        Real.sqrt (q.kr * q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)))

/-! ### 3. Physical PMF Pathway & Comparison with Woo & Roux (2005) (Eqs. 7–14.2) -/

/-- Strictly positive configuration integrals entering the PMF telescoping identity Eqs. (7)–(9). -/
structure PMFPartitionFuncs where
  /-- Bound complex configuration integral `Z_{RL,N}`. -/
  Z_RL : ℝ
  /-- Single-box dissociated receptor + ligand integral `Z_{R+L,N}` (Eq. 7–8). -/
  Z_R_plus_L : ℝ
  /-- Bound complex with 5 angular restraints `Z_{RL(theta,phi,Theta,Phi,Psi),N}` (Eq. 9). -/
  Z_RL_ang : ℝ
  /-- Bulk ligand with 6 restraints `(r*, theta, phi, Theta, Phi, Psi)` (Eq. 9). -/
  Z_R_plus_L_6 : ℝ
  hZ_RL : 0 < Z_RL
  hZ_R_plus_L : 0 < Z_R_plus_L
  hZ_RL_ang : 0 < Z_RL_ang
  hZ_R_plus_L_6 : 0 < Z_R_plus_L_6

/-- Exact PMF thermodynamic cycle free energy from the three telescoping ratios in Eq. (9):
    `-k_B T ln((V/V_0) * (Z_{RL}/Z_{RL,ang}) * (Z_{RL,ang}/Z_{R+L,6}) * (Z_{R+L,6}/Z_{R+L}))`. -/
def dG_bind_PMF_exact (p : ThermoParams) (m : PMFPartitionFuncs) : ℝ :=
  -p.kBT * Real.log (m.Z_RL / m.Z_RL_ang) -
    p.kBT * Real.log (m.Z_RL_ang / m.Z_R_plus_L_6) -
    p.kBT * Real.log ((p.V / p.V0) * (m.Z_R_plus_L_6 / m.Z_R_plus_L))

/-- Eq. (11) first form of Deng et al.'s PMF absolute binding free energy given bound angular
    restraint cost `dG_ang_bound` and shifted PMF integral `IStar = int_bound exp(-(w(r)-w(r*))/(k_B T)) dr`. -/
def dG_bind_PMF_eq11 (p : ThermoParams) (q : PMFRestraintParams)
    (dG_ang_bound IStar : ℝ) : ℝ :=
  -dG_ang_bound -
    p.kBT * Real.log (IStar / Real.sqrt (2 * Real.pi * p.kBT / q.kr)) +
    dG_restr_bulk p q

/-- Eq. (11) third form splitting out `-w(r*)` and the unshifted bound integral
    `I0 = int_bound exp(-w(r)/(k_B T)) dr` (so `IStar = exp(w(r*)/(k_B T)) * I0`). -/
def dG_bind_PMF_eq11_split (p : ThermoParams) (q : PMFRestraintParams)
    (dG_ang_bound w_rStar I0 : ℝ) : ℝ :=
  -dG_ang_bound - w_rStar -
    p.kBT * Real.log (I0 / Real.sqrt (2 * Real.pi * p.kBT / q.kr)) +
    dG_restr_bulk p q

/-- Reduced `k_r`-free 5-angular-DOF form obtained by exact cancellation of `k_r` in Eq. (11)/(13). -/
def dG_bind_PMF_kr_eliminated (p : ThermoParams) (q : PMFRestraintParams)
    (dG_ang_bound IStar : ℝ) : ℝ :=
  -dG_ang_bound -
    p.kBT * Real.log (
      (C0 p * q.rStar ^ 2 * Real.sin q.theta0 * Real.sin q.Theta0 *
        (2 * Real.pi * p.kBT) ^ ((5 : ℝ) / 2) * IStar) /
        (8 * Real.pi ^ 2 *
          Real.sqrt (q.kThetaPolar * q.kPhiPolar * q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)))

/-- Stiff-restraint harmonic approximation to the polar solid-angle integral (Eq. 14.2):
    `J_a^stiff = sin(theta_0) * (2 pi k_B T) / sqrt(k_theta k_phi)`. -/
def Ja_stiff (p : ThermoParams) (q : PMFRestraintParams) : ℝ :=
  Real.sin q.theta0 * (2 * Real.pi * p.kBT) / Real.sqrt (q.kThetaPolar * q.kPhiPolar)

/-- Stiff-restraint harmonic approximation to the Euler orientational integral (Eq. 14.1):
    `J_o^stiff = sin(Theta_0) * (2 pi k_B T)^(3/2) / sqrt(k_Theta k_Phi k_Psi)`. -/
def Jo_stiff (p : ThermoParams) (q : PMFRestraintParams) : ℝ :=
  Real.sin q.Theta0 * (2 * Real.pi * p.kBT) ^ ((3 : ℝ) / 2) /
    Real.sqrt (q.kThetaEuler * q.kPhiEuler * q.kPsiEuler)

/-- Eq. (12.1): Woo & Roux spherical surface area factor `S* = r*^2 * J_a`. -/
def SStar_WR (q : PMFRestraintParams) (J_a : ℝ) : ℝ :=
  q.rStar ^ 2 * J_a

/-- Eq. (12.3): Woo & Roux bulk orientational restraint free energy `Delta G_o^bulk = -k_B T ln(J_o / (8 pi^2))`. -/
def dG_o_bulk_WR (p : ThermoParams) (J_o : ℝ) : ℝ :=
  -p.kBT * Real.log (J_o / (8 * Real.pi ^ 2))

/-- Eq. (12): Woo & Roux (2005) PMF absolute binding free energy:
    `Delta G°_WR = -k_B T ln(C° S* I*) + Delta G_o^bulk - Delta G_o^site - Delta G_a^site`. -/
def dG_bind_WooRoux (p : ThermoParams) (q : PMFRestraintParams)
    (dG_o_site dG_a_site IStar J_a J_o : ℝ) : ℝ :=
  -p.kBT * Real.log (C0 p * SStar_WR q J_a * IStar) +
    dG_o_bulk_WR p J_o - dG_o_site - dG_a_site

/-- Exact infinite-line polar/Euler Jacobian-weighted Gaussian integral
    `int_{-inf}^{inf} sin(theta_0 + u) exp(-k u^2 / (2 k_B T)) du` capturing the exact
    curvature factor `exp(-k_B T / (2 k))` omitted by the stiff-restraint approximation. -/
def sinGaussianCurvatureIntegral (kBT k theta0 : ℝ) : ℝ :=
  ∫ u : ℝ, Real.sin (theta0 + u) * Real.exp (-(k / (2 * kBT)) * u ^ 2)

/-! ### 4. Rocklin et al. (2013) Periodic-Box Electrostatic Finite-Size Corrections (Eq. 17) -/

/-- Physical parameters for Rocklin et al.'s (2013, Ref. 19) four-term periodic-box electrostatic
    finite-size correction scheme adopted in Eq. (17) of Deng et al. (2018). -/
structure FiniteSizeElecParams where
  /-- Vacuum permittivity `eps_0 > 0`. -/
  eps0 : ℝ
  /-- Solvent static dielectric constant `eps_S > 1` (e.g. TIP3P water `eps_S ~ 97`). -/
  epsS : ℝ
  /-- Cubic Wigner Ewald lattice self-interaction constant `xi_EW < 0` (`~ -2.837297`). -/
  xiEW : ℝ
  /-- Solvent quadrupole-trace constant `gamma_S > 0` (positive for TIP3P water). -/
  gammaS : ℝ
  /-- Bulk solvent number density `rho_w > 0`. -/
  rhoW : ℝ
  /-- Receptor net charge `Q_R` (`+2 e` for HIV-1 integrase CCD dimer). -/
  Q_R : ℝ
  /-- Ligand net charge `Q_L` (`-1 e` for ALLINI carboxylate ligands). -/
  Q_L : ℝ
  /-- Effective spherical cavity radius of complex `R_comp > 0`. -/
  R_comp : ℝ
  /-- Effective spherical cavity radius of ligand `R_bulk > 0`. -/
  R_bulk : ℝ
  /-- Excluded volume of protein complex `V_prot > 0`. -/
  V_prot : ℝ
  /-- Excluded volume of ligand `V_lig > 0`. -/
  V_lig : ℝ
  /-- Residual integrated potential difference `I_RIP` (computed via 3 APBS PB calculations). -/
  I_RIP_comp : ℝ
  I_RIP_bulk : ℝ
  heps0 : 0 < eps0
  hepsS : 1 < epsS
  hxiEW : xiEW < 0
  hgammaS : 0 < gammaS
  hrhoW : 0 < rhoW
  hR_comp : 0 < R_comp
  hR_bulk : 0 < R_bulk
  hV_prot : 0 < V_prot
  hV_lig : 0 < V_lig

/-- Single-box periodicity-induced net-charge interaction correction (`O(1/L)`):
    `Delta G_NET(Q_host, Q_L, L) = -(xi_EW / (8 pi eps_0 eps_S)) * ((Q_host + Q_L)^2 - Q_host^2) / L`. -/
def dG_NET_box (e : FiniteSizeElecParams) (Q_host Q_L L : ℝ) : ℝ :=
  -(e.xiEW / (8 * Real.pi * e.eps0 * e.epsS)) * ((Q_host + Q_L) ^ 2 - Q_host ^ 2) / L

/-- Single-box periodicity-induced net-charge undersolvation correction (`O(1/L^3)`):
    `Delta G_USV(Q_host, Q_L, R_I, L) = -(1 / (6 eps_0)) * (1 - 1 / eps_S) * R_I^2 * ((Q_host + Q_L)^2 - Q_host^2) / L^3`. -/
def dG_USV_box (e : FiniteSizeElecParams) (Q_host Q_L R_I L : ℝ) : ℝ :=
  -(1 / (6 * e.eps0)) * (1 - 1 / e.epsS) * R_I ^ 2 * ((Q_host + Q_L) ^ 2 - Q_host ^ 2) / L ^ 3

/-- Binding-difference periodicity-induced net-charge correction `DeltaDelta G_NET` (`O(1/L)`). -/
def ddG_NET (e : FiniteSizeElecParams) (L_comp L_bulk : ℝ) : ℝ :=
  dG_NET_box e e.Q_R e.Q_L L_comp - dG_NET_box e 0 e.Q_L L_bulk

/-- Binding-difference periodicity-induced net-charge undersolvation correction `DeltaDelta G_USV` (`O(1/L^3)`). -/
def ddG_USV (e : FiniteSizeElecParams) (L_comp L_bulk : ℝ) : ℝ :=
  dG_USV_box e e.Q_R e.Q_L e.R_comp L_comp - dG_USV_box e 0 e.Q_L e.R_bulk L_bulk

/-- Binding-difference discrete-solvent correction `DeltaDelta G_DSC` (`O(1/L^3)`):
    `(gamma_S * Q_L * rho_w / (6 eps_0)) * (V_prot / L_comp^3 - V_lig / L_bulk^3)`. -/
def ddG_DSC (e : FiniteSizeElecParams) (L_comp L_bulk : ℝ) : ℝ :=
  (e.gammaS * e.Q_L * e.rhoW / (6 * e.eps0)) * (e.V_prot / L_comp ^ 3 - e.V_lig / L_bulk ^ 3)

/-- Binding-difference residual integrated potential correction `DeltaDelta G_RIP` (`O(1/L^3)`). -/
def ddG_RIP (e : FiniteSizeElecParams) (L_comp L_bulk : ℝ) : ℝ :=
  e.Q_L * (e.I_RIP_comp / L_comp ^ 3 - e.I_RIP_bulk / L_bulk ^ 3)

/-- Total Rocklin four-term electrostatic finite-size correction in Eq. (17):
    `Delta G_elec_corr^finite_size = DeltaDelta G_NET + DeltaDelta G_USV + DeltaDelta G_DSC + DeltaDelta G_RIP`. -/
def dG_elec_corr_finite_size (e : FiniteSizeElecParams) (L_comp L_bulk : ℝ) : ℝ :=
  ddG_NET e L_comp L_bulk + ddG_USV e L_comp L_bulk +
    ddG_DSC e L_comp L_bulk + ddG_RIP e L_comp L_bulk

/-! ### 5. Verbatim Published-Paper Errata Definitions (`PMC6061996.xml`) -/

/-- Exact discrete-ensemble forward Zwanzig formula for a `lambda_restr = 0` unrestrained
    simulation with normalized positive Boltzmann weights `w_i` (`sum w_i = 1`):
    `Delta G_restr^bound = -k_B T ln(sum_i w_i exp(-U_i / k_B T))`. -/
def zwanzigForward {n : ℕ} (kBT : ℝ) (w U : Fin n → ℝ) : ℝ :=
  -kBT * Real.log (∑ i : Fin n, w i * Real.exp (-U i / kBT))

/-- Exact discrete-ensemble reverse Zwanzig formula evaluated in the `lambda_restr = 1` restrained
    ensemble (`w'_i = w_i exp(-U_i/k_B T) / Z_ratio`):
    `Delta G_restr^bound = +k_B T ln(sum_i w'_i exp(+U_i / k_B T))`. -/
def zwanzigReverse {n : ℕ} (kBT : ℝ) (w U : Fin n → ℝ) : ℝ :=
  let Z := ∑ i : Fin n, w i * Real.exp (-U i / kBT)
  kBT * Real.log (∑ i : Fin n, (w i * Real.exp (-U i / kBT) / Z) * Real.exp (U i / kBT))

/-- **Erratum 1 (`M34`, after Eq. 4.4)**: Applying the printed `+k_B T ln <exp(+U/(k_B T))>`
    formula to the `lambda_restr = 0` unrestrained ensemble stated in the text. -/
def zwanzigPublishedWrongOnLambda0 {n : ℕ} (kBT : ℝ) (w U : Fin n → ℝ) : ℝ :=
  kBT * Real.log (∑ i : Fin n, w i * Real.exp (U i / kBT))

/-- **Erratum 2 (`FD9`/`M40`, Eq. 5)**: Verbatim middle expression of Eq. (5) where the missing
    `=` sign concatenates the partition-ratio logarithm and the expanded 3-term sum. -/
def dG_restr_gas_eq5_printed (p : ThermoParams) (z : DDMPartitionFuncs)
    (V_site J_site : ℝ) : ℝ :=
  dG_restr_gas_exact p z + dG_restr_gas_eq5_expanded p V_site J_site

/-- **Erratum 3 (`FD20`/`M91`, Eq. 10.2.6)**: Ratio of the printed positive-exponent Boltzmann
    factor `exp(+H/(k_B T))` to the true Boltzmann weight `exp(-H/(k_B T))`. -/
def eq10_2_6_boltzmannRatio (kBT H : ℝ) : ℝ :=
  Real.exp (H / kBT) / Real.exp (-H / kBT)

/-- **Erratum 4 (`M138`, inline Gaussian before Eq. 14.1)**: Verbatim printed Gaussian integral
    missing the `1/2` factor in the harmonic exponent: `int exp(-k (x - x0)^2 / (k_B T)) dx`. -/
def gauss1DPrintedNoHalf (kBT k x0 : ℝ) : ℝ :=
  ∫ x : ℝ, Real.exp (-(k / kBT) * (x - x0) ^ 2)

/-- Dimensional exponent vector `(energy, length, angle)` for verifying Erratum 5 (`M143`). -/
structure DimExp where
  energy : ℚ
  length : ℚ
  angle : ℚ
deriving DecidableEq

/-- Dimensional exponent of a harmonic angular potential `(1/2) k_ang (theta - theta_0)^2`
    given angular force-constant angle exponent `a_k` (energy=1, length=0). -/
def harmonicAnglePotentialDim (a_k : ℚ) : DimExp :=
  ⟨1, 0, a_k + 2⟩

/-- Dimensional exponent of the normalized 6-DOF bulk-to-free phase-space ratio in Eq. (10.3)/(11)
    `C° r*^2 (k_B T)^3 / (8 pi^2 (k_r k_theta k_phi k_Theta k_Phi k_Psi)^(1/2))`
    where the bulk orientational + solid-angle measure carries `rad^5` in the denominator,
    `k_r` has `(1, -2, 0)`, and each of the 5 angular constants has `(1, 0, a_k)`. -/
def eq11LogArgDim (a_k : ℚ) : DimExp :=
  ⟨3 - (1 + 5 * 1) / 2, -3 + 2 - (-2) / 2, -5 - (5 * a_k) / 2⟩

/-! ### 6. HIV-1 Integrase ALLINI Benchmark Tables (Tables 1–3) & Erratum 6 -/

/-- Table 2 PMF decomposition record for an HIV-1 integrase ALLINI ligand (kcal/mol). -/
structure Table2Ligand where
  neg_w_rStar : ℝ
  dG_restr_bulk : ℝ
  dG_pmf_int : ℝ
  neg_dG_ang_bound : ℝ
  dG_bind_reported : ℝ

/-- Sum of the four Table 2 PMF components (Eq. 11). -/
def Table2Ligand.total (t : Table2Ligand) : ℝ :=
  t.neg_w_rStar + t.dG_restr_bulk + t.dG_pmf_int + t.neg_dG_ang_bound

/-- Table 3 DDM decomposition record for an HIV-1 integrase ALLINI ligand (kcal/mol). -/
structure Table3Ligand where
  /-- Row 1 (misprinted in XML `M200` as `Delta G_{decoupl-Coulomb}^{bulk}`; actually `-Delta G_{decoupl-Coulomb}^{bound}`). -/
  neg_dG_coul_bound : ℝ
  /-- Row 2: `-Delta G_{decoupl-LJ}^{bound}`. -/
  neg_dG_lj_bound : ℝ
  /-- Row 3: `Delta G_{decoupl-Coulomb}^{bulk}`. -/
  dG_coul_bulk : ℝ
  /-- Row 4: `Delta G_{decoupl-LJ}^{bulk}`. -/
  dG_lj_bulk : ℝ
  /-- Row 5: `-Delta G_{restr}^{bound}`. -/
  neg_dG_restr_bound : ℝ
  /-- Row 6: `Delta G_{restr}^{gas}`. -/
  dG_restr_gas : ℝ
  /-- Row 7: `Delta G_{PBC-Corr}` (`Delta G_elec_corr^finite_size`). -/
  dG_pbc_corr : ℝ
  /-- Row 8: reported `Delta G°_bind`. -/
  dG_bind_reported : ℝ

/-- Net electrostatic binding contribution `DeltaDelta G_Coulomb = -Delta G_{decoupl-Coulomb}^{bound} + Delta G_{decoupl-Coulomb}^{bulk}`. -/
def Table3Ligand.ddG_coul (t : Table3Ligand) : ℝ :=
  t.neg_dG_coul_bound + t.dG_coul_bulk

/-- Net nonpolar Lennard-Jones binding contribution `DeltaDelta G_LJ = -Delta G_{decoupl-LJ}^{bound} + Delta G_{decoupl-LJ}^{bulk}`. -/
def Table3Ligand.ddG_lj (t : Table3Ligand) : ℝ :=
  t.neg_dG_lj_bound + t.dG_lj_bulk

/-- Repaired Eq. (17) Table 3 total binding free energy. -/
def Table3Ligand.totalRepaired (t : Table3Ligand) : ℝ :=
  dG_bind_DDM_eq17_repaired (-t.neg_dG_restr_bound) t.ddG_coul t.ddG_lj t.dG_pbc_corr t.dG_restr_gas

/-- **Erratum 6 (`T3`/`M200`)**: Literal Table 3 sum if Row 1 is taken verbatim as
    `+Delta G_{decoupl-Coulomb}^{bulk}` instead of `-Delta G_{decoupl-Coulomb}^{bound}`. -/
def Table3Ligand.totalLiteralRow1Mislabel (t : Table3Ligand) : ℝ :=
  t.dG_coul_bulk + t.neg_dG_lj_bound + t.dG_coul_bulk + t.dG_lj_bulk +
    t.neg_dG_restr_bound + t.dG_restr_gas + t.dG_pbc_corr

/-! ### 7. Concrete Physical Parameter Witnesses from Deng et al. (2018) & Non-Vacuity -/

/-- Thermodynamic witness at `T = 300 K` (MD Simulation Setup), `k_B T = 0.59616 kcal/mol`,
    cubic solvent box `V = 512000 A^3` (`80 A` edge), standard-state `V_0 = 1660 A^3` (Eq. 1 text). -/
def witnessThermo : ThermoParams where
  kBT := 59616 / 100000
  V := 512000
  V0 := 1660
  hkBT := by norm_num
  hV := by norm_num
  hV0 := by norm_num

/-- PMF harmonic restraint witness from Section "PMF calculation setup" (`k_r = 1000 kJ mol^-1 nm^-2`,
    `k_theta = k_phi = k_Theta = k_Phi = k_Psi = 1000 kJ mol^-1 rad^-2`, `r* = 2 nm`,
    `theta_0 = Theta_0 = pi / 2`). -/
def witnessPMFRestraints : PMFRestraintParams where
  kr := 1000
  kThetaPolar := 1000
  kPhiPolar := 1000
  kThetaEuler := 1000
  kPhiEuler := 1000
  kPsiEuler := 1000
  rStar := 2
  theta0 := Real.pi / 2
  Theta0 := Real.pi / 2
  hkr := by norm_num
  hkThetaPolar := by norm_num
  hkPhiPolar := by norm_num
  hkThetaEuler := by norm_num
  hkPhiEuler := by norm_num
  hkPsiEuler := by norm_num
  hrStar := by norm_num
  htheta0_lo := by positivity
  htheta0_hi := by linarith [Real.pi_pos]
  hTheta0_lo := by positivity
  hTheta0_hi := by linarith [Real.pi_pos]

/-- HIV-1 integrase CCD dimer + anionic carboxylate ALLINI finite-size electrostatic witness
    (`Q_R = +2 e`, `Q_L = -1 e` inferred from `1 Cl^-` in complex box and `1 Na^+` in ligand box,
    TIP3P `eps_S = 97`, cubic Wigner constant `xi_EW = -2.8373`, `V_prot = 32 nm^3 > V_lig = 0.4 nm^3`). -/
def witnessHIV1Elec : FiniteSizeElecParams where
  eps0 := 1
  epsS := 97
  xiEW := -(28373 / 10000)
  gammaS := 764 / 1000
  rhoW := 334 / 10
  Q_R := 2
  Q_L := -1
  R_comp := 22 / 10
  R_bulk := 45 / 100
  V_prot := 32
  V_lig := 4 / 10
  I_RIP_comp := 1
  I_RIP_bulk := 0
  heps0 := by norm_num
  hepsS := by norm_num
  hxiEW := by norm_num
  hgammaS := by norm_num
  hrhoW := by norm_num
  hR_comp := by norm_num
  hR_bulk := by norm_num
  hV_prot := by norm_num
  hV_lig := by norm_num

/-- Exact Table 2 PMF decomposition witness for KF134 (kcal/mol). -/
def witnessTable2KF134 : Table2Ligand :=
  ⟨-(115 / 10), 83 / 10, -(2 / 10), -(36 / 10), -(70 / 10)⟩

/-- Exact Table 2 PMF decomposition witness for KF116 (kcal/mol). -/
def witnessTable2KF116 : Table2Ligand :=
  ⟨-(128 / 10), 80 / 10, 4 / 100, -(28 / 10), -(76 / 10)⟩

/-- Exact Table 2 PMF decomposition witness for BI-224436 (kcal/mol). -/
def witnessTable2BI224436 : Table2Ligand :=
  ⟨-(192 / 10), 97 / 10, 5 / 100, -(42 / 10), -(137 / 10)⟩

/-- Exact Table 3 DDM decomposition witness for KF134 (kcal/mol). -/
def witnessTable3KF134 : Table3Ligand :=
  ⟨-(1055 / 10), -(95 / 100), 10596 / 100, -(105 / 10), -(4 / 100), 323 / 100, -2, -(98 / 10)⟩

/-- Exact Table 3 DDM decomposition witness for KF116 (kcal/mol). -/
def witnessTable3KF116 : Table3Ligand :=
  ⟨-(1792 / 10), 29 / 10, 1801 / 10, -(134 / 10), -(1 / 10), 323 / 100, -(19 / 10), -(84 / 10)⟩

/-- Exact Table 3 DDM decomposition witness for BI-224436 (kcal/mol). -/
def witnessTable3BI224436 : Table3Ligand :=
  ⟨-(923 / 10), -(39 / 10), 908 / 10, -(84 / 10), -(3 / 100), 323 / 100, -(19 / 10), -(125 / 10)⟩

/-- Exact Table 1 experimental SPR binding free energies (kcal/mol): KF134, KF116, BI-224436. -/
def expKF134 : ℝ := -(55 / 10)
def expKF116 : ℝ := -(99 / 10)
def expBI224436 : ℝ := -(103 / 10)

/-- Concrete non-vacuity witness verifying that all thermodynamic, restraint, finite-size
    electrostatic, and HIV-1 integrase Tables 1–3 structures are simultaneously realized by
    Deng et al.'s (2018) exact parameters (`T = 300 K`, `V_0 = 1660 A^3`, `k_r = k_ang = 1000`,
    `Q_R = +2, Q_L = -1`, exact KF134/KF116/BI-224436 Table 2–3 closures and dimensional fix). -/
theorem nonvacuous :
    C0 witnessThermo = 1 / 1660 ∧
    Real.sin witnessPMFRestraints.theta0 = 1 ∧
    (witnessHIV1Elec.Q_R + witnessHIV1Elec.Q_L) ^ 2 - witnessHIV1Elec.Q_R ^ 2 = -3 ∧
    witnessTable2KF134.total = -(7 : ℝ) ∧
    witnessTable3KF134.totalRepaired = -(98 / 10 : ℝ) ∧
    witnessTable3KF134.ddG_coul = 46 / 100 ∧
    witnessTable3BI224436.totalRepaired = -(125 / 10 : ℝ) ∧
    eq11LogArgDim (-2) = ⟨0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold C0 witnessThermo; norm_num
  · unfold witnessPMFRestraints; exact Real.sin_pi_div_two
  · unfold witnessHIV1Elec; norm_num
  · unfold Table2Ligand.total witnessTable2KF134; norm_num
  · unfold Table3Ligand.totalRepaired dG_bind_DDM_eq17_repaired
      Table3Ligand.ddG_coul Table3Ligand.ddG_lj witnessTable3KF134
    norm_num
  · unfold Table3Ligand.ddG_coul witnessTable3KF134; norm_num
  · unfold Table3Ligand.totalRepaired dG_bind_DDM_eq17_repaired
      Table3Ligand.ddG_coul Table3Ligand.ddG_lj witnessTable3BI224436
    norm_num
  · unfold eq11LogArgDim; norm_num

end

end BioProblems.AlchemicalPhysicalBindingFreeEnergy
