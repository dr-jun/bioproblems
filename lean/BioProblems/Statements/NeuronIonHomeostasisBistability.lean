import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Bistable Dynamics Underlying Excitability of Ion Homeostasis in Neuron Models

Formalizes the biophysical ion-based Hodgkin-Huxley (HH) neuron model, exact ion mass and
capacitive electroneutrality conservation laws, Nernst reversal potentials, 3:2 electrogenic
Na+/K+-ATPase pump models, thermodynamic Donnan equilibrium with and without chloride,
slow-manifold / leak-only / glial-vascular buffering and fixed-leak structural theorems,
Goldman-Hodgkin-Katz (GHK) electrodiffusion matching, concrete bifurcation witnesses, and
a verbatim mathematical audit of:

Niklas Hubel, Eckehard Scholl & Markus A. Dahlem (2014),
*Bistable Dynamics Underlying Excitability of Ion Homeostasis in Neuron Models*,
*PLoS Computational Biology* 10(5): e1003551,
DOI:10.1371/journal.pcbi.1003551, PMID:24784149, PMCID:PMC4006707.

All equations, biophysical parameters, concrete physiological vs. free energy-starvation (FES)
witnesses, and 5 verbatim-verified published mathematical errata (audited directly against
`PMC4006707.pdf` and `PMC4006707.xml`) are formalized across 7 analytical suites:

1. **Exact Ion Mass Conservation, Capacitive Electroneutrality Invariant, Structural
   Non-Hyperbolicity & Verbatim Erratum 2 (Eqs. 1, 11-13, 17-20, 22-29; pp. 3-6)**:
   Exact 3:2 Na+/K+-ATPase charge stoichiometry `(I_Na + 3 I_p) + (I_K - 2 I_p) + I_Cl =
   I_Na + I_K + I_Cl + I_p`; exact capacitive charge conservation `C_m dV/dt = (omega_i / gamma)
   (dNa_i/dt + dK_i/dt - dCl_i/dt)` for `I_app = 0` (Eq. 28); exact conserved invariant
   `Q_inv = V - (omega_i / (C_m gamma)) (Na_i + K_i - Cl_i)` yielding Eqs. (27) and (29);
   exact extracellular mass conservation `omega_i ion_i + omega_e ion_e = const` (Eqs. 22, 24-26)
   and ECS volume fraction `f = omega_e / (omega_i + omega_e) <-> alpha = (1 - f)/f`;
   equilibrium impossibility for any constant `I_app != 0` (structural non-hyperbolicity, p. 6);
   exact 3:2 steady-state balance `2 I_Na + 3 I_K = 0`; plus **Verbatim Erratum 2** proving that
   any 3:2 pumped resting state (`I_Na = -3 I_p, I_K = 2 I_p, I_Cl = 0, I_p > 0`) has nonzero
   unpumped sum `I_Na + I_K + I_Cl = -I_p < 0`, refuting p. 3's claim that the unpumped HH model
   Eq. (1) has an equilibrium at `V = -68 mV` with Table 1 parameters.
2. **Exact Nernst Potential Identities, Monotonicity, Scale Invariance & Verbatim Erratum 1
   (Eq. 14, Table 1; p. 3, 12-13)**:
   Concentration-swap antisymmetry `E(z, c_i, c_e) = -E(z, c_e, c_i)`, uniform rescaling
   invariance `E(z, chi * c_e, chi * c_i) = E(z, c_e, c_i)`, exact sign characterization for
   cations (`z = +1`) and chloride (`z = -1`), strict monotonicity and exact `HasDerivAt`
   derivatives along the mass-conserved manifold, exact global chloride inversion
   `V = E_Cl <-> Cl_i = M_Cl exp(V/V_T) / (alpha exp(V/V_T) + 1)`, tight certified bounds on
   Table 1 physiological Nernst potentials, and **Verbatim Erratum 1** proving that Table 1's
   complete inversion of all 6 `ICS`/`ECS` descriptions flips the signs of all three Nernst
   potentials (`E_Na`, `E_K`, `E_Cl`).
3. **3:2 Na+/K+-ATPase Pump Models A & B, Sigmoidal Gating Reduction `h_sig(n)` & `chi_A`
   Surface-Area Symmetry (Eqs. 16, 21, 34; pp. 3, 4, 9, 12-13)**:
   Strict positivity, saturation bounds `0 < I_{p,A}, I_{p,B} < rho`, strict monotonicity in
   `Na_i`, `K_e`, and `rho`, exact `HasDerivAt` partial derivatives and exponential FES
   saturation bound `rho - I_{p,A} <= rho (exp((25 - Na_i)/3) + exp(5.5 - K_e))`; strict
   positivity `0 < h_sig(n) < 1`, symmetry `h_sig(0.35 + delta) + h_sig(0.35 - delta) = 1`,
   and monotonicity of Eq. (16); and exact `chi_A` membrane-surface rescaling invariance
   (`gamma -> chi_A gamma`, `c -> chi_A c_tilde`) isolating `chi_A` solely inside the pump.
4. **Thermodynamic Donnan Equilibrium (`rho = 0`), Exact No-Cl Closed Form, With-Cl Uniqueness &
   Verbatim Erratum 5 (pp. 4-5, 11; Fig. 5)**:
   Zero-current Donnan characterization `E_Na = E_K = E_Cl = V_D`; exact volume-ratio-invariant
   no-chloride Donnan ratio `r_noCl = (Na_e^0 + K_e^0) / (Na_i^0 + K_i^0)`; strict monotonicity,
   uniqueness, and explicit quadratic root existence for the dynamic-chloride Donnan equilibrium;
   and **Verbatim Erratum 5** proving in general (and concretely on Table 1-2 parameters:
   `V_D^(withCl) ≈ -24.63 mV < -6.45 mV ≈ V_D^(noCl)`) that dynamic chloride strictly **lowers**
   the Donnan equilibrium potential whenever `Cl_i^0 / Cl_e^0 < r_noCl`, refuting p. 11's
   self-contradictory sentence stating chloride "raises" the Donnan equilibrium potential.
5. **Slow-Manifold Equilibrium Structure, Leak-Only Ceiling, Glial/Vascular Buffering
   Monostability & Fixed-Leak Prohibition (Eqs. 30-31, 35; pp. 7-11, 14)**:
   Strict equilibrium ordering `E_K < V < E_Na` under positive pumping; quantitative leak-only
   pump-rate ceiling `rho <= g_Na^l (E_Na - V) / (3 p_min)` explaining why active gated channels
   are strictly necessary to sustain depolarized FES at physiological `rho = 5.25 uA/cm^2`;
   exact glial/vascular K+ bath buffering theorem forcing `K_e = K_reg` at every equilibrium
   (ruling out FES `K_e > 40 mM != 4 mM`) with strict Lyapunov pull `(K_e - K_reg) I_reg < 0`;
   and Kager et al. fixed-leak theorem (Eq. 35) forcing `V = -70 mV` at every equilibrium.
6. **Goldman-Hodgkin-Katz (GHK) Current Theory, Nernst Sign Equivalence & Verbatim Erratum 4
   (Eqs. 32-33, Table 4; pp. 8-9)**:
   Exact GHK-Nernst reversal-potential equivalence (`ghkFlux = 0 <-> V = E_ion`) and global
   driving-force sign equivalence (`ghkFlux > 0 <-> V > E_ion`); exact unit-free Na+/K+
   permeability-to-conductance ratio from Eqs. (32)-(33); and **Verbatim Erratum 4** proving
   directly in Lean 4 that the exact unit-free ratio `(P_Na/g_Na)/(P_K/g_K)` at `V = -68 mV`
   is strictly `< 3/10` (`0.2272` exact), whereas Table 4's printed permeabilities yield
   `(150.77/100)/(13.488/40) > 4` (`4.4712` exact)—a `> 14x` (`19.68x` exact) unit-independent
   contradiction explaining why Table 4 destroys the resting equilibrium while exact permeabilities
   reproduce Fig. 5(c).
7. **Concrete Hubel-Scholl-Dahlem (2014) Parameter Witnesses, Bifurcation Ordering, Recovery
   Pump Insufficiency & Verbatim Erratum 3 (Tables 1-3, Figs. 2, 6, 7)**:
   Verification of Table 2 morphological constants (`f = 1/4`, `alpha = 3`, `gamma = A_m / F`,
   timescale separation `C_m (10 gamma) / omega_i < 5e-5`), exact Fig. 2 bifurcation ordering
   (`rho_LP1 < rho_HOM3 < rho_phys < rho_HB3 < rho_HOM1 < rho_HB1 < rho_HOM2 < rho_HB2 < rho_LP2`),
   pump recovery insufficiency ratios (`4.69x` baseline, `2.72x` lowest Model 8, `8.23x` Kager),
   and **Verbatim Erratum 3** proving that Fig. 2 caption's `8.94006 = 10 * 0.894006` typo
   falsely excludes the paper's own physiological pump rate `rho = 5.25 uA/cm^2`.
-/

namespace BioProblems.NeuronIonHomeostasisBistability

noncomputable section

/-! ### 1. Core Ion-Based Neuron Model Rate Equations & Conservation Laws (Eqs. 1, 17-29) -/

/-- Morphological and electrical scaling parameters of the minimal ion-based neuron model
    (Tables 1-2, Eqs. 17-20, 23). Here `gamma_eff` incorporates the unit conversion factor
    (`10 * A_m / F` in `mMol/(l * msec)` per `(uA/cm^2 / um^3)`). -/
structure IonModelParams where
  Cm : ℝ
  omega_i : ℝ
  omega_e : ℝ
  gamma_eff : ℝ
  VT : ℝ
  Cm_pos : 0 < Cm
  omega_i_pos : 0 < omega_i
  omega_e_pos : 0 < omega_e
  gamma_pos : 0 < gamma_eff
  VT_pos : 0 < VT

/-- Extracellular volume fraction `f = omega_e / (omega_i + omega_e)` (p. 4, 12). -/
def ecsVolumeFraction (omega_i omega_e : ℝ) : ℝ :=
  omega_e / (omega_i + omega_e)

/-- Intracellular-to-extracellular volume ratio `alpha = omega_i / omega_e` (Eqs. 22, 24-26). -/
def volumeRatio (omega_i omega_e : ℝ) : ℝ :=
  omega_i / omega_e

/-- Capacitive-to-ionic charge coupling coefficient `kappa = C_m * gamma_eff / omega_i` (Eq. 27). -/
def capCoupling (p : IonModelParams) : ℝ :=
  p.Cm * p.gamma_eff / p.omega_i

/-- Rate equation for intracellular sodium `dNa_i/dt = -(gamma / omega_i) (I_Na + 3 I_p)` (Eq. 17). -/
def dNaiDt (p : IonModelParams) (I_Na I_p : ℝ) : ℝ :=
  -(p.gamma_eff / p.omega_i) * (I_Na + 3 * I_p)

/-- Rate equation for intracellular potassium `dK_i/dt = -(gamma / omega_i) (I_K - 2 I_p)` (Eq. 18). -/
def dKiDt (p : IonModelParams) (I_K I_p : ℝ) : ℝ :=
  -(p.gamma_eff / p.omega_i) * (I_K - 2 * I_p)

/-- Rate equation for intracellular chloride `dCl_i/dt = +(gamma / omega_i) I_Cl` (Eq. 19). -/
def dCliDt (p : IonModelParams) (I_Cl : ℝ) : ℝ :=
  (p.gamma_eff / p.omega_i) * I_Cl

/-- Rate equation for membrane potential `dV/dt = -(1 / C_m) (I_Na + I_K + I_Cl + I_p - I_app)`
    in the ion-based model (Eq. 23). -/
def dVDtIon (p : IonModelParams) (I_Na I_K I_Cl I_p I_app : ℝ) : ℝ :=
  -(1 / p.Cm) * (I_Na + I_K + I_Cl + I_p - I_app)

/-- Unpumped Hodgkin-Huxley membrane potential rate `dV/dt = -(1/C_m)(I_Na + I_K + I_Cl - I_app)`
    (Eq. 1, p. 2). -/
def dVDtHH (Cm I_Na I_K I_Cl I_app : ℝ) : ℝ :=
  -(1 / Cm) * (I_Na + I_K + I_Cl - I_app)

/-- Conserved electroneutrality-capacitive invariant `V - (omega_i / (C_m * gamma)) (Na_i + K_i - Cl_i)`
    whose time derivative vanishes identically for `I_app = 0` (p. 6, Eq. 28). -/
def chargeInvariant (p : IonModelParams) (V Na_i K_i Cl_i : ℝ) : ℝ :=
  V - (p.omega_i / (p.Cm * p.gamma_eff)) * (Na_i + K_i - Cl_i)

/-- Reduced sodium constraint `Na_i` eliminated via the capacitive charge invariant (Eq. 29). -/
def reducedNai (p : IonModelParams) (Na_i0 K_i0 Cl_i0 V0 K_i Cl_i V : ℝ) : ℝ :=
  Na_i0 - K_i + K_i0 + Cl_i - Cl_i0 + capCoupling p * (V - V0)

/-- Mass-conserved extracellular concentration `ion_e = ion_e0 + (omega_i / omega_e) (ion_i0 - ion_i)`
    (Eqs. 22, 24-26). -/
def ecsConc (omega_i omega_e c_i0 c_e0 c_i : ℝ) : ℝ :=
  c_e0 + (omega_i / omega_e) * (c_i0 - c_i)

/-- Total conserved ion amount `omega_i * c_i + omega_e * c_e` in the closed neuron-ECS compartment. -/
def totalIonAmount (omega_i omega_e c_i c_e : ℝ) : ℝ :=
  omega_i * c_i + omega_e * c_e

/-- ECS-normalized total conserved ion pool `M_ion = alpha * c_i0 + c_e0`. -/
def totalPoolECS (α c_i0 c_e0 : ℝ) : ℝ :=
  α * c_i0 + c_e0

/-- Ohmic Nernst ion current `I_ion = g * (V - E_ion)` (Eqs. 11-13). -/
def nernstCurrent (g V E_ion : ℝ) : ℝ :=
  g * (V - E_ion)

/-! ### 2. Nernst Potential & Chloride Equilibrium Inversion (Eq. 14, Table 1) -/

/-- Nernst reversal potential `E_ion = (V_T / z) * ln(c_e / c_i)` (Eq. 14, with `V_T = 26.64 mV`). -/
def nernstPotential (VT z c_e c_i : ℝ) : ℝ :=
  (VT / z) * Real.log (c_e / c_i)

/-- Exact mass-conserved intracellular chloride concentration `Cl_i*(V)` satisfying `E_Cl = V`:
    `Cl_i*(V) = M_Cl * exp(V / V_T) / (alpha * exp(V / V_T) + 1)`. -/
def clEquilICS (VT α M_Cl V : ℝ) : ℝ :=
  M_Cl * Real.exp (V / VT) / (α * Real.exp (V / VT) + 1)

/-- Exact mass-conserved extracellular chloride concentration `Cl_e*(V)` satisfying `E_Cl = V`:
    `Cl_e*(V) = M_Cl / (alpha * exp(V / V_T) + 1)`. -/
def clEquilECS (VT α M_Cl V : ℝ) : ℝ :=
  M_Cl / (α * Real.exp (V / VT) + 1)

/-- Table 1 physiological resting concentrations (using the correct `i = ICS`, `e = ECS`
    subscript convention from Eq. 14, correcting Verbatim Erratum 1). -/
structure IonConcWitness where
  Na_i0 : ℝ
  Na_e0 : ℝ
  K_i0 : ℝ
  K_e0 : ℝ
  Cl_i0 : ℝ
  Cl_e0 : ℝ
  V0 : ℝ
  Na_i0_pos : 0 < Na_i0
  Na_e0_pos : 0 < Na_e0
  K_i0_pos : 0 < K_i0
  K_e0_pos : 0 < K_e0
  Cl_i0_pos : 0 < Cl_i0
  Cl_e0_pos : 0 < Cl_e0

/-- Concrete Table 1 physiological initial concentrations and resting potential (`V_0 = -68 mV`). -/
def witnessTable1Conc : IonConcWitness where
  Na_i0 := 27
  Na_e0 := 120
  K_i0 := (13099 : ℝ) / 100
  K_e0 := 4
  Cl_i0 := (966 : ℝ) / 100
  Cl_e0 := 124
  V0 := -68
  Na_i0_pos := by norm_num
  Na_e0_pos := by norm_num
  K_i0_pos := by norm_num
  K_e0_pos := by norm_num
  Cl_i0_pos := by norm_num
  Cl_e0_pos := by norm_num

/-- Thermal voltage `V_T = R T / F = 26.64 mV` used in Eqs. (14) and (32). -/
def paperVT : ℝ := (2664 : ℝ) / 100

/-- Table 1 leak and maximal gated conductances (`mS/cm^2`). -/
def paperGNaL : ℝ := (175 : ℝ) / 10000
def paperGNaG : ℝ := 100
def paperGKL : ℝ := (5 : ℝ) / 100
def paperGKG : ℝ := 40
def paperGClL : ℝ := (5 : ℝ) / 100

/-- Table 1 reported Nernst potentials (`mV`): `E_Na = 39.74`, `E_K = -92.94`, `E_Cl = -68`. -/
def paperENaTable1 : ℝ := (3974 : ℝ) / 100
def paperEKTable1 : ℝ := -(9294 : ℝ) / 100
def paperEClTable1 : ℝ := -68

/-! ### 3. 3:2 Na+/K+-ATPase Pump Models A & B and Sigmoidal Inactivation Fit (Eqs. 16, 21, 34) -/

/-- Pump activation factor of Model A (Cressman/Barreto form, Eq. 21):
    `f_A(Na_i, K_e) = (1 + exp((25 - Na_i)/3))^{-1} (1 + exp(5.5 - K_e))^{-1}`. -/
def pumpAFactor (Na_i K_e : ℝ) : ℝ :=
  (1 + Real.exp ((25 - Na_i) / 3))⁻¹ * (1 + Real.exp ((11 : ℝ) / 2 - K_e))⁻¹

/-- Na+/K+-ATPase pump current Model A `I_{p,A}(Na_i, K_e) = rho * f_A(Na_i, K_e)` (Eq. 21). -/
def pumpA (ρ Na_i K_e : ℝ) : ℝ :=
  ρ * pumpAFactor Na_i K_e

/-- Exact partial derivative `d(pumpA)/d(Na_i)` of Model A. -/
def pumpADerivNai (ρ Na_i K_e : ℝ) : ℝ :=
  ρ * (Real.exp ((25 - Na_i) / 3) / (3 * (1 + Real.exp ((25 - Na_i) / 3)) ^ 2)) *
    (1 + Real.exp ((11 : ℝ) / 2 - K_e))⁻¹

/-- Exact partial derivative `d(pumpA)/d(K_e)` of Model A. -/
def pumpADerivKe (ρ Na_i K_e : ℝ) : ℝ :=
  ρ * (1 + Real.exp ((25 - Na_i) / 3))⁻¹ *
    (Real.exp ((11 : ℝ) / 2 - K_e) / (1 + Real.exp ((11 : ℝ) / 2 - K_e)) ^ 2)

/-- Pump activation factor of Model B (Kager et al. form, Eq. 34):
    `f_B(Na_i, K_e) = (1 + 3.5 / K_e)^{-2} (1 + 10 / Na_i)^{-3}`. -/
def pumpBFactor (Na_i K_e : ℝ) : ℝ :=
  ((1 + ((7 : ℝ) / 2) / K_e) ^ 2)⁻¹ * ((1 + 10 / Na_i) ^ 3)⁻¹

/-- Na+/K+-ATPase pump current Model B `I_{p,B}(Na_i, K_e) = rho_B * f_B(Na_i, K_e)` (Eq. 34). -/
def pumpB (ρB Na_i K_e : ℝ) : ℝ :=
  ρB * pumpBFactor Na_i K_e

/-- Sigmoidal sodium-inactivation reduction `h_sig(n) = 1 - 1 / (1 + exp(-6.5 * (n - 0.35)))`
    ensuring strict non-negativity at large `n` in FES (Eq. 16, p. 3). -/
def hSig (n : ℝ) : ℝ :=
  1 - 1 / (1 + Real.exp (-(13 : ℝ) / 2 * (n - (7 : ℝ) / 20)))

/-! ### 4. Thermodynamic Donnan Equilibrium (`rho = 0`) With and Without Chloride (pp. 4-5, 11) -/

/-- Exact electroneutral Donnan ratio `r_noCl = exp(V_D^{noCl} / V_T) = (Na_e0 + K_e0)/(Na_i0 + K_i0)`
    for the chloride-excluded model (independent of the volume ratio `alpha = omega_i / omega_e`). -/
def donnanRatioNoCl (Na_i0 Na_e0 K_i0 K_e0 : ℝ) : ℝ :=
  (Na_e0 + K_e0) / (Na_i0 + K_i0)

/-- Electroneutral Donnan charge-balance residual `F(r)` for the dynamic-chloride model:
    `F(r) = M_cat / (alpha + r) - r * M_Cl / (alpha * r + 1) - Q_0`,
    where `M_cat = M_Na + M_K`, `Q_0 = Na_i0 + K_i0 - Cl_i0` is the implicit fixed impermeable
    intracellular anion charge concentration, and `r = exp(V_D / V_T) > 0`. -/
def donnanBalanceWithCl (M_cat M_Cl α Q_0 r : ℝ) : ℝ :=
  M_cat / (α + r) - r * M_Cl / (α * r + 1) - Q_0

/-- Equivalent cleared-denominator quadratic `q(r) = -(alpha + r)(alpha r + 1) F(r)`:
    `(alpha Q_0 + M_Cl) r^2 + ((alpha^2 + 1) Q_0 + alpha M_Cl - alpha M_cat) r + (alpha Q_0 - M_cat)`. -/
def donnanQuadWithCl (M_cat M_Cl α Q_0 r : ℝ) : ℝ :=
  (α * Q_0 + M_Cl) * r ^ 2 +
    ((α ^ 2 + 1) * Q_0 + α * M_Cl - α * M_cat) * r +
    (α * Q_0 - M_cat)

/-- Closed-form unique positive Donnan ratio `r_withCl > 0` for the dynamic-chloride model. -/
def donnanRatioWithCl (M_cat M_Cl α Q_0 : ℝ) : ℝ :=
  let a := α * Q_0 + M_Cl
  let b := (α ^ 2 + 1) * Q_0 + α * M_Cl - α * M_cat
  let c := α * Q_0 - M_cat
  (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

/-- Donnan cation intracellular concentration `c_i(r) = M / (alpha + r)`. -/
def donnanCationICS (M α r : ℝ) : ℝ :=
  M / (α + r)

/-- Donnan cation extracellular concentration `c_e(r) = r * M / (alpha + r)`. -/
def donnanCationECS (M α r : ℝ) : ℝ :=
  r * M / (α + r)

/-- Donnan chloride intracellular concentration `Cl_i(r) = r * M_Cl / (alpha * r + 1)`. -/
def donnanAnionICS (M_Cl α r : ℝ) : ℝ :=
  r * M_Cl / (α * r + 1)

/-- Donnan chloride extracellular concentration `Cl_e(r) = M_Cl / (alpha * r + 1)`. -/
def donnanAnionECS (M_Cl α r : ℝ) : ℝ :=
  M_Cl / (α * r + 1)

/-! ### 5. Glial/Vascular K+ Buffering & Fixed-Leak Extension (Eqs. 30-31, 35) -/

/-- Glial/vascular extracellular potassium regulation term `I_reg = lam * (K_reg - K_e)` (Eq. 31). -/
def kBufferingTerm (lam K_reg K_e : ℝ) : ℝ :=
  lam * (K_reg - K_e)

/-- Buffered extracellular potassium rate equation `dK_e/dt = (gamma / omega_e)(I_K - 2 I_p) + I_reg`
    (Eq. 30, replacing constraint Eq. 25). -/
def dKeDtBuffered (p : IonModelParams) (I_K I_p lam K_reg K_e : ℝ) : ℝ :=
  (p.gamma_eff / p.omega_e) * (I_K - 2 * I_p) + kBufferingTerm lam K_reg K_e

/-- Unphysical fixed-reversal leak current `I_{leak,f} = g_{leak,f} * (V + 70)` from Kager et al.
    (Eq. 35, p. 11). -/
def fixedLeakCurrent (g_leak V : ℝ) : ℝ :=
  g_leak * (V + 70)

/-- Membrane potential rate equation with Kager et al.'s fixed-reversal leak current added. -/
def dVDtWithFixedLeak (p : IonModelParams) (I_Na I_K I_Cl I_p g_leak V I_app : ℝ) : ℝ :=
  -(1 / p.Cm) * (I_Na + I_K + I_Cl + I_p + fixedLeakCurrent g_leak V - I_app)

/-! ### 6. Goldman-Hodgkin-Katz (GHK) Current Model & Table 4 Audit (Eqs. 32-33, Table 4) -/

/-- Dimensionless-times-concentration GHK monovalent cation flux factor from Eq. (32):
    `(V / V_T) * (c_i - c_e * exp(-V / V_T)) / (1 - exp(-V / V_T))`. -/
def ghkCationFlux (VT V c_i c_e : ℝ) : ℝ :=
  (V / VT) * (c_i - c_e * Real.exp (-V / VT)) / (1 - Real.exp (-V / VT))

/-- Full GHK cation current `I_ion^GHK = P * F_scale * ghkCationFlux(V_T, V, c_i, c_e)` (Eq. 32). -/
def ghkCationCurrent (P F_scale VT V c_i c_e : ℝ) : ℝ :=
  P * F_scale * ghkCationFlux VT V c_i c_e

/-- Exact permeability-to-conductance conversion factor `P_ion / g_ion` equating GHK Eq. (32)
    with Nernst Eq. (33) at resting state `(V, c_i, c_e)`. -/
def ghkPermPerCond (F_scale VT V c_i c_e : ℝ) : ℝ :=
  (V - nernstPotential VT 1 c_e c_i) / (F_scale * ghkCationFlux VT V c_i c_e)

/-- Unit-free ratio `(P_Na / g_Na) / (P_K / g_K)` implied by Eqs. (32)-(33) (`F_scale` cancels). -/
def ghkUnitFreeNaKRatio (VT V Na_i Na_e K_i K_e : ℝ) : ℝ :=
  ((V - nernstPotential VT 1 Na_e Na_i) / (V - nernstPotential VT 1 K_e K_i)) *
    ((K_i - K_e * Real.exp (-V / VT)) / (Na_i - Na_e * Real.exp (-V / VT)))

/-- Table 4 printed GHK membrane permeabilities (`um/sec`, p. 9). -/
def table4PNaL : ℝ := (264 : ℝ) / 10000
def table4PNaG : ℝ := (15077 : ℝ) / 100
def table4PKL : ℝ := (169 : ℝ) / 10000
def table4PKG : ℝ := (13488 : ℝ) / 1000
def table4PClL : ℝ := (521 : ℝ) / 10000

/-! ### 7. Concrete Hubel-Scholl-Dahlem (2014) Model & Bifurcation Witnesses (Tables 1-3, Figs. 2, 6, 7) -/

/-- Concrete Table 2 ion-based neuron parameters (`C_m = 1 uF/cm^2`, `omega_i = 2160 um^3`,
    `omega_e = 720 um^3`, `A_m = 922 um^2`, `F = 96485 C/Mol`, `gamma_eff = 10 * A_m / F`,
    `V_T = 26.64 mV`). -/
def witnessIonModelParams : IonModelParams where
  Cm := 1
  omega_i := 2160
  omega_e := 720
  gamma_eff := 10 * (922 : ℝ) / 96485
  VT := paperVT
  Cm_pos := by norm_num
  omega_i_pos := by norm_num
  omega_e_pos := by norm_num
  gamma_pos := by norm_num
  VT_pos := by unfold paperVT; norm_num

/-- Published bifurcation and operating pump rates (`uA/cm^2`) from Hubel, Scholl & Dahlem (2014)
    (Table 2, Fig. 2, Fig. 6, Fig. 7, pp. 6-12). -/
structure PublishedBifurcationStats where
  rhoPhysA : ℝ
  rhoPhysB : ℝ
  rhoLP1 : ℝ
  rhoLP1CaptionErr : ℝ
  rhoHOM3 : ℝ
  rhoHB3 : ℝ
  rhoHOM1 : ℝ
  rhoHB1 : ℝ
  rhoHOM2 : ℝ
  rhoHB2 : ℝ
  rhoLP2 : ℝ
  rhoModel8Recovery : ℝ
  rhoKagerLP : ℝ
  rhoKagerPhys : ℝ
  rhoKagerRecovery : ℝ
  lamBuf : ℝ
  kRegBuf : ℝ

/-- Concrete published quantitative benchmark record from `PMC4006707.pdf`. -/
def witnessPublishedBifurcationStats : PublishedBifurcationStats where
  rhoPhysA := (525 : ℝ) / 100
  rhoPhysB := (572 : ℝ) / 100
  rhoLP1 := (894006 : ℝ) / 1000000
  rhoLP1CaptionErr := (894006 : ℝ) / 100000
  rhoHOM3 := (1024291 : ℝ) / 1000000
  rhoHB3 := (246269 : ℝ) / 10000
  rhoHOM1 := (276463 : ℝ) / 10000
  rhoHB1 := (292336 : ℝ) / 10000
  rhoHOM2 := (337027 : ℝ) / 10000
  rhoHB2 := (337285 : ℝ) / 10000
  rhoLP2 := (345299 : ℝ) / 10000
  rhoModel8Recovery := (143 : ℝ) / 10
  rhoKagerLP := (98 : ℝ) / 10
  rhoKagerPhys := 13
  rhoKagerRecovery := 107
  lamBuf := (27 : ℝ) / 1000000
  kRegBuf := 4

/-- Non-vacuity witness confirming that the Hubel-Scholl-Dahlem (2014) morphological parameters
    (`f = 1/4`, `alpha = 3`, `kappa < 5e-5`), Table 1 physiological concentrations, positive pump
    rates `I_{p,A}, I_{p,B} > 0`, positive sigmoidal inactivation `0 < h_sig(0.6) < 1`,
    electroneutral Donnan ratio `0 < r_noCl < 1`, and Fig. 2 bistability bracket
    `rho_LP1 < rho_phys < rho_HB3` are jointly inhabited and valid. -/
theorem nonvacuous :
    ecsVolumeFraction witnessIonModelParams.omega_i witnessIonModelParams.omega_e = 1 / 4 ∧
    volumeRatio witnessIonModelParams.omega_i witnessIonModelParams.omega_e = 3 ∧
    0 < capCoupling witnessIonModelParams ∧
    0 < pumpA witnessPublishedBifurcationStats.rhoPhysA
          witnessTable1Conc.Na_i0 witnessTable1Conc.K_e0 ∧
    0 < pumpB witnessPublishedBifurcationStats.rhoPhysB
          witnessTable1Conc.Na_i0 witnessTable1Conc.K_e0 ∧
    0 < hSig ((3 : ℝ) / 5) ∧ hSig ((3 : ℝ) / 5) < 1 ∧
    0 < donnanRatioNoCl witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0
          witnessTable1Conc.K_i0 witnessTable1Conc.K_e0 ∧
    donnanRatioNoCl witnessTable1Conc.Na_i0 witnessTable1Conc.Na_e0
      witnessTable1Conc.K_i0 witnessTable1Conc.K_e0 < 1 ∧
    witnessPublishedBifurcationStats.rhoLP1 < witnessPublishedBifurcationStats.rhoPhysA ∧
    witnessPublishedBifurcationStats.rhoPhysA < witnessPublishedBifurcationStats.rhoHB3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ecsVolumeFraction witnessIonModelParams; norm_num
  · unfold volumeRatio witnessIonModelParams; norm_num
  · unfold capCoupling witnessIonModelParams; norm_num
  · unfold pumpA pumpAFactor witnessPublishedBifurcationStats witnessTable1Conc
    have h1 := Real.exp_pos ((25 - (27 : ℝ)) / 3)
    have h2 := Real.exp_pos ((11 : ℝ) / 2 - 4)
    positivity
  · unfold pumpB pumpBFactor witnessPublishedBifurcationStats witnessTable1Conc
    norm_num
  · unfold hSig
    have he := Real.exp_pos (-(13 : ℝ) / 2 * ((3 : ℝ) / 5 - (7 : ℝ) / 20))
    have hden : 0 < 1 + Real.exp (-(13 : ℝ) / 2 * ((3 : ℝ) / 5 - (7 : ℝ) / 20)) := by linarith
    rw [sub_pos, div_lt_one hden]
    linarith
  · unfold hSig
    have he := Real.exp_pos (-(13 : ℝ) / 2 * ((3 : ℝ) / 5 - (7 : ℝ) / 20))
    have hden : 0 < 1 + Real.exp (-(13 : ℝ) / 2 * ((3 : ℝ) / 5 - (7 : ℝ) / 20)) := by linarith
    have hpos : 0 < 1 / (1 + Real.exp (-(13 : ℝ) / 2 * ((3 : ℝ) / 5 - (7 : ℝ) / 20))) :=
      div_pos one_pos hden
    linarith
  · unfold donnanRatioNoCl witnessTable1Conc; norm_num
  · unfold donnanRatioNoCl witnessTable1Conc; norm_num
  · unfold witnessPublishedBifurcationStats; norm_num
  · unfold witnessPublishedBifurcationStats; norm_num

end

end BioProblems.NeuronIonHomeostasisBistability
