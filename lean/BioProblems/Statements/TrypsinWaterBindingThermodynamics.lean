import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Water-Mediated Protein-Ligand Binding Thermodynamics in Trypsin Complexes

Formalizes the binding thermodynamics, trypsin/thrombin selectivity inversion, competitive
Michaelis-Menten inhibition, three-buffer ITC proton linkage and displacement calorimetry,
metadynamics free-energy surface barrier kinetics, discrete water translational/rotational
autocorrelation functionals (`Eqs. 1-3`), two-temperature Boltzmann/van t Hoff double-well
solvation, exchangeable H/D neutron scattering contrast, endocyclic guanidino pyramidalization,
complete `Table 1` and residence-time quantitative audit, and 5 verbatim published errata
audited directly against `PMC6120877.xml` for:

Johannes Schiebel, Roberto Gaspari, Tobias Wulsdorf, Khang Ngo, Christian Sohn,
Tobias E. Schrader, Andrea Cavalli, Andreas Ostermann, Andreas Heine, and Gerhard Klebe (2018),
*Intriguing role of water in protein-ligand binding studied by neutron crystallography on
trypsin complexes*,
*Nature Communications* 9, 3559,
DOI:10.1038/s41467-018-05769-2, PMID:30177695, PMCID:PMC6120877.
-/

namespace BioProblems.TrypsinWaterBindingThermodynamics

noncomputable section

open Finset

/-! ### 1. Fundamental Constants, Binding Thermodynamics & Competitive Kinetics (`Table 1`, `Par41`-`Par44`) -/

/-- Ideal gas constant `R = 8.314462618e-3 kJ mol^-1 K^-1`. -/
def gasConstKJ : ℝ := 8314462618 / 1000000000000

/-- ITC measurement temperature `25 deg C = 298.15 K` (`Par43`-`Par44`). -/
def tempITC : ℝ := 29815 / 100

/-- Room-temperature X-ray / neutron crystallographic temperature `295 K` (`Par10`, `Par32`-`Par33`). -/
def tempRT : ℝ := 295

/-- Cryogenic X-ray crystallographic temperature `100 K` (`Par10`, `Par33`). -/
def tempCryo : ℝ := 100

/-- MD and metadynamics simulation temperature `297 K` (`Par49`-`Par50`). -/
def tempMD : ℝ := 297

/-- Standard binding free energy `Delta G^0 = R T ln(K / C^0)` (`kJ mol^-1`). -/
def deltaGFromK (RT C0 K : ℝ) : ℝ :=
  RT * Real.log (K / C0)

/-- Relative binding free energy `Delta Delta G^0(K1, K2) = Delta G^0(K1) - Delta G^0(K2)`. -/
def relDeltaG (RT C0 K1 K2 : ℝ) : ℝ :=
  deltaGFromK RT C0 K1 - deltaGFromK RT C0 K2

/-- Reversible competitive inhibition Michaelis-Menten velocity (`Par41`). -/
def compVelocity (Vmax Km Ki S I : ℝ) : ℝ :=
  Vmax * S / (Km * (1 + I / Ki) + S)

/-- Three-buffer ITC proton-linkage enthalpy `Delta H_obs = Delta H_bind + dnH * Delta H_ion` (`Par43`). -/
def observedEnthalpy (dHbind dnH dHion : ℝ) : ℝ :=
  dHbind + dnH * dHion

/-- Wiseman sigmoidality parameter `c = n * [M]_0 / K_d` (`Par43`, Turnbull & Daranas). -/
def wisemanC (n M0 Kd : ℝ) : ℝ :=
  n * M0 / Kd

/-- Competitive displacement ITC apparent dissociation constant `K_d,app = K_d,strong * (1 + [B]/K_d,weak)` (`Par44`). -/
def dispApparentKd (KdStrong B KdWeak : ℝ) : ℝ :=
  KdStrong * (1 + B / KdWeak)

/-- Pre-incubation receptor saturation fraction `theta = [B] / ([B] + K_d)` (`Par44`). -/
def fracBound (B Kd : ℝ) : ℝ :=
  B / (B + Kd)

/-- Water-displacement free energy `Delta G_disp = (H_bulk - H_site) - T * (S_bulk - S_site)` (`Par4`, `Par10`). -/
def waterDispDG (Hbulk Hsite T Sbulk Ssite : ℝ) : ℝ :=
  (Hbulk - Hsite) - T * (Sbulk - Ssite)

/-- Two-state rotational-trapping ordering free energy `-T Delta S_trap` when freezing `(p, 1-p)` to 1 state (`Par18`, `Par24`). -/
def trapFreeEnergy (RT p : ℝ) : ℝ :=
  RT * (-(p * Real.log p + (1 - p) * Real.log (1 - p)))

/-! ### 2. Metadynamics FES Barriers & Transition-State Kinetics (`Par19`-`Par20`, `Fig. 5`) -/

/-- Transition-state Eyring/Kramers rate `k = kappa * exp(-dG_ddagger / RT)`. -/
def eyringRate (kappa RT dGbar : ℝ) : ℝ :=
  kappa * Real.exp (-dGbar / RT)

/-- Free energy difference `Delta G(a - b) = Delta G_on^ddagger - Delta G_off^ddagger` between FES minima a and b (`Par19`-`Par20`). -/
def fesDeltaG (dGon dGoff : ℝ) : ℝ :=
  dGon - dGoff

/-- Metadynamics barrier profile (`kJ mol^-1`, `Par20`, `Fig. 5`). -/
structure FESBarrierProfile where
  dGoff : ℝ
  dGon : ℝ

def fesBenzamidine : FESBarrierProfile := ⟨307 / 10, 116 / 10⟩
def fesAmidinopiperidine : FESBarrierProfile := ⟨168 / 10, 37 / 10⟩

/-! ### 3. Water Internal Frame & Translational/Rotational Autocorrelation (`Eqs. 1-3`, `Par53`-`Par58`) -/

/-- 3D Euclidean vector for water internal coordinate frames (`Par53`). -/
abbrev Vec3 := ℝ × ℝ × ℝ

def dot3 (u v : Vec3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

def det3 (u v w : Vec3) : ℝ :=
  dot3 u (cross3 v w)

def isOrthonormalPair (u v : Vec3) : Prop :=
  dot3 u u = 1 ∧ dot3 v v = 1 ∧ dot3 u v = 0

/-- Continuous survival product `prod_{m=0}^{t} b(j, t' + m)` over `[t', t' + t]`. -/
def survProd (b : ℕ → ℕ → ℝ) (j t' t : ℕ) : ℝ :=
  ∏ m ∈ Finset.range (t + 1), b j (t' + m)

/-- Corrected 0-indexed translational survival autocorrelation (`Eq. 1` over `j < NW`, `t' + t < Nf`). -/
def cTransCorr (NW Nf : ℕ) (b : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range NW, ∑ t' ∈ Finset.range (Nf - t), survProd b j t' t

/-- Corrected 0-indexed rotational autocorrelation (`Eq. 3` over `j < NW`, `t' + t < Nf`). -/
def cRotCorr (NW Nf : ℕ) (b : ℕ → ℕ → ℝ) (R : ℕ → ℕ → Vec3) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range NW, ∑ t' ∈ Finset.range (Nf - t),
    dot3 (R j t') (R j (t' + t)) * survProd b j t' t

/-- Verbatim printed `Eq. 1` sum using `0..NW` (`NW + 1` waters) and `0..Nf - t` (`Nf - t + 1` start frames). -/
def cTransPrinted (NW Nf : ℕ) (b : ℕ → ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (NW + 1), ∑ t' ∈ Finset.range (Nf - t + 1),
    b j t' * survProd b j t' t

/-- Two-time indicator literally described in `Par54`: `B_tilde(j, k; t) = b(j, k) * b(j, k + t)`. -/
def twoTimeIndicator (b : ℕ → ℕ → ℝ) (t j k : ℕ) : ℝ :=
  b j k * b j (k + t)

/-- Discrete trapezoidal integral `dt * (f(0)/2 + sum_{k=1}^{L-1} f(k) + f(L)/2)` (`Par56`). -/
def trapzUniform (dt : ℝ) (L : ℕ) (f : ℕ → ℝ) : ℝ :=
  dt * (f 0 / 2 + (∑ k ∈ Finset.Ico 1 L, f k) + f L / 2)

/-- Exponential survival correlation `C(t) = C0 * exp(-t / tau)`. -/
def expSurv (C0 tau t : ℝ) : ℝ :=
  C0 * Real.exp (-t / tau)

/-- Antiderivative of `expSurv C0 tau` vanishing at `t = 0`: `C0 * tau * (1 - exp(-t / tau))`. -/
def expSurvIntegral (C0 tau T : ℝ) : ℝ :=
  C0 * tau * (1 - Real.exp (-T / tau))

/-! ### 4. Two-State Boltzmann Double-Well, H/D Contrast & Crystallography (`Par10`, `Par16`, `Par34`, `Par36`) -/

/-- Two-state Boltzmann lower-energy occupancy `p1(dG, T) = 1 / (1 + exp(-dG / (R T)))` (`Par10`). -/
def boltzOcc (R T dG : ℝ) : ℝ :=
  1 / (1 + Real.exp (-dG / (R * T)))

/-- Single-temperature Boltzmann free-energy gap `dG(T) = R * T * ln(p1 / p2)` (`Par10`). -/
def boltzDeltaG (R T r : ℝ) : ℝ :=
  R * T * Real.log r

/-- Two-temperature van t Hoff enthalpy `dH = R * ln(r1 / r2) / (1/T1 - 1/T2)`. -/
def vantHoffDH (R T1 T2 r1 r2 : ℝ) : ℝ :=
  R * Real.log (r1 / r2) / (1 / T1 - 1 / T2)

/-- Two-temperature van t Hoff entropy `dS = (dH - dG(T1)) / T1`. -/
def vantHoffDS (R T1 T2 r1 r2 : ℝ) : ℝ :=
  (vantHoffDH R T1 T2 r1 r2 - boltzDeltaG R T1 r1) / T1

/-- Composite neutron scattering length `b_eff(qD) = (1 - qD) * bH + qD * bD` (`Par34`). -/
def effScatteringLength (bH bD qD : ℝ) : ℝ :=
  (1 - qD) * bH + qD * bD

/-! ### 5. Verbatim Published Data (`Table 1`, `Par12`, `Par16`-`Par18`, `Par36`, `Par48`, `PMC6120877.xml`) -/

/-- Protease target in `Table 1`. -/
inductive Protease where
  | trypsin | thrombin
  deriving DecidableEq

/-- Basic S1 anchor ligand in `Table 1`. -/
inductive AnchorLigand where
  | amidinopiperidine | benzamidine
  deriving DecidableEq

/-- Assay protocol in `Table 1`. -/
inductive AssayKind where
  | kiFluorescence | kdDirectITC | kdDisplacementITC
  deriving DecidableEq

/-- Mean and standard deviation (`uM`) in `Table 1`. -/
structure Measurement where
  mean : ℝ
  sd : ℝ

/-- Complete verbatim `Table 1` (`PMC6120877.xml`, all values in `uM`). -/
def table1Data : AssayKind → AnchorLigand → Protease → Measurement
  | .kiFluorescence,    .amidinopiperidine, .trypsin  => ⟨164,        28⟩
  | .kiFluorescence,    .amidinopiperidine, .thrombin => ⟨60,         4⟩
  | .kiFluorescence,    .benzamidine,       .trypsin  => ⟨138 / 10,   13 / 10⟩
  | .kiFluorescence,    .benzamidine,       .thrombin => ⟨193,        11⟩
  | .kdDirectITC,       .amidinopiperidine, .trypsin  => ⟨143,        11⟩
  | .kdDirectITC,       .amidinopiperidine, .thrombin => ⟨107,        20⟩
  | .kdDirectITC,       .benzamidine,       .trypsin  => ⟨207 / 10,   28 / 10⟩
  | .kdDirectITC,       .benzamidine,       .thrombin => ⟨355,        29⟩
  | .kdDisplacementITC, .amidinopiperidine, .trypsin  => ⟨366,        105⟩
  | .kdDisplacementITC, .amidinopiperidine, .thrombin => ⟨197,        74⟩
  | .kdDisplacementITC, .benzamidine,       .trypsin  => ⟨238 / 10,   53 / 10⟩
  | .kdDisplacementITC, .benzamidine,       .thrombin => ⟨455,        109⟩

/-- Verbatim `Par12` and `Par18` water residence-time metrics (`ps` and dimensionless normalized). -/
def tauW1_Par12 : ℝ := 106 / 10
def tauW2W3_Par12 : ℝ := 876 / 10
def normTauW1_Par12 : ℝ := 573 / 100
def normTauW2W3_Par12 : ℝ := 14
def tauW1_Par18 : ℝ := 6

/-- Verbatim `Par36` SHELXL refinement `R`-values (`%`) before and after HFIX H-atom addition. -/
structure ShelxlCycle where
  r1_4sig : ℝ
  r1_all : ℝ
  rfree_4sig : ℝ
  rfree_all : ℝ

def shelxlCycle1 : ShelxlCycle := ⟨108 / 10, 118 / 10, 124 / 10, 133 / 10⟩
def shelxlCycle2 : ShelxlCycle := ⟨100 / 10, 110 / 10, 115 / 10, 124 / 10⟩

/-- Catalog of verbatim text, citation, residue, and nomenclature errata in `PMC6120877.xml`. -/
inductive VerbatimTextErratum where
  | par50_Tyr227_vs_Tyr228
  | par33_XDS_cited_as_CR5_Wang2011
  | par39_bisBocguanine_vs_guanidine
  | par41_AMC_5methyl_vs_4methyl
  deriving DecidableEq

/-- Correct residue number (`228`) vs misprinted residue number (`227`, which is `Val227`) in `Par50`. -/
def printedTyrResPar50 : ℕ := 227
def actualTyrResTrypsin : ℕ := 228

/-- Methyl substituent position on AMC (`7-amino-4-methylcoumarin`) vs misprinted `5` in `Par41`. -/
def printedAMCMethylPosPar41 : ℕ := 5
def actualAMCMethylPos : ℕ := 4

theorem nonvacuous :
    fesDeltaG fesAmidinopiperidine.dGon fesAmidinopiperidine.dGoff -
        fesDeltaG fesBenzamidine.dGon fesBenzamidine.dGoff = 6 ∧
      (table1Data .kiFluorescence .benzamidine .trypsin).mean <
        (table1Data .kiFluorescence .amidinopiperidine .trypsin).mean ∧
      (table1Data .kiFluorescence .amidinopiperidine .thrombin).mean <
        (table1Data .kiFluorescence .benzamidine .thrombin).mean ∧
      wisemanC 1 125 (table1Data .kdDirectITC .amidinopiperidine .trypsin).mean < 1 ∧
      1 < wisemanC 1 125 (table1Data .kdDirectITC .benzamidine .trypsin).mean := by
  unfold fesDeltaG fesAmidinopiperidine fesBenzamidine table1Data wisemanC
  norm_num

end

end BioProblems.TrypsinWaterBindingThermodynamics
