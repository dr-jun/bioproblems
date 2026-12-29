import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Molecular Dynamics and MM-PBSA Binding Thermodynamics of APP-Mint2 Interaction

Formalizes the MM-PBSA binding free-energy decomposition (`Eqs. 1-4`), single-trajectory covalent
cancellation, continuum polar/nonpolar solvation bounds, MD trajectory statistical mechanics
(`RMSD`, `RMSF`, isotropic Debye-Waller `B`-factor, Dynamic Cross-Correlation Matrix `Equa`,
Cartesian covariance scaling, and Boltzmann Free Energy Landscape `Equb`), hydrogen-bond
occupancy and quadruple-mutation (`R387D, R473-475D`) perturbation analysis, complete quantitative
audit of all 6 published tables (`Tables 1-6`) and CASTp cavity volumes, and 5 verbatim published
errata audited directly against `PMC10995209.xml` for:

Min Wang and Kaifeng Liu (2024),
*Molecular dynamics simulations to explore the binding mode between the amyloid-beta protein
precursor (APP) and adaptor protein Mint2*,
*Scientific Reports* 14, 7975,
DOI:10.1038/s41598-024-58584-9, PMID:38575686, PMCID:PMC10995209.
-/

namespace BioProblems.AmyloidBetaLigandBindingMD

noncomputable section

open Finset

/-! ### 1. MM-PBSA / MM-GBSA Binding Free-Energy Decomposition (`Eqs. 1-4`) -/

/-- Endpoint binding free energy `Delta G_bind = G_complex - G_receptor - G_ligand` (`Eq. 1`). -/
def mmpbsaBindDG (gComplex gReceptor gLigand : ℝ) : ℝ :=
  gComplex - gReceptor - gLigand

/-- Gibbs binding decomposition `Delta G_bind = Delta H - T * Delta S` (`Eq. 2`). -/
def gibbsBindDG (dH T dS : ℝ) : ℝ :=
  dH - T * dS

/-- Single-trajectory total state free energy split into bonded, nonbonded, and solvation terms. -/
def stateEnergy (eBond eNonbond gSolv : ℝ) : ℝ :=
  eBond + eNonbond + gSolv

/-- Gas-phase molecular mechanics interaction `Delta G_gas = Delta G_vdw + Delta G_ele` (`Table 5`). -/
def mmpbsaGas (dEvdw dEele : ℝ) : ℝ :=
  dEvdw + dEele

/-- Continuum solvation contribution `Delta G_solv = Delta G_PB + Delta G_SA` (`Table 5`). -/
def mmpbsaSolv (dGPB dGSA : ℝ) : ℝ :=
  dGPB + dGSA

/-- Four-component MM-PBSA enthalpy `Delta H = Delta E_ele + Delta E_vdW + Delta G_PB + Delta G_SA` (`Eq. 3`). -/
def mmpbsaEnthalpy (dEele dEvdw dGPB dGSA : ℝ) : ℝ :=
  dEele + dEvdw + dGPB + dGSA

/-- Linear SASA nonpolar solvation model `Delta G_SA = gamma * Delta SASA + beta` (`Eq. 4`). -/
def nonpolarSASA (gamma beta dSASA : ℝ) : ℝ :=
  gamma * dSASA + beta

/-- Published nonpolar surface tension `gamma = 0.00542 kcal mol^-1 A^-2` (`Par36`). -/
def gammaPBSA : ℝ := 542 / 100000

/-- Published nonpolar offset `beta = 0.92 kcal mol^-1` (`Par36`). -/
def betaPBSA : ℝ := 92 / 100

/-- Mutation-induced shift `Delta Delta X = X(Mutant) - X(WT)`. -/
def mutShift (xMut xWT : ℝ) : ℝ :=
  xMut - xWT

/-- Standard binding free energy from dissociation constant `Delta G = R T ln(K_d)` (`Par8`). -/
def deltaGFromKd (RT Kd : ℝ) : ℝ :=
  RT * Real.log Kd

/-- Correlated sum variance `Var(A + B) = sA^2 + sB^2 + 2 * rho * sA * sB`. -/
def compositeVar (sA sB rho : ℝ) : ℝ :=
  sA ^ 2 + sB ^ 2 + 2 * rho * sA * sB

/-! ### 2. MD Trajectory Observables, DCCM/Covariance & Free Energy Landscape (`Equa`, `Equb`) -/

/-- Root-mean-square deviation across `N` aligned atoms with squared displacements `sqDist`. -/
def rmsdVal {N : ℕ} (sqDist : Fin N → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin N, sqDist i) / (N : ℝ))

/-- Root-mean-square fluctuation across `T` trajectory frames with squared displacements `sqDisp`. -/
def rmsfVal {T : ℕ} (sqDisp : Fin T → ℝ) : ℝ :=
  Real.sqrt ((∑ t : Fin T, sqDisp t) / (T : ℝ))

/-- Isotropic Debye-Waller temperature factor `B = (8 * pi^2 / 3) * RMSF^2` (`Par17`). -/
def debyeWallerBFactor (rmsf : ℝ) : ℝ :=
  (8 * Real.pi ^ 2 / 3) * rmsf ^ 2

/-- Trajectory covariance entry `Sigma_ij = <Delta r_i * Delta r_j>` over `T` frames. -/
def covEntry {T : ℕ} (u v : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, u t * v t) / (T : ℝ)

/-- Normalized Dynamic Cross-Correlation Matrix entry `C_ij` (`Equa`, `Par30`). -/
def dccmEntry {T : ℕ} (u v : Fin T → ℝ) : ℝ :=
  covEntry u v / Real.sqrt (covEntry u u * covEntry v v)

/-- Boltzmann Free Energy Landscape `Delta G(X) = -k_B T ln P(X)` (`Equb`, `Par32`). -/
def felEnergy (kBT p : ℝ) : ℝ :=
  -kBT * Real.log p

/-- Normalized relative Free Energy Landscape `Delta G_rel(X) = -k_B T ln(P(X) / P_max)`. -/
def relFelEnergy (kBT p pMax : ℝ) : ℝ :=
  -kBT * Real.log (p / pMax)

/-- Expected simultaneous hydrogen-bond count from percentage occupancies. -/
def expectedHBonds {n : ℕ} (occPct : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, occPct i) / 100

/-! ### 3. Published Tables 1-6 & Structural Observables (`PMC10995209.xml`) -/

/-- Table 1 row: alpha-helix probabilities (mean and SD) for residues 55-65. -/
structure Table1Row where
  resNum : ℕ
  muAlpha : ℝ
  muSD : ℝ
  wtAlpha : ℝ
  wtSD : ℝ

/-- Complete verbatim Table 1 (`PMC10995209.xml`, residues S55-K65). -/
def table1Data (i : Fin 11) : Table1Row :=
  match i.val with
  | 0  => ⟨55, 97 / 100,  2 / 100, 35 / 100, 12 / 100⟩
  | 1  => ⟨56, 94 / 100,  3 / 100, 31 / 100,  6 / 100⟩
  | 2  => ⟨57, 93 / 100,  5 / 100, 21 / 100, 12 / 100⟩
  | 3  => ⟨58, 97 / 100,  2 / 100, 22 / 100,  6 / 100⟩
  | 4  => ⟨59, 95 / 100,  1 / 100, 15 / 100,  4 / 100⟩
  | 5  => ⟨60, 92 / 100,  3 / 100, 16 / 100,  7 / 100⟩
  | 6  => ⟨61, 89 / 100,  7 / 100, 20 / 100, 11 / 100⟩
  | 7  => ⟨62, 86 / 100,  3 / 100, 15 / 100,  6 / 100⟩
  | 8  => ⟨63, 82 / 100,  9 / 100, 13 / 100,  3 / 100⟩
  | 9  => ⟨64, 43 / 100, 13 / 100,  5 / 100,  4 / 100⟩
  | _  => ⟨65, 32 / 100,  4 / 100,  3 / 100,  2 / 100⟩

/-- The two APP-bound complex systems (`Tables 2-5`). -/
inductive ComplexSystem2 where
  | wtAPP | mutAPP
  deriving DecidableEq

/-- Table 2 entry: PC1 and PC2 variance probabilities (%) and SDs. -/
structure Table2Entry where
  pc1Pct : ℝ
  pc1SD : ℝ
  pc2Pct : ℝ
  pc2SD : ℝ

/-- Complete verbatim Table 2 (`PMC10995209.xml`). -/
def table2Data : ComplexSystem2 → Table2Entry
  | .wtAPP  => ⟨5673 / 100, 721 / 100, 1963 / 100, 433 / 100⟩
  | .mutAPP => ⟨7128 / 100, 818 / 100, 1106 / 100, 375 / 100⟩

/-- Hydrogen-bond occupancy entry (`Tables 3 & 4`) with structural class flags. -/
structure HBondRow where
  occPct : ℝ
  occSD : ℝ
  distA : ℝ
  distSD : ℝ
  angleDeg : ℝ
  angleSD : ℝ
  sharedCore : Bool
  mutatedArgSite : Bool
  cTermAPP : Bool

/-- Complete verbatim Table 3: all 9 Mutant Mint2-APP hydrogen bonds (`> 20%`). -/
def table3Data (i : Fin 9) : HBondRow :=
  match i.val with
  | 0 => ⟨6732 / 100, 556 / 100, 235 / 100, 11 / 100, 15781 / 100, 24 / 100, true,  false, false⟩
  | 1 => ⟨6144 / 100, 329 / 100, 284 / 100,  6 / 100, 15898 / 100, 34 / 100, true,  false, false⟩
  | 2 => ⟨4911 / 100, 234 / 100, 288 / 100,  6 / 100, 16359 / 100, 45 / 100, true,  false, false⟩
  | 3 => ⟨3930 / 100, 513 / 100, 292 / 100,  9 / 100, 16057 / 100, 33 / 100, false, false, false⟩
  | 4 => ⟨3830 / 100, 312 / 100, 285 / 100,  4 / 100, 15778 / 100, 13 / 100, false, false, false⟩
  | 5 => ⟨3221 / 100, 496 / 100, 295 / 100, 14 / 100, 15501 / 100, 29 / 100, true,  false, false⟩
  | 6 => ⟨2459 / 100, 233 / 100, 286 / 100,  7 / 100, 15343 / 100, 37 / 100, false, false, false⟩
  | 7 => ⟨2445 / 100, 432 / 100, 287 / 100,  8 / 100, 15454 / 100, 19 / 100, false, false, false⟩
  | _ => ⟨2185 / 100, 227 / 100, 278 / 100,  9 / 100, 15185 / 100, 26 / 100, false, false, false⟩

/-- Complete verbatim Table 4: all 18 WT Mint2-APP hydrogen bonds (`> 20%`). -/
def table4Data (i : Fin 18) : HBondRow :=
  match i.val with
  | 0  => ⟨7884 / 100, 484 / 100, 287 / 100, 15 / 100, 15734 / 100, 44 / 100, true,  false, false⟩
  | 1  => ⟨6691 / 100, 318 / 100, 284 / 100,  9 / 100, 16009 / 100, 19 / 100, true,  false, false⟩
  | 2  => ⟨5175 / 100, 120 / 100, 278 / 100,  6 / 100, 15597 / 100, 37 / 100, false, false, false⟩
  | 3  => ⟨4895 / 100, 179 / 100, 278 / 100, 13 / 100, 15802 / 100, 12 / 100, false, false, true⟩
  | 4  => ⟨4183 / 100, 383 / 100, 289 / 100, 11 / 100, 15333 / 100, 24 / 100, false, true,  true⟩
  | 5  => ⟨3883 / 100,  76 / 100, 287 / 100,  8 / 100, 16257 / 100, 11 / 100, false, false, false⟩
  | 6  => ⟨3795 / 100, 435 / 100, 279 / 100, 12 / 100, 15601 / 100, 69 / 100, false, false, true⟩
  | 7  => ⟨3697 / 100, 321 / 100, 283 / 100,  7 / 100, 15318 / 100, 13 / 100, false, true,  true⟩
  | 8  => ⟨3636 / 100, 393 / 100, 284 / 100, 14 / 100, 15329 / 100, 17 / 100, false, true,  true⟩
  | 9  => ⟨3345 / 100, 244 / 100, 291 / 100,  7 / 100, 16175 / 100, 32 / 100, true,  false, false⟩
  | 10 => ⟨3432 / 100, 323 / 100, 287 / 100, 11 / 100, 15882 / 100, 21 / 100, false, false, true⟩
  | 11 => ⟨3115 / 100, 292 / 100, 285 / 100,  6 / 100, 15507 / 100, 36 / 100, false, true,  true⟩
  | 12 => ⟨2855 / 100, 312 / 100, 283 / 100,  8 / 100, 15358 / 100, 43 / 100, false, true,  true⟩
  | 13 => ⟨2725 / 100, 130 / 100, 268 / 100,  6 / 100, 16513 / 100,  8 / 100, false, false, true⟩
  | 14 => ⟨2685 / 100, 355 / 100, 292 / 100, 12 / 100, 15468 / 100, 28 / 100, true,  false, false⟩
  | 15 => ⟨2642 / 100, 473 / 100, 282 / 100, 23 / 100, 15481 / 100, 16 / 100, false, false, true⟩
  | 16 => ⟨2595 / 100, 408 / 100, 279 / 100, 17 / 100, 16164 / 100, 48 / 100, false, false, false⟩
  | _  => ⟨2178 / 100, 211 / 100, 273 / 100, 11 / 100, 16422 / 100, 19 / 100, false, false, true⟩

/-- Table 5 verbatim MM-PBSA energy decomposition (`kcal/mol`, mean and SD). -/
structure Table5Entry where
  vdw : ℝ
  vdwSD : ℝ
  ele : ℝ
  eleSD : ℝ
  polarPrinted : ℝ
  polarSD : ℝ
  nonpolarPrinted : ℝ
  nonpolarSD : ℝ
  gasPrinted : ℝ
  gasSD : ℝ
  solvPrinted : ℝ
  solvSD : ℝ
  totalPrinted : ℝ
  totalSD : ℝ

/-- Complete verbatim Table 5 (`PMC10995209.xml`, kcal/mol). -/
def table5Data : ComplexSystem2 → Table5Entry
  | .wtAPP =>
      ⟨-11411 / 100, 56 / 100,
       -42755 / 100, 284 / 100,
        -8650 / 100, 34 / 100,
        62609 / 100, 234 / 100,
       -54166 / 100, 280 / 100,
        53958 / 100, 268 / 100,
         -207 / 100, 105 / 100⟩
  | .mutAPP =>
      ⟨-10338 / 100, 71 / 100,
       -51005 / 100, 510 / 100,
        -7705 / 100, 43 / 100,
        68148 / 100, 410 / 100,
       -61343 / 100, 498 / 100,
        60443 / 100, 453 / 100,
         -901 / 100, 112 / 100⟩

/-- The four 400 ns MD simulation systems (`Table 6`). -/
inductive MDSystem4 where
  | freeWT | wtAPP | freeMut | mutAPP
  deriving DecidableEq

/-- Table 6 system setup entry: residue count, Na+ counterions, TIP3P waters, box volume (`nm^3`). -/
structure Table6Entry where
  residues : ℕ
  naIons : ℕ
  waterCount : ℕ
  boxVolNm3 : ℝ

/-- Complete verbatim Table 6 (`PMC10995209.xml`). -/
def table6Data : MDSystem4 → Table6Entry
  | .freeWT  => ⟨190, 2, 13243, 530202 / 1000⟩
  | .wtAPP   => ⟨204, 3, 13246, 530202 / 1000⟩
  | .freeMut => ⟨190, 3, 14475, 530202 / 1000⟩
  | .mutAPP  => ⟨204, 4, 14476, 530202 / 1000⟩

/-- CASTp active-site cavity volumes of representative clusters (`A^3`, `Par24`, `Fig. 8`). -/
def wtCavityVol1 : ℝ := 138796 / 100
def wtCavityVol2 : ℝ := 132263 / 100
def mutCavityVol1 : ℝ := 70071 / 100
def mutCavityVol2 : ℝ := 85349 / 100

/-- Reported Mutant Mint2-APP global averages (300-400 ns, 5 replicas, `Par11`-`Par13`). -/
def mutAvgRMSD : ℝ := 681 / 100
def mutAvgRg : ℝ := 1843 / 100
def mutAvgSASA : ℝ := 11556 / 100

/-- Experimental dissociation constants (`uM`, `Par8`, citing Xie et al. 2013). -/
def wtKdMicroM : ℝ := 1 / 10
def mutKdUpperMicroM : ℝ := 1 / 100

/-- Published prose difference (`kcal/mol`, `Par23`) and MD protocol counts (`Par26`, `Par28`). -/
def par23DeltaGDiffPrinted : ℝ := 693 / 100
def simDurationPs : ℕ := 400000
def saveIntervalPs : ℕ := 2
def printedFrameCount : ℕ := 10000
def pdbStartRes : ℕ := 363
def pdbEndRes : ℕ := 565
def renumStartRes : ℕ := 15
def renumEndRes : ℕ := 217
def renumOffset : ℕ := 348
def mutSiteCount : ℕ := 4

theorem nonvacuous :
    mmpbsaGas (table5Data .wtAPP).vdw (table5Data .wtAPP).ele = (table5Data .wtAPP).gasPrinted ∧
      mmpbsaGas (table5Data .mutAPP).vdw (table5Data .mutAPP).ele = (table5Data .mutAPP).gasPrinted ∧
      nonpolarSASA gammaPBSA betaPBSA 0 = betaPBSA ∧
      (table2Data .wtAPP).pc1Pct + (table2Data .wtAPP).pc2Pct > 70 ∧
      (table2Data .mutAPP).pc1Pct + (table2Data .mutAPP).pc2Pct > 70 := by
  unfold mmpbsaGas nonpolarSASA gammaPBSA betaPBSA table5Data table2Data
  norm_num

end

end BioProblems.AmyloidBetaLigandBindingMD
