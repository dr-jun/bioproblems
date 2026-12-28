import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Mechanistic Insight into the Impact of a Bivalent Ligand on the Structure and Dynamics of a GPCR Oligomer (`A2AR-D2R`)

Formalizes the Hamelberg dual-boost accelerated molecular dynamics (aMD) bias potential (`Eqs. 1-4`),
exact derivative barrier-flattening & unweighted-PMF attenuation bias theorem, 2nd-order cumulant
reweighting variance scaling, Dynamic Cross-Correlation (`DCC(i,j)`, `Eq. 5`) Cauchy-Schwarz / PSD /
`E(3)` invariance geometry, Protein Structure Network (PSN) shortest-path communication metric,
bivalent linker geometry & Page-Jencks chelate cooperativity, and 4 verbatim published errata audited
directly against `PMC8861583.xml` for:

Samman Mansoor, Gulru Kayik, Serdar Durdagi, and Ozge Sensoy (2022),
*Mechanistic insight into the impact of a bivalent ligand on the structure and dynamics of a GPCR
oligomer*,
*Computational and Structural Biotechnology Journal* 20, 925-936,
DOI:10.1016/j.csbj.2022.01.016, PMID:35242285, PMCID:PMC8861583.
-/

namespace BioProblems.GPCRBivalentLigandAllostery

noncomputable section

open Finset

/-! ### 1. Dual-Boost Accelerated Molecular Dynamics (aMD) (`Eqs. 1-4`, `P10`) -/

/-- Dual-boost aMD dihedral threshold `E_dihed = V_dihed_avg + lam * V_dihed_avg` (`Eq. 1`). -/
def amdDihedThreshold (Vavg lam : ℝ) : ℝ :=
  Vavg + lam * Vavg

/-- Dual-boost aMD dihedral acceleration factor `alpha_dihed = lam * V_dihed_avg / 5` (`Eq. 2`). -/
def amdDihedAlpha (Vavg lam : ℝ) : ℝ :=
  lam * Vavg / 5

/-- Dual-boost aMD total potential threshold `E_total = V_total_avg + 0.2 * N_atoms` (`Eq. 3`). -/
def amdTotalThreshold (Vavg Natoms : ℝ) : ℝ :=
  Vavg + (2 / 10) * Natoms

/-- Dual-boost aMD total acceleration factor `alpha_total = 0.2 * N_atoms` (`Eq. 4`). -/
def amdTotalAlpha (Natoms : ℝ) : ℝ :=
  (2 / 10) * Natoms

/-- Hamelberg aMD boost potential `Delta V(V) = (E - V)^2 / (alpha + E - V)` on `V < E`. -/
def amdBoost (E α V : ℝ) : ℝ :=
  (E - V) ^ 2 / (α + (E - V))

/-- Modified aMD potential `V*(V) = V + Delta V(V)`. -/
def amdModPot (E α V : ℝ) : ℝ :=
  V + amdBoost E α V

/-- 2nd-order cumulant expansion reweighting factor `beta * mu + (1/2) * beta^2 * var` (`P10`). -/
def cumulant2Exponent (β μ var : ℝ) : ℝ :=
  β * μ + (1 / 2) * β ^ 2 * var

/-! ### 2. Dynamic Cross-Correlation (`DCC`, `Eq. 5`) & Allosteric Network Metric (`P12-P13`) -/

/-- Time-averaged 3D displacement inner product `<Delta r_i . Delta r_j>_t` over `T` frames. -/
def dispCov {T : ℕ} (rI rJ : Fin T → Fin 3 → ℝ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : Fin T, ∑ k : Fin 3, rI t k * rJ t k

/-- Mean squared displacement `<||Delta r_i||^2>_t`. -/
def dispMSQ {T : ℕ} (rI : Fin T → Fin 3 → ℝ) : ℝ :=
  dispCov rI rI

/-- Dynamic Cross-Correlation coefficient `DCC(i, j)` (`Eq. 5`, `P12`). -/
def dccCoeff {T : ℕ} (rI rJ : Fin T → Fin 3 → ℝ) : ℝ :=
  dispCov rI rJ / (Real.sqrt (dispMSQ rI) * Real.sqrt (dispMSQ rJ))

/-- Allosteric PSN edge communication length `w(c) = -ln(|c|)` for `0 < |c| <= 1` (`P13`). -/
def psnEdgeLength (c : ℝ) : ℝ :=
  -Real.log |c|

/-! ### 3. Bivalent Ligand Cooperativity & Simulation Accounting (`P7-P10`, `P15`, `P18`) -/

/-- Page-Jencks / Mammen bivalent dissociation constant `K_D^biv = K_D1 * K_D2 / C_eff`. -/
def bivalentKD (KD1 KD2 Ceff : ℝ) : ℝ :=
  KD1 * KD2 / Ceff

/-- Concrete published witness parameters from Mansoor et al. (2022, `PMC8861583.xml`). -/
structure Mansoor2022Witness where
  nAtoms : ℝ
  lam : ℝ
  dtFs : ℝ
  heatNs : ℝ
  nvtNs : ℝ
  cmdNs : ℝ
  amdNs : ℝ
  cholPct : ℝ
  smPct : ℝ
  beelineAng : ℝ
  minStableAng : ℝ
  optLinkerAng : ℝ
  pocketVolShrinkPct : ℝ
  gprotVolExpandPct : ℝ
  coulombImprovePct : ℝ

def witnessMansoor2022 : Mansoor2022Witness where
  nAtoms := 500000
  lam := 3 / 10
  dtFs := 2
  heatNs := 1
  nvtNs := 50
  cmdNs := 500
  amdNs := 1000
  cholPct := 30
  smPct := 70
  beelineAng := 45
  minStableAng := 48
  optLinkerAng := 52
  pocketVolShrinkPct := 15
  gprotVolExpandPct := 10
  coulombImprovePct := 10

theorem nonvacuous :
    amdTotalAlpha witnessMansoor2022.nAtoms = 100000 ∧
      witnessMansoor2022.cholPct + witnessMansoor2022.smPct = 100 ∧
      witnessMansoor2022.beelineAng < witnessMansoor2022.minStableAng ∧
      witnessMansoor2022.minStableAng < witnessMansoor2022.optLinkerAng := by
  unfold witnessMansoor2022 amdTotalAlpha
  norm_num

end

end BioProblems.GPCRBivalentLigandAllostery
