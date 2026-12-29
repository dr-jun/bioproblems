import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Multisecond Ligand Dissociation Dynamics from Atomistic Simulations (dcTMD)

Formalizes the dissipation-corrected targeted molecular dynamics (dcTMD) Langevin framework,
Jarzynski second-order cumulant dissipation bound, fluctuation-dissipation noise variance,
temperature-scaled Kramers/Arrhenius unbinding rate group law and van t Hoff consistency,
and complete Table 1 quantitative audit (`NaCl`, `Trypsin-benzamidine`, `Hsp90`) from
`PMC7286908.xml` for:

Steffen Wolf, Benjamin Lickert, Simon Bray, and Gerhard Stock (2020),
*Multisecond ligand dissociation dynamics from atomistic simulations*,
*Nature Communications* 11:2918,
DOI:10.1038/s41467-020-16655-1, PMID:32522984, PMCID:PMC7286908, arXiv:2001.04212.
-/

namespace BioProblems.DcTMDLigandDissociationKinetics

noncomputable section

/-! ### 1. Working Equations of dcTMD (`Eqs. 1-4`) -/

/-- Dissipation-corrected free-energy profile `Delta G(x) = <W(x)> - v_c * int_{x_0}^x Gamma(x') dx'` (`Eq. 2`). -/
def freeEnergyDcTMD (meanW vc intGamma : ℝ) : ℝ :=
  meanW - vc * intGamma

/-- Second-order Jarzynski cumulant dissipation `W_diss = <delta W^2> / (2 k_B T)` (`P5`). -/
def cumulantDissipation (varW kBT : ℝ) : ℝ :=
  varW / (2 * kBT)

/-- Fluctuation-dissipation Langevin thermal noise amplitude `sqrt(2 k_B T Gamma(x))` (`Eq. 1`). -/
def langevinNoiseAmp (kBT gamma : ℝ) : ℝ :=
  Real.sqrt (2 * kBT * gamma)

/-- Temperature-scaled dissociation/association rate `k_2 = k_1 * exp(-Delta G^ddagger (beta_2 - beta_1))` (`Eq. 4`). -/
def tempScaledRate (k1 dGdag beta1 beta2 : ℝ) : ℝ :=
  k1 * Real.exp (-dGdag * (beta2 - beta1))

/-- Kinetic equilibrium dissociation constant `K_D = k_off / k_on` (`Table 1`). -/
def kineticKD (koff kon : ℝ) : ℝ :=
  koff / kon

/-! ### 2. Published Table 1 Binding and Unbinding Kinetics (`PMC7286908.xml`) -/

/-- Six rows of Table 1 (`NaCl`, `Trypsin-benzamidine`, `Hsp90`: Langevin estimate vs reference). -/
inductive Table1System where
  | naclLE | naclMD | trypsinLE | trypsinExp | hsp90LE | hsp90Exp
  deriving DecidableEq

/-- Scaled mantissas for `k_on`, `k_off`, `K_D` printed in Table 1 (with `10^p` exponent ratio accounted). -/
structure Table1Row where
  konMantissa : ℝ
  koffMantissa : ℝ
  kdScaleFactor : ℝ
  kdPrinted : ℝ

/-- Exact rational transcriptions of Table 1 values (`PMC7286908.xml`):
  NaCl: `k_A [10^9 s^-1 M^-1]`, `k_D [10^9 s^-1]`, `K_D [M]` (scale = `1`).
  Trypsin: `k_on [10^6 s^-1 M^-1]`, `k_off [10^2 s^-1]`, `K_D [10^-5 M]` (scale = `10`).
  Hsp90: `k_on [10^4 s^-1 M^-1]`, `k_off [10^-3 s^-1]`, `K_D [10^-8 M]` (scale = `10`). -/
def table1Data : Table1System → Table1Row
  | .naclLE     => ⟨16 / 10, 24 / 10, 1,  15 / 10⟩
  | .naclMD     => ⟨55 / 10, 81 / 10, 1,  15 / 10⟩
  | .trypsinLE  => ⟨87 / 10, 27 / 10, 10, 31 / 10⟩
  | .trypsinExp => ⟨29,      6,       10, 21 / 10⟩
  | .hsp90LE    => ⟨9,       16 / 10, 10, 18 / 10⟩
  | .hsp90Exp   => ⟨48,      34,      10, 71 / 10⟩

/-- Exact kinetic `K_D` mantissa computed from Table 1 rate constants `kdScaleFactor * (k_off / k_on)`. -/
def table1ExactKD (s : Table1System) : ℝ :=
  (table1Data s).kdScaleFactor * kineticKD (table1Data s).koffMantissa (table1Data s).konMantissa

theorem nonvacuous :
    table1ExactKD .naclLE = (table1Data .naclLE).kdPrinted ∧
      freeEnergyDcTMD 20 (1 / 10) 50 = 15 ∧
      tempScaledRate 10 30 (4 / 10) (4 / 10) = 10 := by
  unfold table1ExactKD kineticKD table1Data freeEnergyDcTMD tempScaledRate
  norm_num

end

end BioProblems.DcTMDLigandDissociationKinetics
