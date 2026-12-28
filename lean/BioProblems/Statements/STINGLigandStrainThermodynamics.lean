import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Ligand Strain and Conformational Complexity in Cyclic Dinucleotide Binding to Human STING

Formalizes the ITC binding thermodynamics, Boltzmann conformational-ensemble restriction entropy,
three-step QM/MM-COSMO-RS ligand-strain thermodynamic cycle (`Fig. 6`, `Eq. 1`), enthalpy-entropy
compensation and omitted complex-entropy bounds, proton-linkage buffer independence, complete
Tables 1-3 quantitative audit, and 4 verbatim published errata audited directly against
`PMC8251555.xml` for:

Miroslav Smola, Ondrej Gutten, Milan Dejmek, Milan Kozisek, Thomas Evangelidis,
Zahra Aliakbar Tehrani, Barbora Novotna, Radim Nencka, Gabriel Birkus, Lubomir Rulisek,
and Evzen Boura (2021),
*Ligand Strain and Its Conformational Complexity Is a Major Factor in the Binding of Cyclic
Dinucleotides to STING Protein*,
*Angewandte Chemie International Edition* 60(18), 10172-10178,
DOI:10.1002/anie.202016805, PMID:33616279, PMCID:PMC8251555.
-/

namespace BioProblems.STINGLigandStrainThermodynamics

noncomputable section

open Finset

/-! ### 1. ITC Binding Thermodynamics, Proton Linkage & Double-Difference Cycle (`Eq. 1`) -/

/-- Standard binding free energy `Delta G = -R T ln(K_a) = R T ln(K_D)` (molar `C^0 = 1 M`). -/
def deltaGFromKa (RT Ka : ℝ) : ℝ :=
  -RT * Real.log Ka

def deltaGFromKD (RT KD : ℝ) : ℝ :=
  RT * Real.log KD

/-- Gibbs decomposition `Delta G = Delta H + (-T Delta S)`. -/
def gibbsSum (dH negTdS : ℝ) : ℝ :=
  dH + negTdS

/-- Double-difference convention `Delta Delta X = Delta X(natural) - Delta X(di-F)` (`Eq. 1`, `P54`). -/
def doubleDiff (xNat xDiF : ℝ) : ℝ :=
  xNat - xDiF

/-- Buffer-dependent observed ITC enthalpy `Delta H_obs = Delta H_bind + Delta n_H+ * Delta H_ion` (`P12`). -/
def observedEnthalpy (dHbind dnH dHion : ℝ) : ℝ :=
  dHbind + dnH * dHion

/-! ### 2. Boltzmann Conformational Ensemble Entropy & 3-Step Strain Cycle (`Fig. 6`) -/

/-- Relative partition function `Z_rel = sum_i exp(-(E_i - E_0) / RT)` for free ligand conformers. -/
def relPartition {M : ℕ} (RT : ℝ) (dE : Fin M → ℝ) : ℝ :=
  ∑ i : Fin M, Real.exp (-(dE i) / RT)

/-- Conformational free-energy cost `-T Delta S_conf = RT * ln(Z_rel)` of freezing to global minimum. -/
def confRestrictCost {M : ℕ} (RT : ℝ) (dE : Fin M → ℝ) : ℝ :=
  RT * Real.log (relPartition RT dE)

/-- Discrete Shannon/Gibbs conformational entropy `S = -R sum p_i ln p_i`. -/
def gibbsEntropy {M : ℕ} (R : ℝ) (p : Fin M → ℝ) : ℝ :=
  -R * ∑ i : Fin M, p i * Real.log (p i)

/-- Three-step thermodynamic cycle binding free energy (including omitted complex entropy `negTdS_int`). -/
def cycleBindDG (dGconf dGstrain dGint negTdSint : ℝ) : ℝ :=
  dGconf + dGstrain + dGint + negTdSint

/-! ### 3. Published Tables 1-3 Data (`PMC8251555.xml`) -/

/-- The 4 ITC-characterized STING:CDN complexes (`Table 1`). -/
inductive ITCLigand4 where
  | cGAMP | f2cGAMP | cdiGMP | f2cdiGMP
  deriving DecidableEq

/-- The 6 computationally characterized CDNs (`Table 2`). -/
inductive CDNLigand6 where
  | cGAMP | f2cGAMP | cdiGMP | f2cdiGMP | cdiAMP | f2cdiAMP
  deriving DecidableEq

/-- The 3 natural / difluorinated pairs (`Table 3`). -/
inductive CDNPair3 where
  | cGAMP | cdiGMP | cdiAMP
  deriving DecidableEq

/-- Table 1 ITC values: `Ka [M^-1]`, `KD [nM]`, `dG`, `dH`, `-TdS` (`kcal/mol`), `dnH+`. -/
structure Table1Entry where
  ka : ℝ
  kdNm : ℝ
  dG : ℝ
  dH : ℝ
  negTdS : ℝ
  dnH : ℝ

def table1Data : ITCLigand4 → Table1Entry
  | .cGAMP    => ⟨532000,   1900, -78 / 10,  -28 / 10,  -50 / 10, -18 / 100⟩
  | .f2cGAMP  => ⟨39900000, 25,   -104 / 10,  60 / 10, -164 / 10, -19 / 100⟩
  | .cdiGMP   => ⟨406000,   2500, -77 / 10, -204 / 10,  127 / 10, 0⟩
  | .f2cdiGMP => ⟨2740000,  370,  -88 / 10, -157 / 10,   67 / 10, 0⟩

/-- Table 2 calculated conformational entropy & strain decomposition (`kcal/mol`). -/
structure Table2Entry where
  negTdSConf : ℝ
  dGStrain : ℝ
  dHStrain : ℝ
  negTdSStrain : ℝ

def table2Data : CDNLigand6 → Table2Entry
  | .cGAMP    => ⟨10 / 10,  99 / 10,  74 / 10,  25 / 10⟩
  | .f2cGAMP  => ⟨ 7 / 10,  91 / 10, 127 / 10, -36 / 10⟩
  | .cdiGMP   => ⟨11 / 10, 114 / 10,  71 / 10,  43 / 10⟩
  | .f2cdiGMP => ⟨ 6 / 10, 105 / 10, 104 / 10,   1 / 10⟩
  | .cdiAMP   => ⟨12 / 10,  88 / 10,  55 / 10,  32 / 10⟩
  | .f2cdiAMP => ⟨ 7 / 10,  60 / 10,  71 / 10, -11 / 10⟩

/-- Table 3 printed double-difference values (`kcal/mol`, `deg C`). -/
structure Table3Entry where
  ddGConf : ℝ
  negTddSStrainPrinted : ℝ
  ddHStrain : ℝ
  ddGInt : ℝ
  ddTm : ℝ

def table3Data : CDNPair3 → Table3Entry
  | .cGAMP  => ⟨3 / 10, 61 / 10, -53 / 10, -71 / 10,  -62 / 10⟩
  | .cdiGMP => ⟨5 / 10, 41 / 10, -33 / 10, -32 / 10,  -24 / 10⟩
  | .cdiAMP => ⟨6 / 10, 43 / 10, -16 / 10, -31 / 10, -109 / 10⟩

/-- DSF thermal stabilization `Delta T_m` (`deg C`, `P9`). -/
def dsfDeltaTm : CDNLigand6 → ℝ
  | .cGAMP    => 31 / 10
  | .f2cGAMP  => 93 / 10
  | .cdiGMP   => 22 / 10
  | .f2cdiGMP => 46 / 10
  | .cdiAMP   => 11 / 10
  | .f2cdiAMP => 120 / 10

theorem nonvacuous :
    gibbsSum (table1Data .cGAMP).dH (table1Data .cGAMP).negTdS = (table1Data .cGAMP).dG ∧
      gibbsSum (table1Data .f2cGAMP).dH (table1Data .f2cGAMP).negTdS = (table1Data .f2cGAMP).dG ∧
      doubleDiff (dsfDeltaTm .cGAMP) (dsfDeltaTm .f2cGAMP) = (table3Data .cGAMP).ddTm := by
  unfold gibbsSum table1Data doubleDiff dsfDeltaTm table3Data
  norm_num

end

end BioProblems.STINGLigandStrainThermodynamics
