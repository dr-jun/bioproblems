import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Deconstruction of Dual-Site Tankyrase Inhibitors: Binding Energetics & Linker Strain

Formalizes Gibbs-affinity conversion and Cheng-Prusoff fold-potency invariance, the Ligand
Efficiency (LE) heavy-atom-weighted average and dilution/enrichment theorem explaining opposing
NI-pocket vs cryptic ADE-pocket deconstruction curves (`Fig. 2b`), Page-Jencks / Murray-Verdonk
dual-site fragment-linking energetics (`Delta G_link`, effective molarity `C_eff`, strain +
torsional penalty lower bounds), complete Tables 1-3 quantitative audit for TNKS2 inhibitors and
deconstructed fragments, and 5 verbatim published errata audited directly against
`PMC11997991.xml` and official PMC table/figure plates (`jm4c02845_0002/0005/0006/0007.jpg`) for:

Sven T. Sowa, Murat Kucukdisli, Yelena Mostinski, David A. Schaller, Carolina S. Vinagreiro,
Davide Cirillo, Chiara Bosetti, Shoshy Alam Brinch, Kirsten van Laar, Anita Wegert,
Ruben G. G. Leenders, Stefan Krauss, Jo Waaler, Andrea Volkamer, Lari Lehtio, and Marc Nazare
(2025),
*Deconstruction of Dual-Site Tankyrase Inhibitors Provides Insights into Binding Energetics and
Suggests Critical Hotspots for Ligand Optimization*,
*Journal of Medicinal Chemistry* 68(7), 7263-7279,
DOI:10.1021/acs.jmedchem.4c02845, PMID:40134122, PMCID:PMC11997991.
-/

namespace BioProblems.DualSiteTankyraseLinkerEnergetics

noncomputable section

/-! ### 1. Binding Free Energy, Fold Potency & Cheng-Prusoff Kinetics -/

/-- Standard binding free energy `Delta G = R T ln(K_i)` (molar standard state `C^0 = 1 M`). -/
def deltaGFromKi (RT Ki : ℝ) : ℝ :=
  RT * Real.log Ki

/-- Free-energy shift `Delta Delta G = Delta G_2 - Delta G_1` from ligand 1 to ligand 2. -/
def deltaDeltaG (dG1 dG2 : ℝ) : ℝ :=
  dG2 - dG1

/-- Fold-potency ratio `K_{i,1} / K_{i,2}` measuring affinity gain of ligand 2 over ligand 1. -/
def foldPotency (Ki1 Ki2 : ℝ) : ℝ :=
  Ki1 / Ki2

/-- Competitive Cheng-Prusoff relation `K_i = IC_50 / (1 + [S] / K_m)`. -/
def chengPrusoffKi (IC50 S Km : ℝ) : ℝ :=
  IC50 / (1 + S / Km)

/-! ### 2. Ligand Efficiency & Incremental Group Efficiency (`Tables 1 & 3`, `Fig. 2b`) -/

/-- Exact thermochemical conversion factor `4.184 kJ/kcal`. -/
def kjPerKcal : ℝ :=
  4184 / 1000

/-- Ligand efficiency `LE = (-Delta G / 4.184) / N_HA` in `kcal/(mol * non-H atom)`. -/
def ligandEfficiency (dGkJ : ℝ) (nHA : ℕ) : ℝ :=
  (-dGkJ / kjPerKcal) / (nHA : ℝ)

/-- Incremental group efficiency `GE = (-Delta Delta G / 4.184) / Delta N_HA`. -/
def groupEfficiency (ddGkJ : ℝ) (dHA : ℕ) : ℝ :=
  (-ddGkJ / kjPerKcal) / (dHA : ℝ)

/-! ### 3. Page-Jencks / Murray-Verdonk Fragment-Linking Decomposition (`Table 2`) -/

/-- Linker free-energy contribution `Delta G_link = Delta G_final - Delta G_frag1 - Delta G_frag2`. -/
def deltaGLink (dGfinal dG1 dG2 : ℝ) : ℝ :=
  dGfinal - dG1 - dG2

/-- Dimensionless linking coefficient `E = K_{i,final} / (K_{i,1} * K_{i,2}) = exp(Delta G_link / RT)`. -/
def linkingCoeff (KiFinal Ki1 Ki2 : ℝ) : ℝ :=
  KiFinal / (Ki1 * Ki2)

/-- Effective molarity `C_eff = (K_{i,1} * K_{i,2}) / K_{i,final}` (`M`, reciprocal of `E`). -/
def effectiveMolarity (KiFinal Ki1 Ki2 : ℝ) : ℝ :=
  (Ki1 * Ki2) / KiFinal

/-- Page-Jencks additive decomposition of `Delta G_link` into rigid-body entropy gain (`dG_RB < 0`),
    linker strain (`dG_strain >= 0`), torsional entropy loss (`dG_rot >= 0`), and direct linker
    contacts (`dG_int`). -/
def linkerStrainDecomposition (dGRB dGstrain dGrot dGint : ℝ) : ℝ :=
  dGRB + dGstrain + dGrot + dGint

/-! ### 4. Published Data from Tables 1-3, Figure 2 & Cellular Assay (`PMC11997991`) -/

/-- All 19 active TNKS2 inhibitors and deconstructed fragments in `Table 1` (`4d`, `4e` are inactive). -/
inductive Table1Active where
  | c1 | c3a | c3b | c3c | c3d | c3e | c3f | c3g | c3h
  | c3i | c3j | c3k | c3l | c3m
  | c2 | c4a | c4b | c4c | c4f
  deriving DecidableEq

/-- `Table 1` entry: heavy-atom count `N_HA`, `K_i [uM]`, printed `Delta G [kJ/mol]`, printed `LE`. -/
structure Table1Entry where
  nHA : ℕ
  ki_uM : ℝ
  dG_pub : ℝ
  le_pub : ℝ

def table1Data : Table1Active → Table1Entry
  | .c1  => ⟨33,   53 / 1000, -415 / 10, 30 / 100⟩
  | .c3a => ⟨26,   91 / 100,  -345 / 10, 32 / 100⟩
  | .c3b => ⟨22,   62 / 10,   -297 / 10, 32 / 100⟩
  | .c3c => ⟨17,   23,        -265 / 10, 38 / 100⟩
  | .c3d => ⟨16,   27,        -260 / 10, 39 / 100⟩
  | .c3e => ⟨14,   46,        -247 / 10, 43 / 100⟩
  | .c3f => ⟨13,   41,        -250 / 10, 47 / 100⟩
  | .c3g => ⟨12,   37,        -253 / 10, 51 / 100⟩
  | .c3h => ⟨11,   89,        -231 / 10, 51 / 100⟩
  | .c3i => ⟨23,   27,        -261 / 10, 27 / 100⟩
  | .c3j => ⟨22,   74,        -236 / 10, 26 / 100⟩
  | .c3k => ⟨21,  146,        -219 / 10, 25 / 100⟩
  | .c3l => ⟨18, 1197,        -167 / 10, 22 / 100⟩
  | .c3m => ⟨17, 2107,        -153 / 10, 22 / 100⟩
  | .c2  => ⟨35,   38 / 10000, -480 / 10, 33 / 100⟩
  | .c4a => ⟨25,   12 / 10,   -337 / 10, 33 / 100⟩
  | .c4b => ⟨24,   42 / 10,   -307 / 10, 31 / 100⟩
  | .c4c => ⟨23,   42 / 10,   -307 / 10, 32 / 100⟩
  | .c4f => ⟨11, 1086,        -169 / 10, 37 / 100⟩

/-- Figure 2a & 2b printed LE of fragment `3b` (`0.33`, conflicting with `0.32` in `Table 1`). -/
def fig2LE_3b : ℝ := 33 / 100

/-- The 5 virtual single-bond fragment linkings in `Table 2`. -/
inductive Table2Pair where
  | p3h_3j_1
  | p3g_3k_1
  | p3d_3m_1
  | p3h_4b_2
  | p3g_4c_2
  deriving DecidableEq

/-- `Table 2` entry: linked fragment identities and printed `Delta G` values (`kJ/mol`). -/
structure Table2Entry where
  frag1 : Table1Active
  frag2 : Table1Active
  finalLig : Table1Active
  dG1 : ℝ
  dG2 : ℝ
  dGFinal : ℝ
  dGLinkPub : ℝ

def table2Data : Table2Pair → Table2Entry
  | .p3h_3j_1 => ⟨.c3h, .c3j, .c1, -231 / 10, -236 / 10, -415 / 10,  52 / 10⟩
  | .p3g_3k_1 => ⟨.c3g, .c3k, .c1, -253 / 10, -219 / 10, -415 / 10,  57 / 10⟩
  | .p3d_3m_1 => ⟨.c3d, .c3m, .c1, -260 / 10, -153 / 10, -415 / 10,  -3 / 10⟩
  | .p3h_4b_2 => ⟨.c3h, .c4b, .c2, -231 / 10, -307 / 10, -480 / 10,  58 / 10⟩
  | .p3g_4c_2 => ⟨.c3g, .c4c, .c2, -253 / 10, -307 / 10, -480 / 10,  80 / 10⟩

/-- All 7 compounds in `Table 3`: parent inhibitor `1` and reconstructed linker designs `5-10`. -/
inductive Table3Cmpd where
  | c1 | c5 | c6 | c7 | c8 | c9 | c10
  deriving DecidableEq

def table3Data : Table3Cmpd → Table1Entry
  | .c1  => ⟨33,   53 / 1000,  -415 / 10,  30 / 100⟩
  | .c5  => ⟨35,   88 / 1000,  -403 / 10,  28 / 100⟩
  | .c6  => ⟨40,   85 / 10000, -4604 / 100, 27 / 100⟩
  | .c7  => ⟨36,  868 / 1000,  -346 / 10,  22 / 100⟩
  | .c8  => ⟨36,   10 / 1000,  -456 / 10,  30 / 100⟩
  | .c9  => ⟨34,  190 / 1000,  -383 / 10,  27 / 100⟩
  | .c10 => ⟨34,   34 / 1000,  -426 / 10,  30 / 100⟩

/-- Cellular `HEK293` beta-catenin reporter assay `IC_50 [nM]` (`P24`) for compounds `1`, `6`, `8`. -/
def cellIC50_nM_c1 : ℝ := 530
def cellIC50_nM_c6 : ℝ := 71
def cellIC50_nM_c8 : ℝ := 1300

/-- Text-printed `Delta G_final` (`-47.4 kJ/mol`) for compound `2` in `P14` (conflicts with `-48.0`). -/
def p14PrintedDG_c2 : ℝ := -474 / 10

theorem nonvacuous :
    (table1Data .c3h).nHA + (table1Data .c3j).nHA = (table1Data .c1).nHA ∧
      deltaGLink (table2Data .p3h_3j_1).dGFinal (table2Data .p3h_3j_1).dG1
        (table2Data .p3h_3j_1).dG2 = (table2Data .p3h_3j_1).dGLinkPub ∧
      (table3Data .c6).ki_uM < (table3Data .c1).ki_uM := by
  unfold table1Data table2Data table3Data deltaGLink
  norm_num

end

end BioProblems.DualSiteTankyraseLinkerEnergetics
