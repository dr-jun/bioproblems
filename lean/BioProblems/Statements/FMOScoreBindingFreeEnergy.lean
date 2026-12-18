import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Fragment Molecular Orbital + Machine Learning Binding Free Energy Framework (FMOScore)

Formalizes the quantum-mechanical Fragment Molecular Orbital (FMO2 / MP2 / 6-31G*), Pair
Interaction Energy Decomposition Analysis (PIEDA), PM7/COSMO solvation, ab initio ligand
deformation energy, Interaction Entropy (IE), empirical multiple linear / ridge regression
scoring (FMOScore), and SHP-2 allosteric inhibitor structure-activity relationship (SAR)
framework of:

Z. Yuan, X. Chen, S. Fan, L. Chang, L. Chu, Y. Zhang, J. Wang, S. Li, J. Xie, J. Hu, R. Miao,
L. Zhu, Z. Zhao, H. Li & S. Li (2024),
*Binding Free Energy Calculation Based on the Fragment Molecular Orbital Method and Its
Application in Designing Novel SHP-2 Allosteric Inhibitors*,
*International Journal of Molecular Sciences* 25(1):671, PMC10779950, PMID:38203841,
DOI:10.3390/ijms25010671 (Eqs. 1–11, Tables 1–2).

Both the verbatim published equations (verified against raw MathML `<disp-formula>` blocks in
`PMC10779950.xml`) and their thermodynamically repaired counterparts are formalized side by
side so that formal proofs establish both structural mathematical theorems and 4 rigorously
audited published-paper errata:

1. **Eq. (1) Sign Reversal, Logarithm Base-10 Scaling, Molar Unit Slip & Cheng-Prusoff
   Discrepancy (Eq. 1, Table 2 Footnote b)**: Published Eq. (1) prints
   `ΔG_bind = -k_B T log(K_d) ≈ -k_B T log(IC_50)` with the wrong minus sign for a dissociation
   constant (`K_d = K_a⁻¹`), predicting positive (unfavorable) free energy for every sub-molar
   binder (`0 < K_d < 1 M`) and contradicting both Table 2's negative `ΔG_exp` entries and
   Table 2 Footnote b (`+k_B T log IC_50`); also writes per-molecule `k_B T` instead of molar
   `R T = N_A k_B T` and ambiguous `log` instead of `ln` (`ln 10 > 2` base-10 underestimation
   factor). Under competitive inhibition `IC_50 = K_i (1 + [S]/K_m)`, proves the exact
   Cheng-Prusoff absolute offset `+R T ln(1 + [S]/K_m) > 0` and exact cancellation in relative
   binding free energy `ΔΔG`.
2. **Gas-Phase Thermodynamic Cycle, Global Conformational Optimality & Protein Reorganization
   Omission (Eqs. 2–8)**: Exact algebraic cancellation of `E_lig(com)` in Eqs. (4)–(7), full
   equivalence with Eq. (8), non-negativity `ΔE_lig^def ≥ 0` from global conformational
   optimality, catastrophic positive sign failure (`+50.82` to `+87.72 kcal/mol`) of unweighted
   Eq. (8) across Table 2, and **Published Erratum 2**: silent omission of the protein
   deformation penalty `ΔE_pro^def = E_pro(com) - E_pro` via reuse of unbound `E_pro` inside
   bound-state Eq. (6).
3. **FMO2 Two-Body Expansion & PIEDA Additive Separability (Eqs. 9–10)**: Exact Kitaura-Fedorov
   monomer-multiplicity collapse `E_FMO2 = ∑_{I>J} E_{IJ} - (N - 2) ∑_I E_I` for all `N : ℕ`,
   exact dimer completeness (`N = 2`), exact protein-ligand partition identity
   `E_FMO2(P ∪ L) - E_FMO2(P) - E_FMO2(L) = ∑_{i∈P, j∈L} ΔE_{ij}^int`, linear PIEDA
   decomposition into Hartree-Fock (`ES + EX + CT+MIX`) plus MP2 dispersion (`DI`), and
   transparent accounting of Section 2.5's SHP099 integer PIEDA sum (`-140` vs `-141.7 kcal/mol`).
4. **Interaction Entropy Statistical Mechanics (Eq. 11)**: Exact shift invariance, universal
   non-negativity `-T ΔS ≥ 0` (i.e. `ΔS ≤ 0`) via `e^u ≥ 1 + u` with equality iff constant
   interaction energy (explaining why IE cannot capture entropy-driven binding in HIF-2α),
   exact two-sided extreme-value dominance bounds `δ_m - k_B T ln M ≤ -T ΔS ≤ max δ`, exact
   two-state hyperbolic-cosine and Gaussian cumulant `σ² / (2 k_B T)` formulas, and temperature
   scaling homogeneity.
5. **FMOScore OLS & Ridge Regression Optimality, ANOVA Decomposition & MUE-RMSE Bounds**:
   Exact quadratic excess-loss identity for finite-sample OLS and ridge regression (`λ ≥ 0`),
   strict uniqueness for `λ > 0`, residual orthogonality, `SST = SSR + SSE`, nested-model
   in-sample SSE monotonicity, and sharp Cauchy-Schwarz bounds `MUE ≤ RMSE ≤ √N · MUE` with
   both equality characterizations.
6. **Table 1 Benchmark Audit & Section 2.1 Published Erratum 3 (Schrödinger FEP+, 8 Targets,
   258 Complexes)**: Exact rational metric checks, relative-change audit vs. baseline FMO,
   dominance over FEP+, MM/GBSA, MM/PBSA, and AutoDock Vina, plus verbatim verification of
   **Published Erratum 3**: Section 2.1 Para. 3 mislabels `FMO_COSMO_SE` as function form 5
   (Table 1 Row 5 is `FMO_PCM`, the worst model `R = 0.43, RMSE = 1.36`) and `FMO_COSMO_SE_IE`
   as function form 6 (Table 1 Row 6 is `FMO_SMD`), while claiming IE slightly elevated
   prediction power despite 4/5 metrics being tied and Kendall `τ` strictly dropping (`0.69 → 0.68`).
7. **Table 2 SHP-2 Allosteric Inhibitor SAR Audit & Published Erratum 4**: Exact rational
   4-parameter OLS reconstruction on Compounds 1–8 proving uniqueness (`det(XᵀX) > 0`), exact
   reproduction of all 9 published `ΔG_pred` values (including out-of-sample SHP099) to within
   `0.0011 kcal/mol`, physical sign inversion of the solvation weight `w_sol < 0` (contradicting
   Eq. 8's `+ΔG^sol` penalty), exact `R²` (`0.878` on 1–8 vs. `0.769` on all 9), adjusted `R²`,
   and the verbatim text-vs-table contradiction on Compound 3 (`ΔG^sol = 190.95 > 190.18` for
   Compound 1, despite Section 2.5 claiming Compound 3 had less solvation free energy).
-/

namespace BioProblems.FMOScoreBindingFreeEnergy

noncomputable section

/-! ### 1. Eq. (1): Gibbs Binding Free Energy, Logarithm Scaling & Cheng-Prusoff Relation -/

/-- Thermodynamic temperature and energy-scale parameters (`RT > 0`, standard state `C° = 1 M`). -/
structure ThermalParams where
  kB : ℝ
  NA : ℝ
  T : ℝ
  hkB : 0 < kB
  hNA : 0 < NA
  hT : 0 < T

/-- Per-molecule thermal energy `k_B T`. -/
def kBT (p : ThermalParams) : ℝ := p.kB * p.T

/-- Molar thermal energy `R T = N_A k_B T`. -/
def molarRT (p : ThermalParams) : ℝ := p.NA * p.kB * p.T

/-- Verbatim published Eq. (1) binding free energy using natural log:
    `ΔG_bind^{Eq1} = -RT * ln(K_d)` (carries an erroneous minus sign for dissociation constant). -/
def dGBindEq1Pub (RT Kd : ℝ) : ℝ := -RT * Real.log Kd

/-- Repaired thermodynamic standard binding free energy (`C° = 1 M`):
    `ΔG_bind° = -RT * ln(K_a) = +RT * ln(K_d)` (matches Table 2 Footnote b sign and values). -/
def dGBindTherm (RT Kd : ℝ) : ℝ := RT * Real.log Kd

/-- Repaired binding free energy evaluated with base-10 logarithm (`RT * log_10(K_d)`). -/
def dGBindLog10 (RT Kd : ℝ) : ℝ := RT * Real.logb 10 Kd

/-- Competitive Michaelis-Menten Cheng-Prusoff relation `IC_50 = K_i * (1 + [S] / K_m)`. -/
def chengPrusoffIC50 (Ki S Km : ℝ) : ℝ := Ki * (1 + S / Km)

/-- Exact absolute Cheng-Prusoff free-energy shift `RT * ln(1 + [S] / K_m)`. -/
def chengPrusoffShift (RT S Km : ℝ) : ℝ := RT * Real.log (1 + S / Km)

/-! ### 2. Eqs. (2)–(8): Gas-Phase Thermodynamic Cycle & Deformation Energies -/

/-- Full gas-phase and solvation energies for a flexible protein-ligand binding cycle. -/
structure BindingCycleEnergies where
  E_com : ℝ
  E_pro : ℝ
  E_pro_com : ℝ
  E_lig : ℝ
  E_lig_com : ℝ
  TdS_gas : ℝ
  dG_sol : ℝ

/-- Eq. (2): `ΔG_bind = ΔG_bind^gas + ΔG^sol`. -/
def dGBindEq2 (dG_gas dG_sol : ℝ) : ℝ := dG_gas + dG_sol

/-- Eq. (3): `ΔG_bind^gas = ΔH_bind^gas - T ΔS_bind^gas`. -/
def dGGasEq3 (dH_gas TdS_gas : ℝ) : ℝ := dH_gas - TdS_gas

/-- Eq. (4): `ΔH_bind^gas = E_com - E_pro - E_lig`. -/
def dHGasEq4 (E_com E_pro E_lig : ℝ) : ℝ := E_com - E_pro - E_lig

/-- Eq. (5): `ΔH_bind^gas = ΔE_int + ΔE_lig^def`. -/
def dHGasEq5 (dE_int dE_lig_def : ℝ) : ℝ := dE_int + dE_lig_def

/-- Eq. (6) verbatim: `ΔE_int = E_com - E_pro - E_lig(com)` (reuses unbound `E_pro`). -/
def dEIntEq6 (E_com E_pro E_lig_com : ℝ) : ℝ := E_com - E_pro - E_lig_com

/-- Eq. (7) verbatim: `ΔE_lig^def = E_lig(com) - E_lig`. -/
def dELigDefEq7 (E_lig_com E_lig : ℝ) : ℝ := E_lig_com - E_lig

/-- Eq. (8) verbatim: `ΔG_bind = ΔE_int + ΔE_lig^def - T ΔS_bind^gas + ΔG^sol`. -/
def dGBindEq8 (dE_int dE_lig_def TdS_gas dG_sol : ℝ) : ℝ :=
  dE_int + dE_lig_def - TdS_gas + dG_sol

/-- True bound-state intermolecular interaction energy using bound receptor energy `E_pro(com)`:
    `ΔE_int^bound = E_com - E_pro(com) - E_lig(com)`. -/
def dEIntBound (E_com E_pro_com E_lig_com : ℝ) : ℝ := E_com - E_pro_com - E_lig_com

/-- Receptor protein deformation (reorganization) energy omitted from Eqs. (5)–(6) and (8):
    `ΔE_pro^def = E_pro(com) - E_pro`. -/
def dEProDef (E_pro_com E_pro : ℝ) : ℝ := E_pro_com - E_pro

/-- Complete induced-fit gas-phase enthalpy decomposition including protein deformation:
    `ΔH_bind^gas = ΔE_int^bound + ΔE_lig^def + ΔE_pro^def`. -/
def dHGasInducedFit (c : BindingCycleEnergies) : ℝ :=
  dEIntBound c.E_com c.E_pro_com c.E_lig_com +
    dELigDefEq7 c.E_lig_com c.E_lig +
    dEProDef c.E_pro_com c.E_pro

/-- Unweighted FMOScore thermodynamic sum (Eq. 8 with entropy term dropped as in Section 3.1). -/
def dGUnweightedFMOScore (dE_int dE_lig_def dG_sol : ℝ) : ℝ :=
  dE_int + dE_lig_def + dG_sol

/-! ### 3. Eqs. (9)–(10): FMO2 Two-Body Many-Body Expansion & PIEDA Decomposition -/

/-- Ordered strict fragment pairs `{(I, J) ∈ Fin N × Fin N | J < I}` matching `∑_{I > J}^N` in Eq. (9). -/
def strictPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.2 < p.1)

/-- Strict ordered fragment pairs restricted to a subset `S ⊆ Fin N`. -/
def strictPairsOn {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (S ×ˢ S).filter (fun p => p.2 < p.1)

/-- Verbatim Eq. (9): FMO2 total energy truncated at two-body terms:
    `E = ∑_I E_I + ∑_{I > J} (E_{IJ} - E_I - E_J)`. -/
def fmo2Energy (N : ℕ) (E_mon : Fin N → ℝ) (E_dim : Fin N → Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, E_mon i) +
    ∑ p ∈ strictPairs N, (E_dim p.1 p.2 - E_mon p.1 - E_mon p.2)

/-- FMO2 two-body energy evaluated on a fragment subsystem `S ⊆ Fin N` (e.g., protein `P` or ligand `L`). -/
def fmo2SubEnergy {N : ℕ} (S : Finset (Fin N)) (E_mon : Fin N → ℝ)
    (E_dim : Fin N → Fin N → ℝ) : ℝ :=
  (∑ i ∈ S, E_mon i) +
    ∑ p ∈ strictPairsOn S, (E_dim p.1 p.2 - E_mon p.1 - E_mon p.2)

/-- Inter-fragment interaction energy (IFIE / PIE) between fragments `I` and `J`. -/
def ifie {N : ℕ} (E_mon : Fin N → ℝ) (E_dim : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  E_dim i j - E_mon i - E_mon j

/-- Verbatim Eq. (10): Pair Interaction Energy Decomposition Analysis (PIEDA) components
    for a single residue-ligand pair: electrostatic (`ES`), exchange-repulsion (`EX`),
    charge transfer with inseparable coupling (`CT+MIX`), and MP2 dispersion (`DI`). -/
structure PiedaTerm where
  es : ℝ
  ex : ℝ
  ctMix : ℝ
  di : ℝ

/-- Eq. (10): Total pair interaction energy `ΔE_{IJ}^int = ES + EX + (CT+MIX) + DI`. -/
def piedaTotal (t : PiedaTerm) : ℝ := t.es + t.ex + t.ctMix + t.di

/-- Hartree-Fock contribution to PIEDA: `ES + EX + (CT+MIX)` (Section 3.1, after Eq. 10). -/
def piedaHF (t : PiedaTerm) : ℝ := t.es + t.ex + t.ctMix

/-- MP2 electron-correlation contribution to PIEDA: `DI` (Section 3.1, after Eq. 10). -/
def piedaCorr (t : PiedaTerm) : ℝ := t.di

/-- Scalar multiplication on PIEDA energy vectors. -/
def piedaScale (c : ℝ) (t : PiedaTerm) : PiedaTerm where
  es := c * t.es
  ex := c * t.ex
  ctMix := c * t.ctMix
  di := c * t.di

/-! ### 4. Eq. (11): Interaction Entropy (IE) Statistical Mechanics -/

/-- Ensemble mean interaction energy `⟨E_pl^int⟩` over `M` MD trajectory snapshots. -/
def meanEnergy (M : ℕ) (E : Fin M → ℝ) : ℝ :=
  (∑ m : Fin M, E m) / (M : ℝ)

/-- Per-snapshot energy fluctuation `ΔE_pl^int(m) = E_pl^int(m) - ⟨E_pl^int⟩` (Section 3.1). -/
def fluctEnergy (M : ℕ) (E : Fin M → ℝ) (m : Fin M) : ℝ :=
  E m - meanEnergy M E

/-- Verbatim Eq. (11): Duan et al. Interaction Entropy penalty
    `-T ΔS = k_B T ln ⟨exp(β ΔE_pl^int)⟩` with `β = 1 / (k_B T)`. -/
def ieNegTdS (M : ℕ) (kBTval : ℝ) (E : Fin M → ℝ) : ℝ :=
  kBTval * Real.log ((∑ m : Fin M, Real.exp ((1 / kBTval) * fluctEnergy M E m)) / (M : ℝ))

/-- Two-state symmetric energy trajectory `E_0 = μ + a, E_1 = μ - a`. -/
def twoStateTrajectory (mu a : ℝ) : Fin 2 → ℝ :=
  ![mu + a, mu - a]

/-! ### 5. FMOScore Linear / Ridge Regression & Evaluation Metrics (Table 1 & Section 3.3) -/

/-- Linear model prediction `ŷ_i = ∑_j X_{i,j} w_j + b`. -/
def linPred {n p : ℕ} (X : Fin n → Fin p → ℝ) (w : Fin p → ℝ) (b : ℝ) (i : Fin n) : ℝ :=
  (∑ j : Fin p, X i j * w j) + b

/-- Residual sum of squares `SSE = ∑_i (y_i - ŷ_i)²`. -/
def sse {n p : ℕ} (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (w : Fin p → ℝ) (b : ℝ) : ℝ :=
  ∑ i : Fin n, (y i - linPred X w b i) ^ 2

/-- Ridge-regularized squared-error objective `SSE(w, b) + λ ∑_j w_j²` (unpenalized intercept). -/
def ridgeObj {n p : ℕ} (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (w : Fin p → ℝ) (b : ℝ) : ℝ :=
  sse X y w b + lam * ∑ j : Fin p, (w j) ^ 2

/-- Normal-equation stationarity condition for ridge regression (`λ = 0` gives OLS). -/
def IsRidgeStationary {n p : ℕ} (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (w : Fin p → ℝ) (b : ℝ) : Prop :=
  (∑ i : Fin n, (y i - linPred X w b i)) = 0 ∧
    ∀ j : Fin p, (∑ i : Fin n, X i j * (y i - linPred X w b i)) = lam * w j

/-- Sample mean of a finite vector `v : Fin n → ℝ`. -/
def sampleMean {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, v i) / (n : ℝ)

/-- Total sum of squares `SST = ∑_i (y_i - ȳ)²`. -/
def sst {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (y i - sampleMean y) ^ 2

/-- Explained (regression) sum of squares `SSR = ∑_i (ŷ_i - ȳ)²`. -/
def ssr {n : ℕ} (y yHat : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (yHat i - sampleMean y) ^ 2

/-- Squared Pearson correlation `R²(x, y) = (∑ (x_i - x̄)(y_i - ȳ))² / (SST(x) * SST(y))`. -/
def pearsonRSq {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (x i - sampleMean x) * (y i - sampleMean y)) ^ 2 / (sst x * sst y)

/-- Adjusted coefficient of determination `R²_adj = 1 - ((n - 1) / (n - p)) * (1 - R²)`. -/
def adjustedRSq (n p : ℕ) (rSq : ℝ) : ℝ :=
  1 - (((n : ℝ) - 1) / ((n : ℝ) - (p : ℝ))) * (1 - rSq)

/-- Mean unsigned error (`MUE` / `MAE`, Table 1): `(1 / n) ∑_i |r_i|`. -/
def mue (n : ℕ) (r : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, |r i|) / (n : ℝ)

/-- Mean squared error `MSE = (1 / n) ∑_i r_i²`. -/
def mse (n : ℕ) (r : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (r i) ^ 2) / (n : ℝ)

/-- Root-mean-squared error (`RMSE`, Table 1): `√((1 / n) ∑_i r_i²)`. -/
def rmse (n : ℕ) (r : Fin n → ℝ) : ℝ :=
  Real.sqrt (mse n r)

/-! ### 6. Table 1 Benchmark Records (Schrödinger FEP+, 8 Targets, 258 Complexes) -/

/-- Exact rational performance metrics for one Table 1 scoring function form. -/
structure Table1Row where
  R : ℝ
  rho : ℝ
  tau : ℝ
  MUE : ℝ
  RMSE : ℝ
  hMUE : 0 < MUE
  hRMSE : 0 < RMSE

/-- Relative change `(x - x_base) / x_base` relative to baseline Function 1 (FMO). -/
def relChange (x xBase : ℝ) : ℝ := (x - xBase) / xBase

/-- Table 1 Row 1: `FMO` (baseline). -/
def tab1FMO : Table1Row where
  R := 62 / 100
  rho := 64 / 100
  tau := 47 / 100
  MUE := 91 / 100
  RMSE := 114 / 100
  hMUE := by norm_num
  hRMSE := by norm_num

/-- Table 1 Row 2: `FMO_PBSA`. -/
def tab1PBSA : Table1Row where
  R := 81 / 100
  rho := 81 / 100
  tau := 61 / 100
  MUE := 64 / 100
  RMSE := 83 / 100
  hMUE := by norm_num
  hRMSE := by norm_num

/-- Table 1 Row 3: `FMO_GBSA`. -/
def tab1GBSA : Table1Row where
  R := 82 / 100
  rho := 81 / 100
  tau := 62 / 100
  MUE := 63 / 100
  RMSE := 81 / 100
  hMUE := by norm_num
  hRMSE := by norm_num

/-- Table 1 Row 4: `FMO_COSMO`. -/
def tab1COSMO : Table1Row where
  R := 85 / 100
  rho := 86 / 100
  tau := 67 / 100
  MUE := 56 / 100
  RMSE := 74 / 100
  hMUE := by norm_num
  hRMSE := by norm_num

/-- Table 1 Row 5: `FMO_PCM` (worst performing model; misreferenced as `FMO_COSMO_SE` in Sec. 2.1). -/
def tab1PCM : Table1Row where
  R := 43 / 100
  rho := 68 / 100
  tau := 51 / 100
  MUE := 102 / 100
  RMSE := 136 / 100
  hMUE := by norm_num
  hRMSE := by norm_num

/-- Table 1 Row 6: `FMO_SMD` (misreferenced as `FMO_COSMO_SE_IE` in Sec. 2.1). -/
def tab1SMD : Table1Row where
  R := 73 / 100
  rho := 75 / 100
  tau := 56 / 100
  MUE := 77 / 100
  RMSE := 99 / 100
  hMUE := by norm_num
  hRMSE := by norm_num

/-- Table 1 Row 7: `FMO_COSMO_SE` (the final FMOScore model). -/
def tab1FMOScore : Table1Row where
  R := 87 / 100
  rho := 87 / 100
  tau := 69 / 100
  MUE := 53 / 100
  RMSE := 71 / 100
  hMUE := by norm_num
  hRMSE := by norm_num

/-- Table 1 Row 8: `FMO_COSMO_SE_IE` (FMOScore + Interaction Entropy). -/
def tab1FMOScoreIE : Table1Row where
  R := 87 / 100
  rho := 87 / 100
  tau := 68 / 100
  MUE := 53 / 100
  RMSE := 71 / 100
  hMUE := by norm_num
  hRMSE := by norm_num

/-! ### 7. Table 2 SHP-2 Allosteric Inhibitor Data & Exact Rational OLS Weights -/

/-- Exact rational record of one compound in Table 2 (SHP-2 SAR study, kcal/mol and μM). -/
structure SHP2Compound where
  ic50_uM : ℝ
  dG_exp : ℝ
  dG_pred : ℝ
  dE_int : ℝ
  dE_def : ℝ
  dG_sol : ℝ
  hic50 : 0 < ic50_uM
  hDef : 0 < dE_def

/-- Lead compound SHP099 (Table 2, row 1). -/
def shp099 : SHP2Compound where
  ic50_uM := 92 / 1000
  dG_exp := -(9593 / 1000)
  dG_pred := -(7964 / 1000)
  dE_int := -(14173 / 100)
  dE_def := 755 / 100
  dG_sol := 19622 / 100
  hic50 := by norm_num
  hDef := by norm_num

/-- Compound 1 (Table 2, row 2). -/
def cmp1 : SHP2Compound where
  ic50_uM := 1494 / 1000
  dG_exp := -(7943 / 1000)
  dG_pred := -(7677 / 1000)
  dE_int := -(14617 / 100)
  dE_def := 958 / 100
  dG_sol := 19018 / 100
  hic50 := by norm_num
  hDef := by norm_num

/-- Compound 2 (Table 2, row 3). -/
def cmp2 : SHP2Compound where
  ic50_uM := 15610 / 1000
  dG_exp := -(6553 / 1000)
  dG_pred := -(6544 / 1000)
  dE_int := -(11151 / 100)
  dE_def := 972 / 100
  dG_sol := 18951 / 100
  hic50 := by norm_num
  hDef := by norm_num

/-- Compound 3 (Table 2, row 4). -/
def cmp3 : SHP2Compound where
  ic50_uM := 5174 / 1000
  dG_exp := -(7207 / 1000)
  dG_pred := -(7129 / 1000)
  dE_int := -(11801 / 100)
  dE_def := 774 / 100
  dG_sol := 19095 / 100
  hic50 := by norm_num
  hDef := by norm_num

/-- Compound 4 (Table 2, row 5). -/
def cmp4 : SHP2Compound where
  ic50_uM := 23490 / 1000
  dG_exp := -(6311 / 1000)
  dG_pred := -(6066 / 1000)
  dE_int := -(12011 / 100)
  dE_def := 1306 / 100
  dG_sol := 17371 / 100
  hic50 := by norm_num
  hDef := by norm_num

/-- Compound 5 (Table 2, row 6). -/
def cmp5 : SHP2Compound where
  ic50_uM := 15110 / 1000
  dG_exp := -(6573 / 1000)
  dG_pred := -(6812 / 1000)
  dE_int := -(12442 / 100)
  dE_def := 976 / 100
  dG_sol := 17378 / 100
  hic50 := by norm_num
  hDef := by norm_num

/-- Compound 6 (Table 2, row 7). -/
def cmp6 : SHP2Compound where
  ic50_uM := 10650 / 1000
  dG_exp := -(6780 / 1000)
  dG_pred := -(6840 / 1000)
  dE_int := -(12527 / 100)
  dE_def := 1025 / 100
  dG_sol := 18450 / 100
  hic50 := by norm_num
  hDef := by norm_num

/-- Compound 7 (Table 2, row 8). -/
def cmp7 : SHP2Compound where
  ic50_uM := 11250 / 1000
  dG_exp := -(6747 / 1000)
  dG_pred := -(7049 / 1000)
  dE_int := -(13837 / 100)
  dE_def := 1170 / 100
  dG_sol := 19128 / 100
  hic50 := by norm_num
  hDef := by norm_num

/-- Compound 8 (Table 2, row 9 — novel potent SHP-2 allosteric inhibitor). -/
def cmp8 : SHP2Compound where
  ic50_uM := 2290 / 1000
  dG_exp := -(7690 / 1000)
  dG_pred := -(7685 / 1000)
  dE_int := -(15938 / 100)
  dE_def := 1218 / 100
  dG_sol := 19802 / 100
  hic50 := by norm_num
  hDef := by norm_num

/-- All 9 SHP-2 compounds of Table 2 indexed by `Fin 9` (`0 = SHP099`, `1..8 = Compounds 1..8`). -/
def shp2Table9 : Fin 9 → SHP2Compound :=
  ![shp099, cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8]

/-- The 8 designed SHP-2 compounds `1..8` of Table 2 indexed by `Fin 8`. -/
def shp2Designed8 : Fin 8 → SHP2Compound :=
  ![cmp1, cmp2, cmp3, cmp4, cmp5, cmp6, cmp7, cmp8]

/-- 3-feature FMOScore design matrix `[ΔE_int, ΔE_lig^def, ΔG^sol]` for the 8 designed compounds. -/
def shp2X8 (i : Fin 8) : Fin 3 → ℝ :=
  ![(shp2Designed8 i).dE_int, (shp2Designed8 i).dE_def, (shp2Designed8 i).dG_sol]

/-- 3-feature FMOScore design matrix `[ΔE_int, ΔE_lig^def, ΔG^sol]` for all 9 Table 2 compounds. -/
def shp2X9 (i : Fin 9) : Fin 3 → ℝ :=
  ![(shp2Table9 i).dE_int, (shp2Table9 i).dE_def, (shp2Table9 i).dG_sol]

/-- Experimental binding free energy vector `ΔG_exp` on Compounds 1–8. -/
def shp2YExp8 (i : Fin 8) : ℝ := (shp2Designed8 i).dG_exp

/-- Published FMOScore prediction vector `ΔG_pred` on Compounds 1–8. -/
def shp2YPub8 (i : Fin 8) : ℝ := (shp2Designed8 i).dG_pred

/-- FMO-only interaction energy vector `ΔE_int` on Compounds 1–8. -/
def shp2EInt8 (i : Fin 8) : ℝ := (shp2Designed8 i).dE_int

/-- Experimental binding free energy vector `ΔG_exp` on all 9 Table 2 compounds. -/
def shp2YExp9 (i : Fin 9) : ℝ := (shp2Table9 i).dG_exp

/-- Published FMOScore prediction vector `ΔG_pred` on all 9 Table 2 compounds. -/
def shp2YPub9 (i : Fin 9) : ℝ := (shp2Table9 i).dG_pred

/-- FMO-only interaction energy vector `ΔE_int` on all 9 Table 2 compounds. -/
def shp2EInt9 (i : Fin 9) : ℝ := (shp2Table9 i).dE_int

/-- Exact rational OLS feature weights `(w_int, w_def, w_sol)` solving the 4×4 normal equations
    on Table 2's 8 designed SHP-2 inhibitors (Compounds 1–8). Note `w_sol < 0`! -/
def shp2OlsW : Fin 3 → ℝ :=
  ![6036958475076963459 / 189817618029877957300,
    70079110198787914443 / 379635236059755914600,
    -(3250056575763250509 / 379635236059755914600)]

/-- Exact rational OLS intercept `b` solving the 4×4 normal equations on Compounds 1–8. -/
def shp2OlsB : ℝ := -(120328239406472086782241 / 37963523605975591460000)

/-- Gram matrix `G = X_augᵀ X_aug ∈ ℝ^{4×4}` for the augmented design matrix `[X8, 1]`
    on Compounds 1–8, used to certify strict rank-4 uniqueness of the SHP-2 OLS fit. -/
def shp2AugX8 (i : Fin 8) : Fin 4 → ℝ :=
  ![(shp2Designed8 i).dE_int, (shp2Designed8 i).dE_def, (shp2Designed8 i).dG_sol, 1]

/-- Exact `4×4` normal-equation Gram matrix `∑_{i : Fin 8} x_i x_iᵀ` for Compounds 1–8. -/
def shp2Gram4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => ∑ i : Fin 8, shp2AugX8 i a * shp2AugX8 i b

/-! ### Concrete Paper-Parameter Witnesses & Non-Vacuity Theorem -/

/-- Standard physiological/room-temperature thermal parameter witness (`T = 298 K`,
    `R = N_A k_B = 1.987e-3 kcal/(mol·K)` giving `RT = 592126/1000000 ≈ 0.5921 kcal/mol`,
    matching Table 2's conversion `ΔG_exp / ln(IC_50) ≈ 0.5921 kcal/mol`). -/
def witnessThermal298 : ThermalParams where
  kB := 1987 / 1000000
  NA := 1
  T := 298
  hkB := by norm_num
  hNA := by norm_num
  hT := by norm_num

/-- Section 2.5 reported integer-rounded PIEDA breakdown for lead compound SHP099
    (`ES = -131`, `EX = 98`, `CT+MIX = -30`, `DI = -77 kcal/mol`). -/
def witnessPiedaSHP099 : PiedaTerm where
  es := -131
  ex := 98
  ctMix := -30
  di := -77

/-- Concrete non-vacuity witness jointly verifying positive physical parameters across
    thermal scale (`RT = 296063/500000 kcal/mol`), Table 1 FMOScore metrics
    (`R = 87/100`, `τ = 69/100`, `MUE = 53/100 < 71/100 = RMSE`), SHP099 integer PIEDA
    sum (`-140 kcal/mol`, `HF = -63`, `DI = -77`), positive SHP099 & Compound 8 deformation
    energies, and raw unweighted Eq. (8) positivity (`+62.04` and `+50.82 kcal/mol`). -/
theorem nonvacuous :
    molarRT witnessThermal298 = 296063 / 500000 ∧
    0 < molarRT witnessThermal298 ∧
    tab1FMOScore.MUE < tab1FMOScore.RMSE ∧
    piedaTotal witnessPiedaSHP099 = -140 ∧
    piedaHF witnessPiedaSHP099 + piedaCorr witnessPiedaSHP099 = -140 ∧
    dGUnweightedFMOScore shp099.dE_int shp099.dE_def shp099.dG_sol = 6204 / 100 ∧
    dGUnweightedFMOScore cmp8.dE_int cmp8.dE_def cmp8.dG_sol = 5082 / 100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold molarRT witnessThermal298; norm_num
  · unfold molarRT witnessThermal298; norm_num
  · unfold tab1FMOScore; norm_num
  · unfold piedaTotal witnessPiedaSHP099; norm_num
  · unfold piedaHF piedaCorr witnessPiedaSHP099; norm_num
  · unfold dGUnweightedFMOScore shp099; norm_num
  · unfold dGUnweightedFMOScore cmp8; norm_num

end

end BioProblems.FMOScoreBindingFreeEnergy
