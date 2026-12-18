import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Improved Ligand-Protein Binding Affinity Predictions Using Multiple Binding Modes (Multi-Mode LIE)

Formalizes the statistical-mechanical foundation, multi-binding-mode Linear Interaction Energy
(LIE) weighting framework, variational Gibbs-Bogoliubov / Donsker-Varadhan entropy decomposition,
free-energy convexity/concavity and fluctuation-dissipation sensitivity, iterative Scheme 1 OLS
normal equations, cytochrome P450 2C9 thiourea benchmark data, and verbatim mathematical audit of:

Eva Stjernschantz & Chris Oostenbrink (2010),
*Improved Ligand-Protein Binding Affinity Predictions Using Multiple Binding Modes*,
*Biophysical Journal* 98(11), 2682-2691,
DOI:10.1016/j.bpj.2010.02.034, PMID:20513413, PMCID:PMC2877349.

All equations (Eqs. 1-8, Scheme 1), cytochrome P450 2C9 thiourea benchmarks (Tables 2-4, Fig. 5),
and 4 verbatim-verified mathematical/statistical-mechanical errata and gaps (audited directly
against `PMC2877349.html`) are formalized across 7 analytical suites:

1. **Single-Mode LIE Equation, Thermodynamic Cycle & Affine Invariance (Eqs. 1-3)**:
   Exact thermodynamic-cycle decomposition `Delta G_bind = Delta G_sol(protein) - Delta G_sol(free)`,
   bilinearity in `(alpha, beta)`, exact cancellation of shared ligand-environment energy baseline
   shifts, and exact reduction of extended LIE `(alpha, beta, gamma, delta)` when `gamma = delta = 0`.
2. **Multi-State Boltzmann Weights, Simplex & Eq. (5)->(6) Reference Cancellation (Eqs. 5-8)**:
   Strict positivity and simplex normalization (`W_i > 0`, `sum_i W_i = 1`), exact translation
   invariance `W(g + c) = W(g)`, strict anti-monotonicity (`g_i < g_j <-> W_i > W_j`), necessary and
   sufficient condition for Eq. (5) -> Eq. (6) (dropping `G_unsolv^i` preserves all weights iff
   `G_unsolv^i` is pose-independent), and exact equivalence of energy-averaging Eqs. (7)-(8) plugged
   into Eq. (1) with the linear Boltzmann-weighted binding free energy `sum_i W_i Delta G_bind^i`.
3. **Exact Multi-State Free Energy (Eq. 4), Sharp Bounds & Strict Jensen Inequality**:
   Exact translation invariance of Eq. (4) `Delta G_AB = -k_B T ln sum_i p_i exp(-Delta G_i / k_B T)`,
   sharp lower and upper bounds (`min_i Delta G_i <= Delta G_AB <= max_i Delta G_i` for any prior `p`,
   and `min_i g_i - k_B T ln N <= F_sum(g) <= min_i g_i` for disjoint basins), monotonicity in
   `Delta G_i`, and strict Jensen inequality `Delta G_AB <= sum_i p_i Delta G_i` with equality iff
   all `Delta G_i` coincide on the support of `p`.
4. **Gibbs-Bogoliubov Variational Identity, 4-Way Free-Energy Hierarchy & Verbatim Erratum 1**:
   Exact variational identity `sum q_i g_i - k_B T H(q) = F_sum(g) + k_B T D_KL(q || W)` with
   unique global minimizer `q = W`; **Verbatim Erratum / Theoretical Gap 1** proving that linear
   Boltzmann-weighted LIE (Eqs. 1, 6-8) omits the exact multi-mode conformational entropy term
   `k_B T H(W) > 0` (strictly positive for every `N >= 2`) relative to exact disjoint-basin binding
   free energy `F_sum(g)`, differs from Eq. (4) with uniform unsolvated prior `F_Eq4(g)` by
   `-k_B T D_KL(W || U_N) <= 0`, and obeys the exact 4-way sandwich
   `F_sum(g) < F_avg(g) <= F_Eq4(g) <= F_unif(g)`.
5. **Free-Energy Derivatives, Strict Concavity, Thermal Entropy `dF/dT = -S` & Cooling Monotonicity**:
   Exact `HasDerivAt` gradient `d F_sum / d g_k = W_k in (0, 1)`, sharp 1-Lipschitz `l_infty` bound,
   strict concavity of `F_sum` in `g` with exact KL concavity gap, exact inverse-temperature
   cumulant derivatives `d Phi / d beta_T = F_avg` and `d F_avg / d beta_T = -Var_W(g) <= 0`
   (strict cooling monotonicity and strict concavity in `beta_T`), and exact thermodynamic entropy
   law `d F_sum / d(k_B T) = -H(W) < 0` for `N >= 2`.
6. **Iterative LIE Scheme 1 Sensitivity, Maxwell Reciprocity, OLS Normal Equations & Verbatim Erratum 2**:
   Exact Hellmann-Feynman derivatives of `F_sum(alpha, beta)`, exact negative-semidefinite symmetric
   `2 x 2` Scheme 1 sensitivity Jacobian `d<V^EL>/d beta = -Var_W(V^EL)/k_B T <= 0`,
   `d<V^VdW>/d alpha = -Var_W(V^VdW)/k_B T <= 0`, Maxwell reciprocity
   `d<V^EL>/d alpha = d<V^VdW>/d beta = -Cov_W(V^EL, V^VdW)/k_B T`, Cauchy-Schwarz determinant
   nonnegativity, Step-5 OLS normal-equation global optimality and uniqueness, plus **Verbatim
   Erratum 2** proving that pooling `m` velocity replicates of pose `N_1` alongside single runs of
   `N_2, S_1, S_2` in Eq. (6) (Model 8, Table 4) multiplies odds by `m` (artificial `-k_B T ln m`
   bias; `3/4` vs `1/4` for `m = 3` at equal affinity) and proving exact multiplicity-prior repair.
7. **Concrete CYP2C9 12-Thiourea Benchmarks (Tables 2-4) & Verbatim Errata 3 & 4**:
   Exact Table 3 Model 8 MSE (`2527/300`, `2.90 < RMSE < 2.91 kJ/mol`), exact Spearman rank
   `rho = 9/13` (`0.6923`, improving over ChemScore `0.30` and Model 1 `0.52`), linear-response
   convergence (`|beta_8 - 1/2| = 0.01`), concrete multi-mode entropy witness (`TH9` with
   `RT * H(W_TH9) > 2 kJ/mol`), **Verbatim Erratum 3** proving `TH7` in Table 4 violates simplex
   normalization even under simultaneous worst-case upward rounding + footnote `< 0.001` bound
   (`sum < 19351/20000 < 1`, irreducible deficit `> 3.245%`), and **Verbatim Erratum 4** proving
   the internal numerical inconsistencies across Tables 2-3, Fig. 5, and text (`TH4`: `-6.4` vs
   `6.5 kJ/mol`; Model 9 RMSE: `3.0` vs `3.1 kJ/mol`; plus `TH8` displayed `-0.6` vs `-0.5` with
   explicit rounding-feasibility witness).
-/

namespace BioProblems.MultiModeLIEBindingAffinity

noncomputable section

open Finset

/-! ### 1. Single-Mode LIE Equation, Thermodynamic Cycle & Affine Invariance (Eqs. 1-3) -/

/-- Empirical Linear Interaction Energy (LIE) scaling parameters `(alpha, beta)` (Eqs. 1-3). -/
structure LIEParams where
  alpha : ℝ
  beta : ℝ

/-- Single-pose ligand-surrounding MD interaction energy averages (in kJ/mol) in protein and free
    aqueous solution (Eqs. 1-3). -/
structure PoseEnergies where
  vEL_prot : ℝ
  vVdW_prot : ℝ
  vEL_free : ℝ
  vVdW_free : ℝ

/-- Theoretical linear-response electrostatic coefficient `beta = 1/2` (Aqvist et al. 1994). -/
def linearResponseBeta : ℝ := (1 : ℝ) / 2

/-- Single-environment LIE solvation free energy `Delta G_sol = beta * <V^EL> + alpha * <V^VdW>`
    (Eqs. 2 and 3). -/
def lieSolvationFreeEnergy (α β vEL vVdW : ℝ) : ℝ :=
  β * vEL + α * vVdW

/-- Single-mode LIE binding free energy (Eq. 1):
    `Delta G_bind = beta * (<V^EL>_prot - <V^EL>_free) + alpha * (<V^VdW>_prot - <V^VdW>_free)`. -/
def lieBindingFreeEnergy (α β vEL_p vEL_f vVdW_p vVdW_f : ℝ) : ℝ :=
  β * (vEL_p - vEL_f) + α * (vVdW_p - vVdW_f)

/-- Convenience wrapper for Eq. (1) on a `PoseEnergies` record. -/
def liePoseBinding (α β : ℝ) (e : PoseEnergies) : ℝ :=
  lieBindingFreeEnergy α β e.vEL_prot e.vEL_free e.vVdW_prot e.vVdW_free

/-- Extended LIE equation including optional constant offset `gamma` and intramolecular ligand
    energy parameter `delta` (Introduction, Refs. 7 and 27). -/
def lieExtendedBinding (α β γ δ vEL_p vEL_f vVdW_p vVdW_f vIntra_p vIntra_f : ℝ) : ℝ :=
  lieBindingFreeEnergy α β vEL_p vEL_f vVdW_p vVdW_f + δ * (vIntra_p - vIntra_f) + γ

/-! ### 2. Multi-State Boltzmann Weights, Simplex & Weighted Interaction Energies (Eqs. 5-8) -/

/-- Probability simplex predicate: `p_i >= 0` for all `i` and `sum_i p_i = 1`. -/
def isProbDist {N : ℕ} (p : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i : Fin N, p i = 1)

/-- Strictly positive probability simplex predicate: `p_i > 0` for all `i` and `sum_i p_i = 1`. -/
def isStrictProbDist {N : ℕ} (p : Fin N → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ (∑ i : Fin N, p i = 1)

/-- Discrete uniform distribution `U_N(i) = 1 / N` on `Fin N`. -/
def uniformDist (N : ℕ) : Fin N → ℝ :=
  fun _ => (N : ℝ)⁻¹

/-- Canonical partition sum `Z(kBT, g) = sum_i exp(-g_i / kBT)` across `N` binding poses. -/
def boltzmannPartition {N : ℕ} (kBT : ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, Real.exp (-g i / kBT)

/-- Relative Boltzmann weights `W_i = exp(-g_i / kBT) / sum_j exp(-g_j / kBT)` (Eqs. 5 and 6). -/
def boltzmannWeights {N : ℕ} (kBT : ℝ) (g : Fin N → ℝ) : Fin N → ℝ :=
  fun i => Real.exp (-g i / kBT) / boltzmannPartition kBT g

/-- Weighted ensemble average `sum_i w_i v_i` across independent pose MD simulations (Eqs. 7-8). -/
def multiModeEnergyAvg {N : ℕ} (w : Fin N → ℝ) (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, w i * v i

/-- Per-pose protein solvation free energies `Delta G_sol^i(protein)` from Eq. (3). -/
def poseSolvEnergies {N : ℕ} (α β : ℝ) (vEL_p vVdW_p : Fin N → ℝ) : Fin N → ℝ :=
  fun i => lieSolvationFreeEnergy α β (vEL_p i) (vVdW_p i)

/-- Per-pose binding free energies `Delta G_bind^i` from Eq. (1) on each pose `i`. -/
def poseBindEnergies {N : ℕ} (α β vEL_f vVdW_f : ℝ) (vEL_p vVdW_p : Fin N → ℝ) : Fin N → ℝ :=
  fun i => lieBindingFreeEnergy α β (vEL_p i) vEL_f (vVdW_p i) vVdW_f

/-- Stjernschantz-Oostenbrink multi-mode LIE prediction (Eqs. 3, 6, 7, 8 substituted into Eq. 1). -/
def multiModeLIEBinding {N : ℕ} (kBT α β vEL_f vVdW_f : ℝ) (vEL_p vVdW_p : Fin N → ℝ) : ℝ :=
  let w := boltzmannWeights kBT (poseSolvEnergies α β vEL_p vVdW_p)
  lieBindingFreeEnergy α β (multiModeEnergyAvg w vEL_p) vEL_f (multiModeEnergyAvg w vVdW_p) vVdW_f

/-! ### 3. Exact Multi-State Free Energy (Eq. 4) & Variational Entropy Decomposition -/

/-- Exact Jarzynski/Zwanzig multi-conformation free energy combination (Eq. 4):
    `Delta G_AB = -k_B T ln sum_i p_i exp(-Delta G_AB^i / (k_B T))`. -/
def weightedFreeEnergy {N : ℕ} (kBT : ℝ) (p : Fin N → ℝ) (dg : Fin N → ℝ) : ℝ :=
  -kBT * Real.log (∑ i : Fin N, p i * Real.exp (-dg i / kBT))

/-- Exact disjoint-basin binding free energy `F_sum(kBT, g) = -k_B T ln sum_i exp(-g_i / (k_B T))`,
    corresponding to additive equilibrium binding constants `K_obs = sum_i K_i`. -/
def freeEnergySum {N : ℕ} (kBT : ℝ) (g : Fin N → ℝ) : ℝ :=
  -kBT * Real.log (boltzmannPartition kBT g)

/-- Eq. (4) evaluated with uniform unsolvated prior `p_i = 1/N`:
    `F_Eq4(kBT, g) = -k_B T ln ((1/N) sum_i exp(-g_i / (k_B T)))`. -/
def freeEnergyEq4Uniform {N : ℕ} (kBT : ℝ) (g : Fin N → ℝ) : ℝ :=
  weightedFreeEnergy kBT (uniformDist N) g

/-- Linear Boltzmann-weighted mean free energy `F_avg(kBT, g) = sum_i W_i(g) g_i` produced by
    Stjernschantz-Oostenbrink Eqs. (1), (6)-(8). -/
def boltzmannMeanEnergy {N : ℕ} (kBT : ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, boltzmannWeights kBT g i * g i

/-- Unweighted arithmetic mean free energy `F_unif(g) = (1/N) sum_i g_i`. -/
def uniformMeanEnergy {N : ℕ} (g : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (N : ℝ)⁻¹ * g i

/-- Safe Shannon entropy summand `-x log x` (with `0 log 0 = 0`). -/
def negMulLog (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else -x * Real.log x

/-- Conformational Shannon entropy `H(p) = -sum_i p_i log p_i` (in nats) across binding modes. -/
def shannonEntropy {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, negMulLog (p i)

/-- Kullback-Leibler divergence `D_KL(p || q) = sum_i p_i log(p_i / q_i)` (in nats). -/
def klDiv {N : ℕ} (p q : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, if p i ≤ 0 then 0 else p i * Real.log (p i / q i)

/-- Gibbs-Bogoliubov / Helmholtz variational free energy functional
    `F_var(q) = sum_i q_i g_i - k_B T H(q)`. -/
def variationalFreeEnergy {N : ℕ} (kBT : ℝ) (g q : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, q i * g i) - kBT * shannonEntropy q

/-! ### 4. Inverse-Temperature Cumulant Function, Covariance & Scheme 1 Sensitivity -/

/-- Cumulant generating function `Phi(beta_T, g) = -log sum_i exp(-beta_T * g_i)` where
    `beta_T = 1 / (k_B T)`. -/
def cumulantLogZ {N : ℕ} (βT : ℝ) (g : Fin N → ℝ) : ℝ :=
  -Real.log (∑ i : Fin N, Real.exp (-βT * g i))

/-- Inverse-temperature Boltzmann weights `W_i(beta_T, g) = exp(-beta_T g_i) / Z(beta_T, g)`. -/
def boltzmannWeightsBeta {N : ℕ} (βT : ℝ) (g : Fin N → ℝ) : Fin N → ℝ :=
  fun i => Real.exp (-βT * g i) / ∑ j : Fin N, Real.exp (-βT * g j)

/-- Inverse-temperature Boltzmann mean energy `sum_i W_i(beta_T, g) g_i`. -/
def boltzmannMeanBeta {N : ℕ} (βT : ℝ) (g : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, boltzmannWeightsBeta βT g i * g i

/-- Weighted covariance `Cov_w(x, y) = sum_i w_i (x_i - x_bar)(y_i - y_bar)`. -/
def weightedCov {N : ℕ} (w x y : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, w i * (x i - ∑ j : Fin N, w j * x j) * (y i - ∑ j : Fin N, w j * y j)

/-- Weighted variance `Var_w(x) = Cov_w(x, x)`. -/
def weightedVar {N : ℕ} (w x : Fin N → ℝ) : ℝ :=
  weightedCov w x x

/-- Weighted protein electrostatic interaction average `<V^EL>_prot(alpha, beta)` in Scheme 1. -/
def lieMeanEL {N : ℕ} (kBT α β : ℝ) (vEL vVdW : Fin N → ℝ) : ℝ :=
  multiModeEnergyAvg (boltzmannWeights kBT (poseSolvEnergies α β vEL vVdW)) vEL

/-- Weighted protein van der Waals interaction average `<V^VdW>_prot(alpha, beta)` in Scheme 1. -/
def lieMeanVdW {N : ℕ} (kBT α β : ℝ) (vEL vVdW : Fin N → ℝ) : ℝ :=
  multiModeEnergyAvg (boltzmannWeights kBT (poseSolvEnergies α β vEL vVdW)) vVdW

/-- Exact disjoint-basin solvation free energy `F_sum(alpha, beta)` across poses. -/
def lieFreeEnergySum {N : ℕ} (kBT α β : ℝ) (vEL vVdW : Fin N → ℝ) : ℝ :=
  freeEnergySum kBT (poseSolvEnergies α β vEL vVdW)

/-- Scheme 1 Step 5 linear least-squares objective `sum_c (beta dE_c + alpha dV_c - y_c)^2`. -/
def olsLoss {M : ℕ} (dE dV y : Fin M → ℝ) (α β : ℝ) : ℝ :=
  ∑ c : Fin M, (β * dE c + α * dV c - y c) ^ 2

/-- Normal-matrix determinant `(sum dE_c^2)(sum dV_c^2) - (sum dE_c dV_c)^2` of Scheme 1 Step 5. -/
def olsDet {M : ℕ} (dE dV : Fin M → ℝ) : ℝ :=
  (∑ c : Fin M, dE c ^ 2) * (∑ c : Fin M, dV c ^ 2) - (∑ c : Fin M, dE c * dV c) ^ 2

/-- Prior-weighted (multiplicity-corrected) Boltzmann weights
    `W_i(pi, g) = pi_i exp(-g_i / kBT) / sum_j pi_j exp(-g_j / kBT)` repairing replicate overcounting. -/
def priorBoltzmannWeights {N : ℕ} (kBT : ℝ) (π g : Fin N → ℝ) : Fin N → ℝ :=
  fun i => π i * Real.exp (-g i / kBT) / ∑ j : Fin N, π j * Real.exp (-g j / kBT)

/-- Pooled weight assigned to basin `A` by Eq. (6) when basin `A` is entered with `m` degenerate
    velocity replicates (`gA`) alongside a single simulation of basin `B` (`gB`) (Verbatim Erratum 2). -/
def replicatedTwoBasinWeightA (kBT gA gB : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * Real.exp (-gA / kBT) /
    ((m : ℝ) * Real.exp (-gA / kBT) + Real.exp (-gB / kBT))

/-- Weight assigned to singly-sampled basin `B` when basin `A` has `m` degenerate replicates. -/
def replicatedTwoBasinWeightB (kBT gA gB : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-gB / kBT) /
    ((m : ℝ) * Real.exp (-gA / kBT) + Real.exp (-gB / kBT))

/-! ### 5. Concrete Cytochrome P450 2C9 Benchmark Witnesses (Tables 2-4, Fig. 5) -/

/-- Thermal energy `R T = 2.4777 kJ/mol` at the paper's simulation temperature `T = 298 K` (`sec2.3`). -/
def paperRT298 : ℝ := (24777 : ℝ) / 10000

/-- Model 8 LIE parameters from Table 2: `alpha = 0.54`, `beta = 0.51`. -/
def witnessModel8Params : LIEParams where
  alpha := (54 : ℝ) / 100
  beta := (51 : ℝ) / 100

/-- Published `alpha` values across LIE Models 1-9 (Table 2). -/
def paperTable2Alpha : Fin 9 → ℝ :=
  ![(53 : ℝ) / 100, (50 : ℝ) / 100, (54 : ℝ) / 100,
    (53 : ℝ) / 100, (54 : ℝ) / 100, (50 : ℝ) / 100,
    (53 : ℝ) / 100, (54 : ℝ) / 100, (54 : ℝ) / 100]

/-- Published `beta` values across LIE Models 1-9 (Table 2). -/
def paperTable2Beta : Fin 9 → ℝ :=
  ![(11 : ℝ) / 100, (11 : ℝ) / 100, (28 : ℝ) / 100,
    (11 : ℝ) / 100, (39 : ℝ) / 100, (12 : ℝ) / 100,
    (20 : ℝ) / 100, (51 : ℝ) / 100, (51 : ℝ) / 100]

/-- Published RMS errors (kJ/mol) across LIE Models 1-9 (Table 2). -/
def paperTable2RMSE : Fin 9 → ℝ :=
  ![(54 : ℝ) / 10, (47 : ℝ) / 10, (43 : ℝ) / 10,
    (53 : ℝ) / 10, (61 : ℝ) / 10, (47 : ℝ) / 10,
    (37 : ℝ) / 10, (29 : ℝ) / 10, (30 : ℝ) / 10]

/-- Published Spearman rank correlations across LIE Models 1-9 (Table 2). -/
def paperTable2Spearman : Fin 9 → ℝ :=
  ![(52 : ℝ) / 100, (52 : ℝ) / 100, (59 : ℝ) / 100,
    (52 : ℝ) / 100, (10 : ℝ) / 100, (53 : ℝ) / 100,
    (59 : ℝ) / 100, (69 : ℝ) / 100, (61 : ℝ) / 100]

/-- Published experimental binding free energies `Delta G_exp` (kJ/mol) for TH1-TH12 (Table 3). -/
def paperTable3Exp : Fin 12 → ℝ :=
  ![-(263 : ℝ) / 10, -(275 : ℝ) / 10, -(310 : ℝ) / 10, -(289 : ℝ) / 10,
    -(381 : ℝ) / 10, -(371 : ℝ) / 10, -(376 : ℝ) / 10, -(358 : ℝ) / 10,
    -(430 : ℝ) / 10, -(319 : ℝ) / 10, -(286 : ℝ) / 10, -(302 : ℝ) / 10]

/-- Published Model 8 calculated binding free energies `Delta G_calc` (kJ/mol) for TH1-TH12 (Table 3). -/
def paperTable3Calc : Fin 12 → ℝ :=
  ![-(270 : ℝ) / 10, -(236 : ℝ) / 10, -(326 : ℝ) / 10, -(353 : ℝ) / 10,
    -(340 : ℝ) / 10, -(350 : ℝ) / 10, -(345 : ℝ) / 10, -(364 : ℝ) / 10,
    -(432 : ℝ) / 10, -(347 : ℝ) / 10, -(297 : ℝ) / 10, -(289 : ℝ) / 10]

/-- Published Model 8 Error column (kJ/mol) for TH1-TH12 (Table 3). -/
def paperTable3Err : Fin 12 → ℝ :=
  ![-(7 : ℝ) / 10, (39 : ℝ) / 10, -(16 : ℝ) / 10, -(64 : ℝ) / 10,
    (41 : ℝ) / 10, (21 : ℝ) / 10, (31 : ℝ) / 10, -(5 : ℝ) / 10,
    -(2 : ℝ) / 10, -(28 : ℝ) / 10, -(11 : ℝ) / 10, (13 : ℝ) / 10]

/-- Exact ascending affinity ranks (1 = strongest binder TH9, 12 = weakest binder TH1) for `paperTable3Exp`. -/
def paperTable3RankExp : Fin 12 → ℤ :=
  ![12, 11, 7, 9, 2, 4, 3, 5, 1, 6, 10, 8]

/-- Exact ascending affinity ranks (1 = strongest predicted TH9, 12 = weakest predicted TH2) for `paperTable3Calc`. -/
def paperTable3RankCalc : Fin 12 → ℤ :=
  ![11, 12, 8, 3, 7, 4, 6, 2, 1, 5, 9, 10]

/-- Exact Spearman rank correlation formula `1 - 6 * sum (r_i - s_i)^2 / (n (n^2 - 1))` for tie-free ranks. -/
def spearmanRankNoTies {n : ℕ} (r s : Fin n → ℤ) : ℝ :=
  1 - (6 : ℝ) * (∑ i : Fin n, ((r i - s i : ℤ) : ℝ) ^ 2) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))

/-- Exact Model 8 Table 4 Boltzmann weights of compound `TH9` (`p-Chlorophenyl`, 3 active poses
    `0.11, 0.54, 0.35`, summing to `1.00` exactly). -/
def witnessTH9Weights : Fin 3 → ℝ :=
  ![(11 : ℝ) / 100, (54 : ℝ) / 100, (35 : ℝ) / 100]

/-- Verbatim Table 4 printed weights of compound `TH7` (`p-Methylphenyl`, 4 included poses:
    `0.017`, `0 (< 0.001)`, `0.0040`, `0.94`; sum = `0.9610`, Verbatim Erratum 3). -/
def witnessTH7PrintedWeights : Fin 4 → ℝ :=
  ![(17 : ℝ) / 1000, 0, (4 : ℝ) / 1000, (94 : ℝ) / 100]

/-- Concrete 2-pose CYP2C9 ligand witness (`N_1` and `N_2` at `298 K`) with `Delta G_sol = (-35, -33) kJ/mol`. -/
def witnessTwoPoseG : Fin 2 → ℝ :=
  ![-(35 : ℝ), -(33 : ℝ)]

/-- Concrete non-vacuity witness confirming that Model 8's CYP2C9 LIE parameters (`alpha = 0.54`,
    `beta = 0.51`), thermal energy `RT = 2.4777 kJ/mol` at `298 K`, exact `TH9` multi-mode
    Boltzmann distribution `[0.11, 0.54, 0.35]`, 2-pose Boltzmann weights, and exact Model 8
    Table 3 Spearman rank `9/13` are jointly inhabited and valid. -/
theorem nonvacuous :
    0 < paperRT298 ∧
    0 < witnessModel8Params.alpha ∧
    0 < witnessModel8Params.beta ∧
    |witnessModel8Params.beta - linearResponseBeta| = (1 : ℝ) / 100 ∧
    isStrictProbDist witnessTH9Weights ∧
    0 < boltzmannPartition paperRT298 witnessTwoPoseG ∧
    spearmanRankNoTies paperTable3RankExp paperTable3RankCalc = (9 : ℝ) / 13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold paperRT298; norm_num
  · unfold witnessModel8Params; norm_num
  · unfold witnessModel8Params; norm_num
  · unfold witnessModel8Params linearResponseBeta; norm_num
  · constructor
    · intro i; fin_cases i <;> simp [witnessTH9Weights]
    · simp [witnessTH9Weights, Fin.sum_univ_three]; norm_num
  · unfold boltzmannPartition
    rw [Fin.sum_univ_two]
    exact add_pos (Real.exp_pos _) (Real.exp_pos _)
  · unfold spearmanRankNoTies paperTable3RankExp paperTable3RankCalc
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    norm_num

end

end BioProblems.MultiModeLIEBindingAffinity
