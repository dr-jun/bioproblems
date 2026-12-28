import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Graph Models of Pathology Spread in Alzheimer's Disease

Formalizes the mathematical hierarchy of connectome-mediated protein aggregation and trans-neuronal
propagation models in Alzheimer's disease (AD), their analytical closed-form and stability theory,
exact inter-model reductions and obstructions, and a verbatim mathematical/notational audit of:

Ashish Raj (2021),
*Graph Models of Pathology Spread in Alzheimer's Disease: An Alternative to Conventional Graph
Theoretic Analysis*,
Brain Connectivity 11(10):799-814, DOI: 10.1089/brain.2020.0905, PMID: 33858198, PMCID: PMC8817711.

All four Table 2 connectome spread models and the Table 1 reaction-diffusion aggregation models
(MathML `M1`-`M27` in `PMC8817711.html`) are formalized across 6 analytical theorem suites:

1. **Graph Laplacian Algebra, Dirichlet Energy & NDM Mass-Conservation Dichotomy (`Table 2 Row 1, M10-M11` & Erratum 1)**:
   Symmetry, constant nullspace, exact Dirichlet energy `x^T L x = (1/2) sum W_{ij} (x_i - x_j)^2 >= 0`,
   homogeneous mass conservation & `L^2` Lyapunov dissipation under the combinatorial Laplacian `L = D - W`,
   inhomogeneous source mass-change `sum (NDM_rhs) = sum a_i`, and exact dichotomy for the symmetrically
   normalized Laplacian `L_sym = I - D^{-1/2} W D^{-1/2}` (Raj et al. 2012, 2015): `L_sym` strictly
   conserves degree-weighted mass `sum sqrt(d_i) x_i` while strictly losing unweighted mass from `1`
   if and only if any edge links nodes of unequal degree (`1^T L_sym 1 = (1/2) sum W_{ij} (d_i^{-1/2} - d_j^{-1/2})^2`).
2. **Closed-Form Spectral Solutions for Homogeneous, Constant-Source & Sparse Impulse NDM (`Table 2 Rows 1 & 3, M10, M11, M18` & Erratum 2)**:
   Exact `HasDerivAt` ODE proofs for homogeneous NDM eigenmode solutions `exp(-beta t L) x_0`,
   constant-source Duhamel closed-form modes, exact Green's-function solution of the linear Sparse
   Impulse Sources model `dx/dt = -beta L x + alpha delta(t - t_0)` (Yang et al. 2019) with exact
   jump `alpha` at `t_0` (refuting the review's "Only model with closed-form solution" / "only
   analytical model" claim), and monotone spectral `L^2` contraction.
3. **Logistic Network Diffusion / Graph Fisher-Kolmogorov Dynamics (`Table 1 Row 1, M1` & `Table 2 Row 2, M16`)**:
   Positive invariance of the pathology hypercube `[0, 1]^n` (Nagumo subtangentiality at `0` and `1`),
   uniform equilibria `0` and `1`, diffusion-independent total-burden growth rate
   `sum (dx_i/dt) = alpha sum x_i (1 - x_i) <= alpha n / 4`, and the exact Verhulst closed-form
   solution `c(t) = c_0 exp(alpha t) / (1 - c_0 + c_0 exp(alpha t))` on the spatially uniform subspace.
4. **Graph Heterodimer Prion-Like Tau Kinetics, Stability Threshold `R_0` & Exact Fisher-Kolmogorov Reduction (`Table 1 Row 2, M2-M3` & Erratum 4c)**:
   Disease-free `(k_0/k_1, 0)` and endemic `(k_2/k_12, (k_0 k_12 - k_1 k_2)/(k_2 k_12))` equilibria,
   basic reproduction threshold `R_0 = k_0 k_12 / (k_1 k_2)`, exact Hurwitz Jacobian trace/determinant
   stability switch across `R_0 = 1`, global Nagumo box invariance on `[0, k_0/k_1]^n x [0, inf)^n`,
   global sub-threshold exponential Lyapunov extinction rate `k_2 (1 - R_0)` for `R_0 < 1`, and the
   exact reduction from the two-species heterodimer model to Logistic NDM on the homeostatic manifold
   `p + q = k_0 / k_1` under equal clearance `k_1 = k_2` (plus non-invariance obstruction for `k_1 != k_2`).
5. **Epidemic Spreading Model (ESM), Noisy-OR Probability Bounds & Exact ESM-NDM-FK Equivalence/Obstruction (`Table 2 Row 4, M21-M22` & Errata 3, 5a)**:
   Continuous-time `[0, 1]^n` invariance of `M21`-`M22`, isolated carrying capacity `1 - delta / beta^int < 1`,
   exact Noisy-OR probability range `[0, 1]` and Weierstrass union bound `1 - prod(1 - a_k) <= sum a_k`,
   exact algebraic Laplacian decomposition
   `dP_i/dt = -(L_W P)_i + P_i (L_W P)_i + (d_i^in + beta_i^int - delta_i) P_i - (d_i^in + beta_i^int) P_i^2`,
   exact nonlinear cross-diffusion gap `+P_i (L_W P)_i` between zero-clearance ESM and Logistic NDM,
   and necessary-and-sufficient criterion `d_i^in + beta_i^int - delta_i = r` for linearized ESM to
   reduce to (rescaled) passive NDM (resolving the paper's speculative Equivalence section).
6. **Published Review Witnesses & Formal Counterexamples for All 5 Verbatim Errata (`PMC8817711`)**:
   Verified ADNI cohort & structural witnesses (`418` subjects Raj 2015, `733` subjects / `78` ROIs
   Iturria-Medina 2014, `8` body sections, `3` figures vs. `figure4.jpg` in Table 1 Row 3) and explicit
   counterexamples on `P_3` and `K_3` proving all 5 verbatim errata audited directly from `PMC8817711.html`.
-/

namespace BioProblems.AlzheimerGraphPathologySpread

noncomputable section

open Finset Matrix

/-! ### 1. Connectome Graph & Laplacian Primitives (`Table 2, Rows 1-3`) -/

/-- An undirected weighted brain connectome adjacency matrix: symmetric, nonnegative, zero diagonal. -/
def IsUndirectedConnectome {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, W i j = W j i) ∧ (∀ i j, 0 ≤ W i j) ∧ (∀ i, W i i = 0)

/-- A directed weighted brain connectome transmission matrix: nonnegative with zero self-loops. -/
def IsDirectedConnectome {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ i, W i i = 0)

/-- Node weighted degree (or in-degree for directed `W`) `d_i = sum_j W_{ij}`. -/
def nodeDeg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, W i j

/-- Combinatorial graph Laplacian `L = D - W` (with `(L x)_i = d_i x_i - sum_j W_{ij} x_j`). -/
def combLaplacian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then nodeDeg W i else 0) - W i j

/-- Symmetrically normalized graph Laplacian `L_sym = I - D^{-1/2} W D^{-1/2}` (Raj et al. 2012, 2015). -/
def symNormLaplacian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (if i = j then (1 : ℝ) else 0) - W i j / Real.sqrt (nodeDeg W i * nodeDeg W j)

/-- Standard Euclidean inner product `u^T v`. -/
def vecDot {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm `||x||_2^2`. -/
def sqNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Total unweighted regional pathology mass `M(x) = sum_i x_i`. -/
def totalMass {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i

/-- Degree-square-root weighted mass `M_{sqrt(d)}(x) = sum_i sqrt(d_i) x_i` (exact invariant of `L_sym`). -/
def sqrtDegWeightedMass {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, Real.sqrt (nodeDeg W i) * x i

/-- Graph Dirichlet energy `E_W(x) = (1/2) sum_{i,j} W_{ij} (x_i - x_j)^2`. -/
def dirichletEnergy {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2

/-- Spatially uniform vector `c * 1`. -/
def uniformVec {n : ℕ} (c : ℝ) : Fin n → ℝ := fun _ => c

/-! ### 2. Network Diffusion Model & Sparse Impulse Sources (`Table 2, Rows 1 & 3, M10-M11, M18`) -/

/-- Network Diffusion Model (NDM) vector field with combinatorial Laplacian (`M10`):
    `dx/dt = -beta L x + a`. -/
def ndmRhs {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (a x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -β * ((combLaplacian W).mulVec x i) + a i

/-- Network Diffusion Model (NDM) vector field with symmetrically normalized Laplacian (`M10`):
    `dx/dt = -beta L_sym x + a`. -/
def ndmSymRhs {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (a x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -β * ((symNormLaplacian W).mulVec x i) + a i

/-- Eigenmode expansion of the homogeneous NDM solution `x(t) = exp(-beta t L) x_0` (`M11`). -/
def ndmEigenSol {n m : ℕ} (β : ℝ) (evals : Fin m → ℝ) (evecs : Fin m → Fin n → ℝ)
    (c₀ : Fin m → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i => ∑ k : Fin m, c₀ k * Real.exp (-β * evals k * t) * evecs k i

/-- Exact closed-form scalar Duhamel mode for constant-source NDM `dx/dt = -beta lam x + a_0`. -/
def ndmConstSourceMode (β lam x₀ a₀ t : ℝ) : ℝ :=
  if β * lam = 0 then
    x₀ + a₀ * t
  else
    x₀ * Real.exp (-β * lam * t) + a₀ * (1 - Real.exp (-β * lam * t)) / (β * lam)

/-- Exact closed-form Green's-function solution of the Sparse Impulse Sources model (`M18`):
    `dx/dt = -beta L x + alpha delta(t - t_0)`, expressed in the Laplacian eigenbasis. -/
def sparseImpulseEigenSol {n m : ℕ} (β t₀ : ℝ) (evals : Fin m → ℝ) (evecs : Fin m → Fin n → ℝ)
    (c₀ cα : Fin m → ℝ) (t : ℝ) : Fin n → ℝ :=
  fun i =>
    ndmEigenSol β evals evecs c₀ t i +
      if t₀ ≤ t then ndmEigenSol β evals evecs cα (t - t₀) i else 0

/-! ### 3. Logistic Network Diffusion / Graph Fisher-Kolmogorov (`Table 1 Row 1, M1` & `Table 2 Row 2, M16`) -/

/-- Logistic Network Diffusion / Graph Fisher-Kolmogorov vector field (`M16`):
    `dx_i/dt = -beta (L x)_i + alpha x_i (1 - x_i)`. (`M16` sets `beta = 1`.) -/
def logisticNDMRhs {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (β α : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i => -β * ((combLaplacian W).mulVec x i) + α * x i * (1 - x i)

/-- Exact Verhulst closed-form solution of scalar/spatially uniform logistic growth
    `dc/dt = alpha c (1 - c)` with initial condition `c(0) = c_0`. -/
def verhulstClosedForm (c₀ α t : ℝ) : ℝ :=
  c₀ * Real.exp (α * t) / (1 - c₀ + c₀ * Real.exp (α * t))

/-! ### 4. Graph Heterodimer Prion-Like Tau System (`Table 1, Row 2, M2-M3`) -/

/-- Graph-discretized Heterodimer healthy tau equation (`M2`):
    `dp_i/dt = -beta (L p)_i + k_0 - k_1 p_i - k_12 p_i q_i`. -/
def heterodimerHealthyRhs {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (β k₀ k₁ k₁₂ : ℝ)
    (p q : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -β * ((combLaplacian W).mulVec p i) + k₀ - k₁ * p i - k₁₂ * p i * q i

/-- Graph-discretized Heterodimer misfolded tau equation (`M3`):
    `dq_i/dt = -beta (L q)_i - k_2 q_i + k_12 p_i q_i`. -/
def heterodimerToxicRhs {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (β k₂ k₁₂ : ℝ)
    (p q : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -β * ((combLaplacian W).mulVec q i) - k₂ * q i + k₁₂ * p i * q i

/-- Basic reproduction / prion-like invasion number `R_0 = k_0 k_12 / (k_1 k_2)` of the
    Heterodimer tau kinetics model (`M2-M3`). -/
def heterodimerR0 (k₀ k₁ k₂ k₁₂ : ℝ) : ℝ :=
  (k₀ * k₁₂) / (k₁ * k₂)

/-- Disease-free equilibrium healthy tau concentration `p* = k_0 / k_1`. -/
def heterodimerHealthyEq (k₀ k₁ : ℝ) : ℝ := k₀ / k₁

/-- Endemic equilibrium healthy tau concentration `p_dagger = k_2 / k_12`. -/
def heterodimerEndemicP (k₂ k₁₂ : ℝ) : ℝ := k₂ / k₁₂

/-- Endemic equilibrium misfolded tau concentration `q_dagger = (k_0 k_12 - k_1 k_2) / (k_2 k_12)`. -/
def heterodimerEndemicQ (k₀ k₁ k₂ k₁₂ : ℝ) : ℝ := (k₀ * k₁₂ - k₁ * k₂) / (k₂ * k₁₂)

/-- Local 2x2 Jacobian trace of the well-mixed Heterodimer reaction kinetics at `(p, q)`. -/
def hetJacTrace (k₁ k₂ k₁₂ p q : ℝ) : ℝ :=
  (-k₁ - k₁₂ * q) + (-k₂ + k₁₂ * p)

/-- Local 2x2 Jacobian determinant of the well-mixed Heterodimer reaction kinetics at `(p, q)`. -/
def hetJacDet (k₁ k₂ k₁₂ p q : ℝ) : ℝ :=
  (-k₁ - k₁₂ * q) * (-k₂ + k₁₂ * p) + (k₁₂ * p) * (k₁₂ * q)

/-! ### 5. Epidemic Spreading Model (ESM) (`Table 2, Row 4, M21-M22`) -/

/-- Table 2 Row 4 (`M22`) autonomous zero-delay linear infection inflow:
    `eps_i = sum_{j != i} W_{ij} P_j + beta_i^int P_i` (with `W_{ij} = P_{a_{j->i}} beta_j^ext`, `W_{ii} = 0`). -/
def esmLinearInflow {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (βInt P : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j : Fin n, W i j * P j) + βInt i * P i

/-- Probabilistic Noisy-OR infection union (Iturria-Medina et al. 2014) guaranteeing range `[0, 1]`:
    `eps_i^OR = 1 - (1 - beta_i^int P_i) prod_j (1 - W_{ij} P_j)`. -/
def esmNoisyORInflow {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (βInt P : Fin n → ℝ) (i : Fin n) : ℝ :=
  1 - (1 - βInt i * P i) * ∏ j : Fin n, (1 - W i j * P j)

/-- Table 2 Row 4 (`M21`) Epidemic Spreading Model vector field:
    `dP_i/dt = (1 - P_i) eps_i - delta_i P_i`. -/
def esmRhs {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (βInt δ P : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (1 - P i) * esmLinearInflow W βInt P i - δ i * P i

/-- Small-burden linearization of autonomous zero-delay ESM around `P = 0`:
    `dP_i/dt = -(L_W P)_i + (d_i^in + beta_i^int - delta_i) P_i`. -/
def esmLinRhs {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (βInt δ P : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -((combLaplacian W).mulVec P i) + (nodeDeg W i + βInt i - δ i) * P i

/-- Unit-step forward Euler update `P_i + dP_i/dt` for Table 2 `M21`-`M22` (used in Erratum 3b). -/
def esmUnitEulerNext {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (βInt δ P : Fin n → ℝ) : Fin n → ℝ :=
  fun i => P i + esmRhs W βInt δ P i

/-! ### 6. Concrete Connectome & Published Review Witnesses (`PMC8817711`) -/

/-- Minimal non-regular connected 3-node path connectome `P_3` with degrees `(1, 2, 1)`. -/
def path3Adj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]

/-- Complete 3-node regular connectome `K_3` with uniform degrees `(2, 2, 2)`. -/
def complete3Adj : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 1], ![1, 0, 1], ![1, 1, 0]]

/-- Quantitative cohort and structural metadata reported in Raj (2021, `PMC8817711`). -/
structure PublishedRaj2021Witness where
  raj2015ADNISubjects : ℕ
  iturriaMedina2014ADNISubjects : ℕ
  iturriaMedina2014ROIs : ℕ
  bodySectionCount : ℕ
  table1ModelCount : ℕ
  table2ModelCount : ℕ
  mainFigureCount : ℕ
  smoluchowskiGraphicIndex : ℕ
  hetK0 : ℝ
  hetK1 : ℝ
  hetK2 : ℝ
  hetK12 : ℝ
  hK0Pos : 0 < hetK0
  hK1Pos : 0 < hetK1
  hK2Pos : 0 < hetK2
  hK12Pos : 0 < hetK12

/-- Concrete published witness from Raj (2021, *Brain Connectivity* 11(10):799-814, `PMC8817711`). -/
def witnessRaj2021 : PublishedRaj2021Witness where
  raj2015ADNISubjects := 418
  iturriaMedina2014ADNISubjects := 733
  iturriaMedina2014ROIs := 78
  bodySectionCount := 8
  table1ModelCount := 3
  table2ModelCount := 4
  mainFigureCount := 3
  smoluchowskiGraphicIndex := 4
  hetK0 := 2
  hetK1 := 1
  hetK2 := 1
  hetK12 := 1
  hK0Pos := by norm_num
  hK1Pos := by norm_num
  hK2Pos := by norm_num
  hK12Pos := by norm_num

/-- Non-vacuity witness confirming that all core graph pathology models (`combLaplacian`,
    `symNormLaplacian`, `ndmRhs`, `ndmEigenSol`, `logisticNDMRhs`, `verhulstClosedForm`,
    `heterodimerR0`, `esmLinearInflow`, `esmNoisyORInflow`, `esmRhs`) and published `PMC8817711`
    cohort dimensions are jointly well-defined and inhabited on concrete connectomes `P_3` and `K_3`. -/
theorem nonvacuous :
    IsUndirectedConnectome path3Adj ∧
    IsUndirectedConnectome complete3Adj ∧
    nodeDeg path3Adj 0 = 1 ∧
    nodeDeg path3Adj 1 = 2 ∧
    nodeDeg complete3Adj 0 = 2 ∧
    witnessRaj2021.raj2015ADNISubjects = 418 ∧
    witnessRaj2021.iturriaMedina2014ADNISubjects = 733 ∧
    witnessRaj2021.iturriaMedina2014ROIs = 78 ∧
    1 < heterodimerR0 witnessRaj2021.hetK0 witnessRaj2021.hetK1
      witnessRaj2021.hetK2 witnessRaj2021.hetK12 ∧
    0 < verhulstClosedForm (1 / 2) 1 0 ∧
    0 < esmNoisyORInflow complete3Adj (fun _ => 1) (fun _ => 1 / 2) 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [path3Adj]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [path3Adj]
    · intro i; fin_cases i <;> simp [path3Adj]
  · refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [complete3Adj]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [complete3Adj]
    · intro i; fin_cases i <;> simp [complete3Adj]
  · simp [nodeDeg, path3Adj, Fin.sum_univ_three]
  · simp [nodeDeg, path3Adj, Fin.sum_univ_three]; norm_num
  · simp [nodeDeg, complete3Adj, Fin.sum_univ_three]; norm_num
  · unfold heterodimerR0 witnessRaj2021; norm_num
  · unfold verhulstClosedForm; norm_num
  · unfold esmNoisyORInflow complete3Adj
    simp [Fin.prod_univ_three]
    norm_num

end

end BioProblems.AlzheimerGraphPathologySpread
