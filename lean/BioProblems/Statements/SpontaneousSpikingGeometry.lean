import Mathlib

/-!
# The Geometry of Spontaneous Spiking in Neuronal Networks

Formal specification for Georgi S. Medvedev and Svitlana Zhuravytska (2012),
*Journal of Nonlinear Science* 22(5):689-725 (DOI:10.1007/s00332-012-9125-6),
`arXiv:1105.2801` (`nlin.PS, q-bio.NC`).

Anchors all 5 formal statements to exact equations, lemmas, theorems, and line ranges
in `forarxiv.tex`:
1. Single-cell cubic saddle-node potential `U(z)` (`L230`), exact Kramers barrier factorization
   `F(ξ) = (1/3)(1 + ξ)²(2 - ξ)` (`L1001`), arbitrary-`n` uncoupled `n`-cube boundary
   minimization Lemma 4.2 (`L1043-L1089`), and verbatim audit of `L241` (`2 U(√μ) = (8/3) μ^(3/2)`
   vs printed `(4/3) μ^(3/2)`) and `L1753, L1762` (`f(0) = -1 ≠ 0`, `F(1) - F(0) = 2/3 ≠ 4/3`).
2. General `n`-neuron Dirichlet coupling energy, exact weak-coupling envelope derivative
   `d/dγ|_{0} U_γ(φ(γ)) = 2 deg(vᵢ)` along any differentiable curve through `ξⁱ` (refuting
   Theorem 4.3's printed `4/3 + γ deg(vᵢ)` factor-of-2 erratum at `L1116, L1120, L1186`),
   first-order IFT stationarity cancellation along `φⁱ(γ) = -1 - γ lⁱ`, and exact 2-neuron
   border-collision bifurcation at `γ_c = 2` (`L1091-L1199`).
3. Strong-coupling corner-shift reduction Lemma 4.5 (`L1262-L1294`), Theorem 4.4 global
   synchronous minimum `z = 1_n` with strict uniqueness for `γ ≥ 2/λ₁` (`L1231-L1325`),
   `L1214` dropped `1/2` audit, and universal refutation of Remark 4.4's expander-uniformity
   claim (`L1248-L1254`) via both the grounded-Laplacian Rayleigh bound `λ₁(Lⁱ) ≤ deg(vᵢ)/(n-1)`
   and the necessary variational threshold `γ ≥ 2(n-1)/(3 deg(vᵢ))`.
4. Intermediate-coupling cluster-formation threshold Lemma 4.6 (`L1328-L1424`): exact
   single-coordinate perturbation identity, strengthened bound `γ ≥ 2 / deg(v_{i₂}) ≥ 2 / d_max`
   (fixing the proof's `y₂/y₁` index typos at `L1388-L1404`), and sharpness at `n = 2`.
5. Spanning-tree slow-fast decomposition Lemmas 5.1-5.3 (`L1466-L1640`), exact cycle-subspace
   synchronization stability `L̂ = Λ(I + Cᵀ C)` and Lemma 5.4 (`L1825-L1885`) tree, AM-HM,
   and disjoint-cycle bounds, plus complete refutation of the Section 5 errata at `L1589`,
   `L1660`, `L1677`, and `L1788-L1790` (non-symmetric `L̂` on `P₄ + chord(1,3)` with `κ = 7/3`,
   wrong signs and missing transpose in Lyapunov ODE, `δ^(3/2)` vs `δ^(1/2)` Brownian scaling,
   inverted `γ⁻¹` decay rate, and `8 γ⁻³ σ² κ` vs exact `(σ² / (2 γ)) κ` dispersion).
-/

namespace BioProblems.SpontaneousSpikingGeometry

/-! ### Core Definitions: Single-Cell and Coupled Network Potentials -/

/-- Single-cell center-manifold cubic potential `U(z) = μ z - z³/3 + (2/3) μ^(3/2)` (`L230`). -/
noncomputable def singleCellPotential (mu z : ℝ) : ℝ :=
  mu * z - z ^ 3 / 3 + (2 / 3 : ℝ) * (Real.sqrt mu) ^ 3

/-- Rescaled local Type I excitability vector field `f(ξ) = ξ² - 1` (`L974`). -/
def localField (x : ℝ) : ℝ := x ^ 2 - 1

/-- Rescaled local potential `F(ξ) = 2/3 + ξ - ξ³/3` normalized at `F(-1) = 0` (`L1001`). -/
noncomputable def localPotential (x : ℝ) : ℝ := (2 / 3 : ℝ) + x - x ^ 3 / 3

/-- Uncoupled network potential `Φ(z) = ∑ᵢ F(zᵢ)` (`L1001`). -/
noncomputable def uncoupledPotential {n : ℕ} (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, localPotential (z i)

/-- Single-neuron firing corner `ξⁱ` with `(ξⁱ)ᵢ = 1` and `(ξⁱ)ⱼ = -1` for `j ≠ i` (`L1047`). -/
def singleSpikeCorner {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then (1 : ℝ) else -1

/-- Closure of the exit hypercube `D̄ = [-2 - b, 1]ⁿ` (`L977`). -/
def inCubeClosure {n : ℕ} (b : ℝ) (z : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, -2 - b ≤ z j ∧ z j ≤ 1

/-- Firing-threshold boundary `∂⁺D = {z ∈ D̄ : ∃ i, zᵢ = 1}` (`L981`). -/
def onPosBoundary {n : ℕ} (b : ℝ) (z : Fin n → ℝ) : Prop :=
  inCubeClosure b z ∧ ∃ i : Fin n, z i = 1

/-- Full cube boundary `∂D = {z ∈ D̄ : ∃ i, zᵢ = 1 ∨ zᵢ = -2 - b}` (`L977, L1056-L1061`). -/
def onCubeBoundary {n : ℕ} (b : ℝ) (z : Fin n → ℝ) : Prop :=
  inCubeClosure b z ∧ ∃ i : Fin n, z i = 1 ∨ z i = -2 - b

/-! ### Graph Laplacian and Coupled Potential Definitions (`L255-L343, L1001`) -/

/-- Undirected nonnegative weighted graph adjacency matrix (symmetric, zero diagonal). -/
def IsUndirectedGraph {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧ (∀ i j, 0 ≤ A i j)

/-- Vertex degree `deg(vᵢ) = ∑ⱼ aᵢⱼ` (`L340`). -/
def vertexDegree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, A i j

/-- Graph Laplacian `L = D - A` (`L340`). -/
def graphLaplacian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (vertexDegree A) - A

/-- Quadratic Dirichlet energy `zᵀ L z = ∑ᵢ ∑ⱼ zᵢ Lᵢⱼ zⱼ` (`L336, L1001`). -/
def laplacianQuad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, z i * (graphLaplacian A i j * z j)

/-- Coupled network potential `U_γ(z) = (γ/2) zᵀ L z + Φ(z)` (`L1001`). -/
noncomputable def coupledPotential {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (gamma : ℝ)
    (z : Fin n → ℝ) : ℝ :=
  (gamma / 2) * laplacianQuad A z + uncoupledPotential z

/-- Gradient component `(∇U_γ(z))ⱼ = γ (L z)ⱼ - f(zⱼ)` (`L997, L1147`). -/
def coupledGrad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (gamma : ℝ)
    (z : Fin n → ℝ) (j : Fin n) : ℝ :=
  gamma * (∑ k : Fin n, graphLaplacian A j k * z k) - localField (z j)

/-- First-order weak-coupling IFT tangent curve `z_tan(γ)` on `∂ᵢ⁺D` (`L1101, L1178`). -/
def weakTangentCurve {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (gamma : ℝ) :
    Fin n → ℝ :=
  fun j => if j = i then 1 else -1 - gamma * graphLaplacian A j i

/-- Two-neuron coupled graph `K₂` adjacency matrix. -/
def twoCellAdj : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Strong-coupling rescaled potential `U^λ(z) = (1/2) zᵀ L z + λ Φ(z)` (`L1209, L1266`). -/
noncomputable def strongPotentialExact {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (z : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * laplacianQuad A z + lam * uncoupledPotential z

/-- Verbatim printed `L1214` potential `zᵀ L z + λ Φ(z)` (drops factor `1/2`). -/
noncomputable def strongPotentialPrintedL1214 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (z : Fin n → ℝ) : ℝ :=
  laplacianQuad A z + lam * uncoupledPotential z

/-- Grounded test vector `y_one(i)` with entry `0` at `i` and `1` elsewhere. -/
def groundedOnes {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  fun j => if j = i then (0 : ℝ) else 1

/-! ### Concrete 4-Neuron Unicyclic Network `P₄ + chord(1,3)` for Section 5 Audit -/

/-- Spanning-tree `P₄` coboundary matrix `H̃` (`1-2, 2-3, 3-4`). -/
def treeCoboundaryP4 : Matrix (Fin 3) (Fin 4) ℝ :=
  !![-1, 1, 0, 0; 0, -1, 1, 0; 0, 0, -1, 1]

/-- Graph Laplacian of `P₄ + chord(1, 3)` (`n = 4`, one cycle of length `|O₁| = 3`). -/
def laplacianP4Chord : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, -1, -1, 0; -1, 2, -1, 0; -1, -1, 3, -1; 0, 0, -1, 1]

/-- Reduced Laplacian `L̂` satisfying `L̂ H̃ = H̃ L` on `P₄ + chord(1, 3)` (non-symmetric!). -/
def reducedLaplacianP4Chord : Matrix (Fin 3) (Fin 3) ℝ :=
  !![3, 0, 0; 0, 3, -1; -1, -2, 2]

/-- Exact normalized stationary covariance `V₀ = L̂⁻¹ Λ` on `P₄ + chord(1, 3)` (`Tr(V₀) = 7/3`). -/
noncomputable def stationaryCovP4Chord : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(2 / 3 : ℝ), -(1 / 3 : ℝ), 0; -(1 / 3 : ℝ), (2 / 3 : ℝ), 0; 0, 0, 1]

/-! ### The 5 Formal Statements -/

/-- Statement 1: Single-cell potential normalization and `L241` factor-of-2 barrier erratum,
    exact cubic factorization of `F(ξ)`, `L1753/L1762` fixed-point and barrier audit, and
    arbitrary-`n` uncoupled cube-boundary minimization Lemma 4.2 (`L229-L243, L971-L1089, L1753-L1762`). -/
def StatementSingleCellAndUncoupledMinima : Prop :=
  (∀ mu : ℝ, 0 < mu →
    singleCellPotential mu (-Real.sqrt mu) = 0 ∧
    singleCellPotential mu (Real.sqrt mu) = (4 / 3 : ℝ) * (Real.sqrt mu) ^ 3 ∧
    2 * singleCellPotential mu (Real.sqrt mu) = (8 / 3 : ℝ) * (Real.sqrt mu) ^ 3 ∧
    2 * singleCellPotential mu (Real.sqrt mu) ≠ (4 / 3 : ℝ) * (Real.sqrt mu) ^ 3) ∧
  (∀ x : ℝ,
    localPotential x = (1 / 3 : ℝ) * (1 + x) ^ 2 * (2 - x) ∧
    HasDerivAt localPotential (-localField x) x) ∧
  (localPotential (-1) = 0 ∧ localPotential 1 = 4 / 3 ∧ localPotential (-2) = 4 / 3 ∧
    localField (-1) = 0 ∧ localPotential 1 - localPotential (-1) = 4 / 3 ∧
    localField 0 = -1 ∧ localField 0 ≠ 0 ∧
    localPotential 1 - localPotential 0 = 2 / 3 ∧ localPotential 1 - localPotential 0 ≠ 4 / 3) ∧
  (∀ b : ℝ, 0 < b → (4 / 3 : ℝ) < localPotential (-2 - b)) ∧
  (∀ (n : ℕ) (b : ℝ) (z : Fin n → ℝ), 0 < b → onCubeBoundary b z →
    (4 / 3 : ℝ) ≤ uncoupledPotential z ∧
    (∀ i : Fin n, uncoupledPotential (singleSpikeCorner i) = 4 / 3) ∧
    (uncoupledPotential z = 4 / 3 ↔ ∃ i : Fin n, z = singleSpikeCorner i))

/-- Statement 2: General `n`-neuron Dirichlet energy, exact `L1116/L1120/L1186` weak-coupling
    envelope derivative `2 deg(vᵢ)` (refuting Theorem 4.3's printed `deg(vᵢ)` factor-of-2 erratum),
    first-order IFT stationarity cancellation along `weakTangentCurve`, and exact 2-neuron
    border-collision bifurcation at `γ_c = 2` (`L1001, L1091-L1199`). -/
def StatementWeakCouplingExpansionAndExactTwoNeuron : Prop :=
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUndirectedGraph A →
    (∀ z : Fin n → ℝ,
      laplacianQuad A z = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, A i j * (z i - z j) ^ 2 ∧
      0 ≤ laplacianQuad A z) ∧
    (∀ (i : Fin n) (gamma : ℝ),
      laplacianQuad A (singleSpikeCorner i) = 4 * vertexDegree A i ∧
      coupledPotential A gamma (singleSpikeCorner i) = 4 / 3 + 2 * gamma * vertexDegree A i ∧
      (gamma ≠ 0 → vertexDegree A i ≠ 0 →
        coupledPotential A gamma (singleSpikeCorner i) ≠ 4 / 3 + gamma * vertexDegree A i)) ∧
    (∀ (i : Fin n) (phi : ℝ → (Fin n → ℝ)),
      phi 0 = singleSpikeCorner i →
      (∀ j : Fin n, DifferentiableAt ℝ (fun g => phi g j) 0) →
      HasDerivAt (fun g => coupledPotential A g (phi g)) (2 * vertexDegree A i) 0) ∧
    (∀ (i j : Fin n) (gamma : ℝ), j ≠ i →
      coupledGrad A gamma (weakTangentCurve A i gamma) j =
        gamma ^ 2 *
          ((∑ k : Fin n,
              graphLaplacian A j k * (if k = i then (0 : ℝ) else -graphLaplacian A k i)) -
            (graphLaplacian A j i) ^ 2))) ∧
  (∀ (gamma y : ℝ),
    coupledPotential twoCellAdj gamma ![1, y] =
      8 / 3 + (gamma / 2 - 1) * (1 - y) ^ 2 + (1 - y) ^ 3 / 3) ∧
  (∀ gamma : ℝ, 0 ≤ gamma → gamma < 2 →
    coupledPotential twoCellAdj gamma ![1, -1 + gamma] =
      4 / 3 + 2 * gamma - gamma ^ 2 + gamma ^ 3 / 6 ∧
    ∀ y : ℝ, y ≤ 1 →
      coupledPotential twoCellAdj gamma ![1, -1 + gamma] ≤
        coupledPotential twoCellAdj gamma ![1, y] ∧
      (coupledPotential twoCellAdj gamma ![1, y] =
        coupledPotential twoCellAdj gamma ![1, -1 + gamma] ↔ y = -1 + gamma)) ∧
  (∀ gamma : ℝ, 2 ≤ gamma →
    coupledPotential twoCellAdj gamma ![1, 1] = 8 / 3 ∧
    ∀ y : ℝ, y ≤ 1 →
      coupledPotential twoCellAdj gamma ![1, 1] ≤ coupledPotential twoCellAdj gamma ![1, y] ∧
      (coupledPotential twoCellAdj gamma ![1, y] = coupledPotential twoCellAdj gamma ![1, 1] ↔
        y = 1))

/-- Statement 3: Strong-coupling corner shift Lemma 4.5 (`L1262-L1294`), Theorem 4.4 global
    synchronous minimum with strict uniqueness for `γ ≥ 2/λ₁` (`L1231-L1325`), `L1214` dropped
    `1/2` audit, and universal refutation of Remark 4.4 (`L1248-L1254`) expander-uniformity
    claim via grounded-Laplacian Rayleigh bound and variational non-synchronization threshold. -/
def StatementStrongCouplingAndExpanderRefutation : Prop :=
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUndirectedGraph A →
    (∀ (gamma : ℝ) (z : Fin n → ℝ),
      laplacianQuad A z = laplacianQuad A (fun j => 1 - z j) ∧
      coupledPotential A gamma (fun _ => 1) = (4 / 3 : ℝ) * (n : ℝ) ∧
      (gamma ≠ 0 →
        strongPotentialExact A (1 / gamma) z = (1 / gamma) * coupledPotential A gamma z) ∧
      (∀ lam : ℝ,
        strongPotentialPrintedL1214 A lam z - strongPotentialExact A lam z =
          (1 / 2 : ℝ) * laplacianQuad A z)) ∧
    (∀ (lam1 gamma : ℝ), 0 < lam1 → 2 / lam1 ≤ gamma →
      (∀ (i : Fin n) (y : Fin n → ℝ),
        y i = 0 → lam1 * (∑ j : Fin n, (y j) ^ 2) ≤ laplacianQuad A y) →
      ∀ z : Fin n → ℝ, (∀ j : Fin n, z j ≤ 1) → (∃ i : Fin n, z i = 1) →
        coupledPotential A gamma (fun _ => 1) ≤ coupledPotential A gamma z ∧
        (coupledPotential A gamma z = coupledPotential A gamma (fun _ => 1) ↔
          z = fun _ => 1)) ∧
    (2 ≤ n → ∀ i : Fin n,
      groundedOnes i i = 0 ∧
      laplacianQuad A (groundedOnes i) = vertexDegree A i ∧
      (∑ j : Fin n, (groundedOnes i j) ^ 2) = (n : ℝ) - 1 ∧
      (∀ lam1 : ℝ,
        (∀ y : Fin n → ℝ, y i = 0 → lam1 * (∑ j : Fin n, (y j) ^ 2) ≤ laplacianQuad A y) →
        lam1 ≤ vertexDegree A i / ((n : ℝ) - 1) ∧
        (0 < lam1 → 0 < vertexDegree A i →
          2 * ((n : ℝ) - 1) / vertexDegree A i ≤ 2 / lam1)) ∧
      (∀ gamma : ℝ, 0 < vertexDegree A i →
        gamma < 2 * ((n : ℝ) - 1) / (3 * vertexDegree A i) →
        coupledPotential A gamma (singleSpikeCorner i) <
          coupledPotential A gamma (fun _ => 1))))

/-- Statement 4: Intermediate-coupling cluster-formation threshold Lemma 4.6 (`L1328-L1424`):
    exact single-coordinate perturbation identity, strengthened threshold `γ ≥ 2 / deg(v_{i₂})`
    and `γ ≥ 2 / d_max` for any global minimum on a codimension-`k ≥ 2` face, plus sharpness
    at `n = 2` (`γ = 2 = 2 / d_max`). -/
def StatementClusterFormationThreshold : Prop :=
  (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), IsUndirectedGraph A →
    (∀ (zHat : Fin n → ℝ) (i₂ : Fin n) (t : ℝ),
      zHat i₂ = 1 →
      laplacianQuad A (Function.update zHat i₂ (1 - t)) - laplacianQuad A zHat =
        vertexDegree A i₂ * t ^ 2 - 2 * t * ∑ j : Fin n, A i₂ j * (1 - zHat j)) ∧
    (∀ (zHat : Fin n → ℝ) (i₂ : Fin n) (gamma t : ℝ),
      (∀ j : Fin n, zHat j ≤ 1) → zHat i₂ = 1 → 0 ≤ gamma → 0 ≤ t →
      coupledPotential A gamma (Function.update zHat i₂ (1 - t)) -
        coupledPotential A gamma zHat ≤
        ((gamma / 2) * vertexDegree A i₂ - 1) * t ^ 2 + t ^ 3 / 3) ∧
    (∀ (b gamma : ℝ) (zHat : Fin n → ℝ) (i₁ i₂ : Fin n),
      0 < b → 0 ≤ gamma →
      onPosBoundary b zHat →
      i₁ ≠ i₂ → zHat i₁ = 1 → zHat i₂ = 1 →
      (∀ z : Fin n → ℝ, onPosBoundary b z →
        coupledPotential A gamma zHat ≤ coupledPotential A gamma z) →
      2 ≤ gamma * vertexDegree A i₂ ∧
      (∀ dMax : ℝ, 0 < dMax → (∀ j : Fin n, vertexDegree A j ≤ dMax) →
        2 / dMax ≤ gamma))) ∧
  (∀ b : ℝ, 0 < b →
    vertexDegree twoCellAdj 0 = 1 ∧ vertexDegree twoCellAdj 1 = 1 ∧
    onPosBoundary b ![1, 1] ∧
    ∀ z : Fin 2 → ℝ, onPosBoundary b z →
      coupledPotential twoCellAdj 2 ![1, 1] ≤ coupledPotential twoCellAdj 2 z)

/-- Statement 5: Spanning-tree slow-fast decomposition Lemmas 5.1-5.3 (`L1466-L1640`), exact
    cycle-subspace stability factorization `L̂ = Λ(I + Cᵀ C)` and Lemma 5.4 (`L1825-L1885`)
    tree, AM-HM, and disjoint-cycle bounds, plus complete audit of Section 5 published errata
    (`L1589, L1660, L1677, L1788-L1790`). -/
def StatementSlowFastDecompositionAndCycleStability : Prop :=
  (∀ (n m : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
      (Ht : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin m) ℝ),
    0 < n →
    L.transpose = L →
    L.mulVec (fun _ => (1 : ℝ)) = 0 →
    Ht.mulVec (fun _ => (1 : ℝ)) = 0 →
    Ht * S = 1 →
    (∀ xi : Fin m → ℝ, (∑ i : Fin n, S.mulVec xi i) = 0) →
    (∀ z : Fin n → ℝ,
      z = ((∑ i : Fin n, z i) / (n : ℝ)) • (fun _ => (1 : ℝ)) + S.mulVec (Ht.mulVec z)) →
    let Lhat := Ht * L * S
    let Lam := Ht * Ht.transpose
    (∀ (z : Fin n → ℝ) (xi : Fin m → ℝ) (eta : ℝ),
      z = eta • (fun _ => (1 : ℝ)) + S.mulVec xi ↔
        Ht.mulVec z = xi ∧ (∑ i : Fin n, z i) / (n : ℝ) = eta) ∧
    (Lhat * Ht = Ht * L ∧
      ∀ M : Matrix (Fin m) (Fin m) ℝ, M * Ht = Ht * L → M = Lhat) ∧
    (Lhat * Lam).transpose = Lhat * Lam ∧
    (∀ LhatInv : Matrix (Fin m) (Fin m) ℝ,
      Lhat * LhatInv = 1 → LhatInv * Lhat = 1 →
      let V0 := LhatInv * Lam
      V0.transpose = V0 ∧
      ∀ gamma sigma : ℝ, gamma ≠ 0 →
        let Vinf := (sigma ^ 2 / (2 * gamma)) • V0
        gamma • (Lhat * Vinf + Vinf * Lhat.transpose) = (sigma ^ 2) • Lam ∧
        Vinf.trace = (sigma ^ 2 / (2 * gamma)) * V0.trace) ∧
    (∀ (c : ℕ) (C : Matrix (Fin c) (Fin m) ℝ),
      L = Ht.transpose * (1 + C.transpose * C) * Ht →
      Lhat = Lam * (1 + C.transpose * C)) ∧
    (L = Ht.transpose * Ht → Lhat = Lam ∧ (1 : Matrix (Fin m) (Fin m) ℝ).trace = (m : ℝ)) ∧
    (∀ (eta : ℝ) (xi : Fin m → ℝ),
      (∑ i : Fin n, (localField (eta + S.mulVec xi i) - localField eta)) / (n : ℝ) =
        (∑ i : Fin n, (S.mulVec xi i) ^ 2) / (n : ℝ))) ∧
  (∀ (m : ℕ) (theta : Fin m → ℝ), 0 < m → (∀ k : Fin m, 1 ≤ theta k) →
    let mu := (∑ k : Fin m, (theta k - 1)) / (m : ℝ)
    let kappa := ∑ k : Fin m, (theta k)⁻¹
    1 / (1 + mu) ≤ kappa / (m : ℝ) ∧ kappa / (m : ℝ) ≤ 1) ∧
  (∀ (m c : ℕ) (cycLen : Fin c → ℝ) (Lmin Lmax : ℝ),
    0 < m → 0 < c → 0 < Lmin →
    (∀ k : Fin c, Lmin ≤ cycLen k ∧ cycLen k ≤ Lmax) →
    let kappa := ((m : ℝ) - (c : ℝ)) + ∑ k : Fin c, (cycLen k)⁻¹
    kappa / (m : ℝ) =
      1 - (c : ℝ) / (m : ℝ) * (1 - (1 / (c : ℝ)) * ∑ k : Fin c, (cycLen k)⁻¹) ∧
    kappa / (m : ℝ) ≤ 1 - (c : ℝ) / (m : ℝ) * (1 - 1 / Lmin) ∧
    1 - (c : ℝ) / (m : ℝ) * (1 - 1 / Lmax) ≤
      1 - (c : ℝ) / (m : ℝ) * (1 - (c : ℝ) / (∑ k : Fin c, cycLen k)) ∧
    1 - (c : ℝ) / (m : ℝ) * (1 - (c : ℝ) / (∑ k : Fin c, cycLen k)) ≤ kappa / (m : ℝ)) ∧
  (reducedLaplacianP4Chord * treeCoboundaryP4 = treeCoboundaryP4 * laplacianP4Chord ∧
    reducedLaplacianP4Chord ≠ reducedLaplacianP4Chord.transpose ∧
    reducedLaplacianP4Chord * stationaryCovP4Chord =
      treeCoboundaryP4 * treeCoboundaryP4.transpose ∧
    stationaryCovP4Chord.transpose = stationaryCovP4Chord ∧
    stationaryCovP4Chord.trace = 7 / 3 ∧
    -(reducedLaplacianP4Chord * stationaryCovP4Chord) -
      stationaryCovP4Chord * reducedLaplacianP4Chord.transpose +
      (2 : ℝ) • (treeCoboundaryP4 * treeCoboundaryP4.transpose) = 0 ∧
    reducedLaplacianP4Chord * stationaryCovP4Chord +
      stationaryCovP4Chord * reducedLaplacianP4Chord +
      (2 : ℝ) • (treeCoboundaryP4 * treeCoboundaryP4.transpose) ≠ 0 ∧
    stationaryCovP4Chord * reducedLaplacianP4Chord ≠
      stationaryCovP4Chord * reducedLaplacianP4Chord.transpose) ∧
  (∀ delta : ℝ, 0 < delta → delta < 1 →
    (Real.sqrt delta) ^ 2 = delta ∧
    (delta * Real.sqrt delta) ^ 2 = delta ^ 3 ∧
    (delta * Real.sqrt delta) ^ 2 ≠ delta) ∧
  (∀ gamma sigma kappa : ℝ, 0 < gamma → 0 < sigma → 0 < kappa →
    (8 * gamma⁻¹ ^ 3 * sigma ^ 2 * kappa) / ((sigma ^ 2 / (2 * gamma)) * kappa) =
      16 / gamma ^ 2 ∧
    (gamma ≠ 4 → 8 * gamma⁻¹ ^ 3 * sigma ^ 2 * kappa ≠ (sigma ^ 2 / (2 * gamma)) * kappa)) ∧
  (∀ a t gamma1 gamma2 : ℝ, 0 < a → 0 < t → 0 < gamma1 → gamma1 < gamma2 →
    Real.exp (-a * gamma2 * t) < Real.exp (-a * gamma1 * t) ∧
    Real.exp (-(1 / 2 : ℝ) * a * gamma1⁻¹ * t) < Real.exp (-(1 / 2 : ℝ) * a * gamma2⁻¹ * t))

theorem nonvacuous :
    ∃ mu : ℝ, 0 < mu ∧
      singleCellPotential mu (-Real.sqrt mu) = 0 ∧
      2 * singleCellPotential mu (Real.sqrt mu) = 8 / 3 := by
  refine ⟨1, by norm_num, ?_, ?_⟩ <;> simp [singleCellPotential] <;> norm_num

end BioProblems.SpontaneousSpikingGeometry
