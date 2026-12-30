import Mathlib

/-!
# Stability Through Plasticity: Finding Robust Memories Through Representational Drift

Formal specification for Maanasa Natrajan and James E. Fitzgerald (2025),
*Proceedings of the National Academy of Sciences of the United States of America*
122:e2500077122 (DOI:10.1073/pnas.2500077122, PMID:41201824, PMC12625983).

Encodes:
1. Two-layer bounded-ReLU (clipped-threshold-linear) memory network `z = W Phi_alpha(U x + b)`
   (Eqs. `[1]`-`[3]`), `eta = U X_ext` basis transformation (Eqs. `[4]`-`[6]`), exact global
   readout invariance under restricted manifold drift (Eq. `[7]`), exact maximal threshold-
   clamping rescaling factor `tau*(v, d)` with boundary-contact maximality (Fig. 3G-H), and
   local solution-manifold dimension conservation `N_y N_x - P N_z` vs. the `+N_z` jump at
   discrete all-disengaged readouts.
2. Targeted neural allocation and exact zero-interference continual learning in `eta`-coordinates,
   disengaged local-optimum trapping vs. center-allocated exact one-step / geometric squared-error
   convergence, exact physical `U`-space cross-memory interference (Eq. `[9]`), the orthogonal-
   input collapse theorem, and the Fig. 4 dense-vs-sparse toy-network witness.
3. Verbatim audit of published errata in Natrajan & Fitzgerald (2025):
   - Display Eq. `[10]` (`id="eqn10"`) & companion `i296` after Eq. `[9]`: prints
     `d J_2 / d eta_{i,2} = 2 J_2 w_i Phi'_{eta_{i,2}}` (missing the square on `J_2`), proven
     via Mathlib `HasDerivAt` with Fig. 4 counterexamples and a chain-rule sign-reversal
     loss-increase counterexample;
   - Inline engaged-drift formula `id="i186"`-`i187`: puts a spurious neuron index `i` on the
     kernel mode amplitude `delta eta_{i,mu}^{E,j}`, breaking `ker(W^mu)` invariance (explicit
     Fig. 4 counterexample with `Delta z = 1 / sqrt(2) > 0` and variance `s^2 > 0`);
   - Inline variance-scaling formula `id="i154"`-`i156`: proves exact per-mode norm-variance and
     trace conservation `sum_j Var(delta U_{i,j}) = N_x sigma^2` and orthogonal isotropy, while
     refuting literal entrywise equal variance on the Fig. 4 matrix (`13/10` vs. `7/10` `sigma^2`);
     and notes the Eq. `[1]` text erratum describing bias `b` as an `N_x`-vector rather than `N_y`.
4. Entropic volume concentration and sparsity bias: exact `intervalIntegral` radial moments of
   the `N_x`-ball of radius `U_max` (`E[||u||] = N_x/(N_x+1) U_max`, shell concentration),
   exact 2-neuron Euclidean-disk sparse-vs-dense crossover `R_* = sqrt(3/2) z`, and general
   `N_y`-neuron `k`-engaged stratum volume `V(N_y, k; R, z)` with exact large-`R` sparsity
   dominance, small-`R` density reversal, and thermodynamic susceptibility identity
   `d/dR E_R[k] = -Var_R(k) / R < 0`.
5. Exact analytical learnability-robustness trade-off and dynamic resolution: exact small-
   perturbation readout error `Delta z = sum_{j in E} w_j Delta v_j`, global finite-perturbation
   subthreshold/suprathreshold margin bound `|Phi_alpha(v + dv) - Phi_alpha(v)| <= max(|dv| - delta, 0)`,
   normalized drift-robustness gain `1 - sqrt(f_post / f_pre)`, exact static conservation law
   `sigma_U^2 L(E) = 4 J^2 V(E)` precluding simultaneous static optimality, and exact two-stage
   dynamic resolution via allocation + drift in `eta`-coordinates.
-/

namespace BioProblems.RepresentationalDriftRobustMemory

/-- Clipped-threshold-linear activation function `Phi_alpha(v)` (Eq. `[2]`, `id="eqn2"`). -/
noncomputable def clippedReLU (α v : ℝ) : ℝ :=
  if v ≤ 0 then 0 else if v < α then v else α

/-- Piecewise derivative `Phi'_alpha(v)` on the engaged interior `(0, alpha)` (Eqs. `[9]`-`[10]`). -/
noncomputable def clippedReLUDeriv (α v : ℝ) : ℝ :=
  if 0 < v ∧ v < α then 1 else 0

/-- Single-pattern network readout `z = W Phi_alpha(U x + b)` (Eq. `[1]`, with corrected `b : Fin Ny -> R`). -/
noncomputable def networkReadout {Nx Ny Nz : ℕ} (α : ℝ)
    (W : Matrix (Fin Nz) (Fin Ny) ℝ) (U : Matrix (Fin Ny) (Fin Nx) ℝ)
    (b : Fin Ny → ℝ) (x : Fin Nx → ℝ) : Fin Nz → ℝ :=
  fun i => ∑ j : Fin Ny, W i j * clippedReLU α ((∑ k : Fin Nx, U j k * x k) + b j)

/-- Multi-pattern batch readout `Z = W Phi_alpha(U X + B)` across `P` conditions (Eq. `[3]`). -/
noncomputable def batchReadout {Nx Ny Nz P : ℕ} (α : ℝ)
    (W : Matrix (Fin Nz) (Fin Ny) ℝ) (U : Matrix (Fin Ny) (Fin Nx) ℝ)
    (X : Matrix (Fin Nx) (Fin P) ℝ) (b : Fin Ny → ℝ) : Matrix (Fin Nz) (Fin P) ℝ :=
  fun i μ => ∑ j : Fin Ny, W i j * clippedReLU α ((U * X) j μ + b j)

/-- Multi-pattern readout in `eta`-coordinates `Z_{i,mu} = sum_j W_{i,j} Phi_alpha(eta_{j,mu} + b_j)` (Eq. `[5]`). -/
noncomputable def etaReadout {Nx Ny Nz P : ℕ} (hP : P ≤ Nx) (α : ℝ)
    (W : Matrix (Fin Nz) (Fin Ny) ℝ) (η : Matrix (Fin Ny) (Fin Nx) ℝ)
    (b : Fin Ny → ℝ) : Matrix (Fin Nz) (Fin P) ℝ :=
  fun i μ => ∑ j : Fin Ny, W i j * clippedReLU α (η j (Fin.castLE hP μ) + b j)

/-- Full-rank extended input basis `X_ext` whose first `P` columns equal `X` (Eqs. `[4]`-`[6]`). -/
def IsExtendedBasis {Nx P : ℕ} (hP : P ≤ Nx)
    (X : Matrix (Fin Nx) (Fin P) ℝ)
    (Xext XextInv : Matrix (Fin Nx) (Fin Nx) ℝ) : Prop :=
  Xext * XextInv = 1 ∧ XextInv * Xext = 1 ∧
  ∀ (k : Fin Nx) (μ : Fin P), Xext k (Fin.castLE hP μ) = X k μ

/-- Disjoint covering partition of `Fin Ny` into inactive `I`, saturated `S`, and engaged `E` neurons. -/
def IsNeuronPartition {Ny : ℕ} (I S E : Finset (Fin Ny)) : Prop :=
  Disjoint I S ∧ Disjoint I E ∧ Disjoint S E ∧ I ∪ S ∪ E = Finset.univ

/-- Restricted manifold drift step `delta eta` obeying all four branches of Eq. `[7]`
    with corrected `ker(W^mu)` invariance on engaged neurons. -/
def IsRestrictedDriftStep {Nx Ny Nz P : ℕ} (hP : P ≤ Nx) (α : ℝ)
    (W : Matrix (Fin Nz) (Fin Ny) ℝ) (b : Fin Ny → ℝ)
    (η δη : Matrix (Fin Ny) (Fin Nx) ℝ) : Prop :=
  ∀ μ : Fin P,
    ∃ I S E : Finset (Fin Ny),
      IsNeuronPartition I S E ∧
      (∀ j ∈ I, η j (Fin.castLE hP μ) + b j ≤ 0 ∧
                η j (Fin.castLE hP μ) + δη j (Fin.castLE hP μ) + b j ≤ 0) ∧
      (∀ j ∈ S, α ≤ η j (Fin.castLE hP μ) + b j ∧
                α ≤ η j (Fin.castLE hP μ) + δη j (Fin.castLE hP μ) + b j) ∧
      (∀ j ∈ E, 0 ≤ η j (Fin.castLE hP μ) + b j ∧ η j (Fin.castLE hP μ) + b j ≤ α ∧
                0 ≤ η j (Fin.castLE hP μ) + δη j (Fin.castLE hP μ) + b j ∧
                η j (Fin.castLE hP μ) + δη j (Fin.castLE hP μ) + b j ≤ α) ∧
      (∀ r : Fin Nz, ∑ j ∈ E, W r j * δη j (Fin.castLE hP μ) = 0)

/-- Single-neuron threshold-hitting step size along direction `d_i` from `v_i in [0, alpha]`. -/
noncomputable def neuronHitStep (α vi di : ℝ) : ℝ :=
  if di < 0 then vi / (-di) else if 0 < di then (α - vi) / di else 1

/-- Exact maximal rescaling factor `tau*(v, d) in [0, 1]` keeping all engaged neurons in `[0, alpha]` (Fig. 3H). -/
noncomputable def engagedMaxStep {Ny : ℕ} (α : ℝ) (E : Finset (Fin Ny))
    (v d : Fin Ny → ℝ) : ℝ :=
  E.fold min (1 : ℝ) (fun i => neuronHitStep α (v i) (d i))

/-- Replace only column `nu` of the `eta` coordinate matrix (targeted allocation / `eta`-learning). -/
def etaColumnReplace {Ny Nx : ℕ} (η : Matrix (Fin Ny) (Fin Nx) ℝ)
    (ν : Fin Nx) (col : Fin Ny → ℝ) : Matrix (Fin Ny) (Fin Nx) ℝ :=
  fun i μ => if μ = ν then col i else η i μ

/-- Signed scalar readout residual `J = sum_i w_i Phi_alpha(v_i + b_i) - z` (`N_z = 1`, `id="i295"`). -/
noncomputable def scalarResidual {Ny : ℕ} (α : ℝ) (w b v : Fin Ny → ℝ) (z : ℝ) : ℝ :=
  (∑ i : Fin Ny, w i * clippedReLU α (v i + b i)) - z

/-- Corrected `eta`-coordinate gradient descent step for squared error `J^2` (Eq. `[10]` corrected). -/
noncomputable def etaGradStep {Ny : ℕ} (α lam : ℝ) (w b v : Fin Ny → ℝ) (z : ℝ) : Fin Ny → ℝ :=
  fun i => v i - lam * (2 * scalarResidual α w b v z * w i * clippedReLUDeriv α (v i + b i))

/-- Physical `U`-space gradient descent weight update `Delta U` for squared error `J^2` (Eq. `[9]`). -/
noncomputable def uGradDelta {Nx Ny : ℕ} (α lam : ℝ) (w b : Fin Ny → ℝ)
    (U : Matrix (Fin Ny) (Fin Nx) ℝ) (x : Fin Nx → ℝ) (z : ℝ) : Matrix (Fin Ny) (Fin Nx) ℝ :=
  fun i j =>
    -lam * (2 * scalarResidual α w b (U.mulVec x) z *
      w i * clippedReLUDeriv α ((U.mulVec x) i + b i) * x j)

/-- Fig. 4 toy input matrix `X = [[1, -1/2], [-1, 1]]` (`x_1 = (1, -1)`, `x_2 = (-1/2, 1)`). -/
noncomputable def fig4InputMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -(1 / 2 : ℝ); -1, 1]

/-- Exact inverse `X^{-1} = [[2, 1], [2, 2]]` of the Fig. 4 input matrix. -/
def fig4InputInv : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2, 1; 2, 2]

/-- Two-neuron scalar residual `J_2(eta_1, eta_2) = w_1 Phi_alpha(eta_1) + w_2 Phi_alpha(eta_2) - z_2`. -/
noncomputable def toyResidual2 (α w1 w2 z2 η1 η2 : ℝ) : ℝ :=
  w1 * clippedReLU α η1 + w2 * clippedReLU α η2 - z2

/-- Exact partial derivative `d J_2 / d eta_1 = w_1 Phi'_alpha(eta_1)`. -/
noncomputable def eq10ExactDerivJ2 (α w1 η1 : ℝ) : ℝ :=
  w1 * clippedReLUDeriv α η1

/-- Exact squared-error partial derivative `d (J_2)^2 / d eta_1 = 2 J_2 w_1 Phi'_alpha(eta_1)`. -/
noncomputable def eq10ExactDerivJ2Sq (α w1 w2 z2 η1 η2 : ℝ) : ℝ :=
  2 * toyResidual2 α w1 w2 z2 η1 η2 * w1 * clippedReLUDeriv α η1

/-- Verbatim printed RHS of `d J_2 / d eta_1` in Display Eq. `[10]` (`id="eqn10"`, `me10`),
    which erroneously equals `2 J_2 w_1 Phi'_alpha(eta_1)` (missing the square on `J_2`). -/
noncomputable def eq10PrintedDerivJ2 (α w1 w2 z2 η1 η2 : ℝ) : ℝ :=
  2 * toyResidual2 α w1 w2 z2 η1 η2 * w1 * clippedReLUDeriv α η1

/-- Corrected engaged-subspace drift step with neuron-independent mode amplitudes `c_j` (`ker W^mu`). -/
def driftEngagedExact {Ny M : ℕ} (k : Fin Ny → Fin M → ℝ) (c : Fin M → ℝ) : Fin Ny → ℝ :=
  fun i => ∑ j : Fin M, c j * k i j

/-- Verbatim printed engaged-subspace drift step (`id="i186"`-`i187`) with spurious neuron index `i`
    on the mode amplitudes `c_{i,j} = delta eta_{i,mu}^{E,j}`. -/
def driftEngagedPrintedI186 {Ny M : ℕ} (k : Fin Ny → Fin M → ℝ) (c : Fin Ny → Fin M → ℝ) :
    Fin Ny → ℝ :=
  fun i => ∑ j : Fin M, c i j * k i j

/-- Squared row Euclidean norm `sigma_{s,mu}^2 = sum_j (X_ext^{-1})_{mu,j}^2` (`id="i156"`). -/
def etaWeightScaleSq {Nx : ℕ} (M : Matrix (Fin Nx) (Fin Nx) ℝ) (μ : Fin Nx) : ℝ :=
  ∑ j : Fin Nx, (M μ j) ^ 2

/-- Induced physical weight entry variance `Var(delta U_{i,j})` under independent `eta`-steps
    `delta eta_{i,mu} ~ N(0, sigma / sigma_{s,mu})` (`id="i154"`-`i156`). -/
noncomputable def inducedWeightEntryVar {Nx : ℕ} (σ : ℝ)
    (M : Matrix (Fin Nx) (Fin Nx) ℝ) (j : Fin Nx) : ℝ :=
  ∑ μ : Fin Nx, (σ ^ 2 / etaWeightScaleSq M μ) * (M μ j) ^ 2

/-- Radial probability density `p(r) = n r^{n-1} / R^n` of a uniform point in the `n`-ball of radius `R`. -/
noncomputable def ballRadialPDF (n : ℕ) (R r : ℝ) : ℝ :=
  (n : ℝ) * r ^ (n - 1) / R ^ n

/-- Arc length `sqrt(2) z` of the densely engaged (`E = 2`) segment in the 2-neuron manifold (Fig. 4). -/
noncomputable def diskDenseLen (z : ℝ) : ℝ :=
  Real.sqrt 2 * z

/-- Combined arc length `2 sqrt(R^2 - z^2)` of the two sparsely engaged (`E = 1`) rays inside disk `||eta|| <= R`. -/
noncomputable def diskSparseLen (R z : ℝ) : ℝ :=
  2 * Real.sqrt (R ^ 2 - z ^ 2)

/-- Exact `(N_y - 1)`-dimensional Hausdorff volume of the `k`-engaged solution stratum for
    `w = (1,...,1)`, `b = 0`, `0 < z < alpha < R`, and box current bound `|eta_i| <= R`. -/
noncomputable def stratumVol (Ny k : ℕ) (R z : ℝ) : ℝ :=
  (Nat.choose Ny k : ℝ) * Real.sqrt (k : ℝ) / (Nat.factorial (k - 1) : ℝ) *
    z ^ (k - 1) * R ^ (Ny - k)

/-- Total `(N_y - 1)`-dimensional solution-manifold volume summed over engaged counts `k = 1..N_y`. -/
noncomputable def totalManifoldVol (Ny : ℕ) (R z : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 Ny, stratumVol Ny k R z

/-- Entropically expected number of engaged neurons `E_R[k]` under uniform manifold measure. -/
noncomputable def expectedEngagedCount (Ny : ℕ) (R z : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 Ny, (k : ℝ) * stratumVol Ny k R z) / totalManifoldVol Ny R z

/-- Variance `Var_R(k)` of the engaged neuron count under uniform manifold measure. -/
noncomputable def varianceEngagedCount (Ny : ℕ) (R z : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 Ny,
      ((k : ℝ) - expectedEngagedCount Ny R z) ^ 2 * stratumVol Ny k R z) /
    totalManifoldVol Ny R z

/-- Engaged readout power `G(E) = sum_{j in E} w_j^2`. -/
def engagedReadoutPower {Ny : ℕ} (w : Fin Ny → ℝ) (E : Finset (Fin Ny)) : ℝ :=
  ∑ j ∈ E, (w j) ^ 2

/-- Small-perturbation readout MSE `sigma_U^2 ||x||_2^2 G(E)` under isotropic weight noise (SI Appendix 2C). -/
def pertReadoutMSE {Nx Ny : ℕ} (σU : ℝ) (w : Fin Ny → ℝ) (x : Fin Nx → ℝ)
    (E : Finset (Fin Ny)) : ℝ :=
  σU ^ 2 * (∑ k : Fin Nx, (x k) ^ 2) * engagedReadoutPower w E

/-- Squared Frobenius gradient norm `||grad_U (J^2)||_F^2 = 4 J^2 ||x||_2^2 G(E)` (learnability capacity). -/
def learnabilityGradSq {Nx Ny : ℕ} (J : ℝ) (w : Fin Ny → ℝ) (x : Fin Nx → ℝ)
    (E : Finset (Fin Ny)) : ℝ :=
  4 * J ^ 2 * (∑ k : Fin Nx, (x k) ^ 2) * engagedReadoutPower w E

/-- Normalized RMS drift-robustness gain `1 - sqrt(f_post / f_pre)` (Fig. 6D, Fig. 7C). -/
noncomputable def normalizedDriftRobustness (fPre fPost : ℝ) : ℝ :=
  1 - Real.sqrt (fPost / fPre)

/-- Statement 1: Clipped-ReLU exact properties (Eq. `[2]`), `eta = U X_ext` bijection and
    readout reduction (Eqs. `[3]`-`[6]`), exact global readout invariance under restricted
    manifold drift (Eq. `[7]`), exact maximal threshold-clamping step `tau*(v, d)` with
    boundary-contact maximality (Fig. 3G-H), and exact local solution-manifold dimension
    conservation `N_y N_x - P N_z` vs. the `+N_z` all-disengaged jump. -/
def StatementEtaBasisAndRestrictedDriftInvariance : Prop :=
  (∀ α u v : ℝ, 0 < α →
    clippedReLU α v = min (max v 0) α ∧
    0 ≤ clippedReLU α v ∧ clippedReLU α v ≤ α ∧
    (u ≤ v → clippedReLU α u ≤ clippedReLU α v) ∧
    |clippedReLU α u - clippedReLU α v| ≤ |u - v|) ∧
  (∀ (Nx Ny Nz P : ℕ) (hP : P ≤ Nx) (α : ℝ)
      (W : Matrix (Fin Nz) (Fin Ny) ℝ) (U : Matrix (Fin Ny) (Fin Nx) ℝ)
      (X : Matrix (Fin Nx) (Fin P) ℝ) (Xext XextInv : Matrix (Fin Nx) (Fin Nx) ℝ)
      (b : Fin Ny → ℝ),
    IsExtendedBasis hP X Xext XextInv →
    (U * Xext) * XextInv = U ∧
    batchReadout α W U X b = etaReadout hP α W (U * Xext) b) ∧
  (∀ (Nx Ny Nz P : ℕ) (hP : P ≤ Nx) (α : ℝ)
      (W : Matrix (Fin Nz) (Fin Ny) ℝ) (b : Fin Ny → ℝ)
      (η δη : Matrix (Fin Ny) (Fin Nx) ℝ),
    0 < α →
    IsRestrictedDriftStep hP α W b η δη →
    etaReadout hP α W (η + δη) b = etaReadout hP α W η b) ∧
  (∀ (Ny Nz : ℕ) (α : ℝ) (W : Matrix (Fin Nz) (Fin Ny) ℝ)
      (E : Finset (Fin Ny)) (v d : Fin Ny → ℝ),
    0 < α →
    (∀ i ∈ E, 0 ≤ v i ∧ v i ≤ α) →
    (∀ r : Fin Nz, ∑ i ∈ E, W r i * d i = 0) →
    let τ := engagedMaxStep α E v d
    0 ≤ τ ∧ τ ≤ 1 ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ τ →
      (∀ i ∈ E, 0 ≤ v i + t * d i ∧ v i + t * d i ≤ α) ∧
      (∀ r : Fin Nz, ∑ i ∈ E, W r i * (t * d i) = 0)) ∧
    (τ < 1 →
      (∃ i ∈ E, v i + τ * d i = 0 ∨ v i + τ * d i = α) ∧
      (∀ t : ℝ, τ < t → ∃ i ∈ E, v i + t * d i < 0 ∨ α < v i + t * d i))) ∧
  (∀ (Nx Ny Nz P : ℕ) (I S E : Fin P → Finset (Fin Ny)),
    P ≤ Nx →
    (∀ μ, IsNeuronPartition (I μ) (S μ) (E μ)) →
    (∀ μ, Nz ≤ (E μ).card) →
    Ny * (Nx - P) + ∑ μ : Fin P, ((I μ).card + (S μ).card + ((E μ).card - Nz)) =
      Ny * Nx - P * Nz) ∧
  (∀ (Ny Nz : ℕ) (I S : Finset (Fin Ny)),
    Nz ≤ Ny → IsNeuronPartition I S ∅ →
    I.card + S.card = (Ny - Nz) + Nz)

/-- Statement 2: Targeted allocation and zero-interference continual learning in `eta`-coordinates,
    disengaged local-optimum trapping vs. center-allocated exact squared-error contraction and
    one-step convergence, physical `U`-space cross-memory interference (Eq. `[9]`), the
    orthogonal-input collapse theorem, and the Fig. 4 dense-vs-sparse toy-network witness. -/
def StatementAllocationZeroInterferenceAndOrthogonality : Prop :=
  (∀ (Nx Ny Nz P : ℕ) (hP : P ≤ Nx) (α : ℝ)
      (W : Matrix (Fin Nz) (Fin Ny) ℝ) (U : Matrix (Fin Ny) (Fin Nx) ℝ)
      (X : Matrix (Fin Nx) (Fin P) ℝ) (Xext XextInv : Matrix (Fin Nx) (Fin Nx) ℝ)
      (b : Fin Ny → ℝ) (ν : Fin P) (col : Fin Ny → ℝ),
    IsExtendedBasis hP X Xext XextInv →
    let η' := etaColumnReplace (U * Xext) (Fin.castLE hP ν) col
    let U' := η' * XextInv
    ∀ μ : Fin P, μ ≠ ν →
      (∀ j : Fin Ny, (U' * X) j μ = (U * X) j μ) ∧
      (∀ i : Fin Nz, batchReadout α W U' X b i μ = batchReadout α W U X b i μ)) ∧
  (∀ (Ny : ℕ) (α lam z : ℝ) (w b v : Fin Ny → ℝ),
    0 < α →
    (∀ i : Fin Ny, v i + b i ≤ 0 ∨ α ≤ v i + b i) →
    etaGradStep α lam w b v z = v) ∧
  (∀ (Ny : ℕ) (α lam z : ℝ) (w b : Fin Ny → ℝ),
    0 < α →
    let v0 : Fin Ny → ℝ := fun i => α / 2 - b i
    let J0 := scalarResidual α w b v0 z
    let SW := ∑ i : Fin Ny, (w i) ^ 2
    let v1 := etaGradStep α lam w b v0 z
    (∀ i : Fin Ny, 0 < α / 2 - 2 * lam * J0 * w i ∧ α / 2 - 2 * lam * J0 * w i < α) →
    scalarResidual α w b v1 z = (1 - 2 * lam * SW) * J0 ∧
    (scalarResidual α w b v1 z) ^ 2 = (1 - 2 * lam * SW) ^ 2 * J0 ^ 2 ∧
    (0 < SW → J0 ≠ 0 → 0 < lam → lam < 1 / SW →
      (scalarResidual α w b v1 z) ^ 2 < J0 ^ 2) ∧
    (0 < SW → lam = 1 / (2 * SW) → scalarResidual α w b v1 z = 0)) ∧
  (∀ (Nx Ny : ℕ) (α lam zν : ℝ) (w b : Fin Ny → ℝ)
      (U : Matrix (Fin Ny) (Fin Nx) ℝ) (xν xμ : Fin Nx → ℝ),
    let dU := uGradDelta α lam w b U xν zν
    let Jν := scalarResidual α w b (U.mulVec xν) zν
    (∀ i : Fin Ny,
      (dU.mulVec xμ) i =
        -2 * lam * Jν * w i * clippedReLUDeriv α ((U.mulVec xν) i + b i) *
          (∑ j : Fin Nx, xν j * xμ j)) ∧
    ((∑ j : Fin Nx, xν j * xμ j) = 0 → ∀ i : Fin Ny, (dU.mulVec xμ) i = 0) ∧
    (∀ c : ℝ, (∑ j : Fin Nx, (xν j) ^ 2) = c →
      ∀ i : Fin Ny, (U.mulVec xν) i + (dU.mulVec xν) i =
        etaGradStep α (c * lam) w b (U.mulVec xν) zν i)) ∧
  (fig4InputMat * fig4InputInv = 1 ∧ fig4InputInv * fig4InputMat = 1 ∧
   (∑ j : Fin 2, fig4InputMat j 0 * fig4InputMat j 1) = -(3 / 2 : ℝ) ∧
   (let w : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → ℝ := ![0, 0]
    let ηDense : Fin 2 → ℝ := ![2, 2]
    let ηSparse : Fin 2 → ℝ := ![4, -10]
    scalarResidual 5 w b ηDense 4 = 0 ∧
    scalarResidual 5 w b ηSparse 4 = 0 ∧
    ∀ δ : ℝ, 0 < |δ| → |δ| ≤ 1 →
      |scalarResidual 5 w b (fun i => ηDense i + δ) 4| = 2 * |δ| ∧
      |scalarResidual 5 w b (fun i => ηSparse i + δ) 4| = |δ|))

/-- Statement 3: Formal verbatim audit of published errata in Natrajan & Fitzgerald (2025, PNAS):
    (A) Display Eq. `[10]` (`id="eqn10"`) printing `d J_2 / d eta_{i,2} = 2 J_2 w_i Phi'_{eta_{i,2}}`
        (missing the square on `J_2`, proven via `HasDerivAt`, Fig. 4 counterexamples, and a
        chain-rule sign-reversal loss-increase counterexample);
    (B) Inline engaged-drift sampling formula `id="i186"`-`i187` placing a spurious neuron index
        `i` on the kernel mode amplitudes `delta eta_{i,mu}^{E,j}`, destroying `ker(W^mu)` readout
        invariance (exact violation + Fig. 4 counterexample);
    (C) Inline variance-scaling formula `id="i154"`-`i156` (`sigma_{s,mu}`): exact per-mode norm
        variance and total trace conservation `sum_j Var(delta U_{i,j}) = N_x sigma^2` + orthogonal
        entrywise isotropy, refuting literal entrywise equality on the Fig. 4 matrix (`13/10` vs `7/10`). -/
def StatementPublishedErrataAudit : Prop :=
  (∀ α w1 w2 z2 η1 η2 : ℝ, 0 < η1 → η1 < α →
    HasDerivAt (fun t => toyResidual2 α w1 w2 z2 t η2) (eq10ExactDerivJ2 α w1 η1) η1 ∧
    HasDerivAt (fun t => (toyResidual2 α w1 w2 z2 t η2) ^ 2)
      (eq10ExactDerivJ2Sq α w1 w2 z2 η1 η2) η1 ∧
    eq10PrintedDerivJ2 α w1 w2 z2 η1 η2 - eq10ExactDerivJ2 α w1 η1 =
      (2 * toyResidual2 α w1 w2 z2 η1 η2 - 1) * w1 ∧
    (w1 ≠ 0 → (eq10PrintedDerivJ2 α w1 w2 z2 η1 η2 = eq10ExactDerivJ2 α w1 η1 ↔
      toyResidual2 α w1 w2 z2 η1 η2 = 1 / 2))) ∧
  (eq10ExactDerivJ2 5 1 4 = 1 ∧ eq10PrintedDerivJ2 5 1 1 2 4 4 = 12 ∧
   eq10ExactDerivJ2 5 1 1 = 1 ∧ eq10PrintedDerivJ2 5 1 1 2 1 1 = 0 ∧
   let lam : ℝ := 1 / 16
   let gExact := eq10ExactDerivJ2Sq 5 1 1 2 (1 / 2) (1 / 2)
   let gPlug := 2 * toyResidual2 5 1 1 2 (1 / 2) (1 / 2) *
     eq10PrintedDerivJ2 5 1 1 2 (1 / 2) (1 / 2)
   (toyResidual2 5 1 1 2 (1 / 2) (1 / 2)) ^ 2 = 1 ∧
   (toyResidual2 5 1 1 2 (1 / 2 - lam * gExact) (1 / 2 - lam * gExact)) ^ 2 = 9 / 16 ∧
   (toyResidual2 5 1 1 2 (1 / 2 - lam * gPlug) (1 / 2 - lam * gPlug)) ^ 2 = 9 / 4) ∧
  (∀ (Ny Nz M : ℕ) (W : Matrix (Fin Nz) (Fin Ny) ℝ) (k : Fin Ny → Fin M → ℝ),
    (∀ r j, ∑ i : Fin Ny, W r i * k i j = 0) →
    (∀ r c, ∑ i : Fin Ny, W r i * driftEngagedExact k c i = 0) ∧
    (∀ r c, ∑ i : Fin Ny, W r i * driftEngagedPrintedI186 k c i =
      ∑ j : Fin M, ∑ i : Fin Ny, W r i * k i j * c i j)) ∧
  (let k0 : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 / Real.sqrt 2 else -(1 / Real.sqrt 2)
   let cShared : Fin 1 → ℝ := fun _ => 1 / 2
   let cSplit : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 / 2 else -(1 / 2)
   let w : Fin 2 → ℝ := ![1, 1]
   let b : Fin 2 → ℝ := ![0, 0]
   let η0 : Fin 2 → ℝ := ![2, 2]
   (∑ i : Fin 2, w i * k0 i 0 = 0) ∧
   (∑ i : Fin 2, (k0 i 0) ^ 2 = 1) ∧
   scalarResidual 5 w b (fun i => η0 i + driftEngagedExact k0 cShared i) 4 = 0 ∧
   scalarResidual 5 w b (fun i => η0 i + driftEngagedPrintedI186 k0 cSplit i) 4 =
     1 / Real.sqrt 2 ∧
   (∑ i : Fin 2, (w i * k0 i 0) ^ 2) = 1) ∧
  (∀ (Nx : ℕ) (σ : ℝ) (M : Matrix (Fin Nx) (Fin Nx) ℝ),
    (∀ μ : Fin Nx, 0 < etaWeightScaleSq M μ) →
    (∀ μ : Fin Nx, ∑ j : Fin Nx, (σ ^ 2 / etaWeightScaleSq M μ) * (M μ j) ^ 2 = σ ^ 2) ∧
    (∑ j : Fin Nx, inducedWeightEntryVar σ M j = (Nx : ℝ) * σ ^ 2) ∧
    (M.transpose * M = 1 → M * M.transpose = 1 →
      ∀ j : Fin Nx, inducedWeightEntryVar σ M j = σ ^ 2)) ∧
  (∀ σ : ℝ,
    inducedWeightEntryVar σ fig4InputInv 0 = (13 / 10 : ℝ) * σ ^ 2 ∧
    inducedWeightEntryVar σ fig4InputInv 1 = (7 / 10 : ℝ) * σ ^ 2)

/-- Statement 4: Entropic volume concentration and sparsity bias (Fig. 2B, Fig. 6A-B, SI Appendix 2A-B):
    exact `intervalIntegral` radial moments of the `N_x`-ball of radius `U_max`, exponential
    boundary concentration and `N_x = 15` witness, exact 2-neuron Euclidean-disk sparse-vs-dense
    crossover at `R_* = sqrt(3/2) z`, and general `N_y`-neuron `k`-engaged stratum volume
    `V(N_y, k; R, z)` with large-`R` sparsity dominance, small-`R` density reversal, and the
    exact thermodynamic susceptibility identity `d/dR E_R[k] = -Var_R(k) / R < 0`. -/
def StatementEntropicVolumeConcentrationAndSparsityBias : Prop :=
  (∀ (n : ℕ) (R r : ℝ), 1 ≤ n → 0 < R → 0 < r → r < R →
    (∫ x in (0 : ℝ)..R, ballRadialPDF n R x) = 1 ∧
    (∫ x in (0 : ℝ)..r, ballRadialPDF n R x) = (r / R) ^ n ∧
    (∫ x in (0 : ℝ)..R, x * ballRadialPDF n R x) = ((n : ℝ) / ((n : ℝ) + 1)) * R ∧
    (∫ x in (0 : ℝ)..R, x ^ 2 * ballRadialPDF n R x) = ((n : ℝ) / ((n : ℝ) + 2)) * R ^ 2) ∧
  (∀ (n1 n2 : ℕ) (R r : ℝ), 1 ≤ n1 → n1 < n2 → 0 < r → r < R →
    (r / R) ^ n2 < (r / R) ^ n1 ∧
    ((n1 : ℝ) / ((n1 : ℝ) + 1)) < ((n2 : ℝ) / ((n2 : ℝ) + 1))) ∧
  (∀ (n : ℕ) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
    (1 - ε) ^ n ≤ Real.exp (-ε * (n : ℝ))) ∧
  ((79 / 100 : ℝ) < 1 - (9 / 10 : ℝ) ^ 15) ∧
  (∀ R z : ℝ, 0 < z → z < R →
    (diskSparseLen R z < diskDenseLen z ↔ R < Real.sqrt (3 / 2) * z) ∧
    (diskSparseLen R z = diskDenseLen z ↔ R = Real.sqrt (3 / 2) * z) ∧
    (diskDenseLen z < diskSparseLen R z ↔ Real.sqrt (3 / 2) * z < R)) ∧
  (∀ R1 R2 z : ℝ, 0 < z → z < R1 → R1 < R2 →
    diskSparseLen R1 z / (diskSparseLen R1 z + diskDenseLen z) <
      diskSparseLen R2 z / (diskSparseLen R2 z + diskDenseLen z)) ∧
  (∀ (Ny k : ℕ) (R z : ℝ), 1 ≤ k → k < Ny → 0 < R → 0 < z →
    stratumVol Ny (k + 1) R z / stratumVol Ny k R z =
      ((Ny - k : ℝ) / ((k : ℝ) * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)))) * (z / R)) ∧
  (∀ (Ny : ℕ) (R z : ℝ), 2 ≤ Ny → 0 < R → 0 < z →
    (((Ny - 1 : ℝ) / Real.sqrt 2) * z < R →
      ∀ k : ℕ, 1 ≤ k → k < Ny → stratumVol Ny (k + 1) R z < stratumVol Ny k R z) ∧
    (R < ((Ny - 1 : ℝ) / Real.sqrt 2) * z →
      stratumVol Ny 1 R z < stratumVol Ny 2 R z)) ∧
  (∀ (Ny : ℕ) (R z : ℝ), 2 ≤ Ny → 0 < R → 0 < z →
    0 < varianceEngagedCount Ny R z ∧
    HasDerivAt (fun r => expectedEngagedCount Ny r z)
      (-varianceEngagedCount Ny R z / R) R) ∧
  (∀ (Ny : ℕ) (R1 R2 z : ℝ), 2 ≤ Ny → 0 < R1 → R1 < R2 → 0 < z →
    expectedEngagedCount Ny R2 z < expectedEngagedCount Ny R1 z)

/-- Statement 5: Analytical robustness vs. learnability trade-off and dynamic resolution
    (Fig. 2C-F, Fig. 5F, Fig. 6D-E, Fig. 7, SI Appendix 2C): exact small-perturbation readout
    error, global finite-perturbation subthreshold/suprathreshold margin bound, normalized RMS
    drift-robustness gain `1 - sqrt(f_post / f_pre)`, exact static conservation invariant
    `sigma_U^2 L(E) = 4 J^2 V(E)` precluding simultaneous static optimality, and dynamic
    two-stage resolution via allocation + drift in `eta`-coordinates. -/
def StatementRobustnessLearnabilityTradeoffAndResolution : Prop :=
  (∀ (Ny : ℕ) (α : ℝ) (w v dv : Fin Ny → ℝ) (E : Finset (Fin Ny)),
    0 < α →
    (∀ j ∈ E, 0 ≤ v j ∧ v j ≤ α ∧ 0 ≤ v j + dv j ∧ v j + dv j ≤ α) →
    (∀ j ∉ E, (v j ≤ 0 ∧ v j + dv j ≤ 0) ∨ (α ≤ v j ∧ α ≤ v j + dv j)) →
    (∑ j : Fin Ny, w j * clippedReLU α (v j + dv j)) -
      (∑ j : Fin Ny, w j * clippedReLU α (v j)) = ∑ j ∈ E, w j * dv j) ∧
  (∀ α δ v dv : ℝ, 0 < α → 0 ≤ δ → (v ≤ -δ ∨ α + δ ≤ v) →
    |clippedReLU α (v + dv) - clippedReLU α v| ≤ max (|dv| - δ) 0 ∧
    (|dv| ≤ δ → clippedReLU α (v + dv) = clippedReLU α v)) ∧
  (∀ fPre fPost C : ℝ, 0 < fPost → fPost < fPre → fPre ≤ 1 → 0 < C →
    (Real.sqrt (fPre * C) - Real.sqrt (fPost * C)) / Real.sqrt (fPre * C) =
      normalizedDriftRobustness fPre fPost ∧
    0 < normalizedDriftRobustness fPre fPost ∧ normalizedDriftRobustness fPre fPost < 1) ∧
  (∀ fPre fPost1 fPost2 : ℝ, 0 < fPost1 → fPost1 < fPost2 → fPost2 < fPre →
    normalizedDriftRobustness fPre fPost2 < normalizedDriftRobustness fPre fPost1) ∧
  (∀ (Nx Ny : ℕ) (σU J : ℝ) (w : Fin Ny → ℝ) (x : Fin Nx → ℝ) (E : Finset (Fin Ny)),
    (∑ j : Fin Ny, ∑ k : Fin Nx,
      (2 * J * w j * (if j ∈ E then (1 : ℝ) else 0) * x k) ^ 2) =
      learnabilityGradSq J w x E ∧
    σU ^ 2 * learnabilityGradSq J w x E = 4 * J ^ 2 * pertReadoutMSE σU w x E) ∧
  (∀ (Nx Ny : ℕ) (σU J : ℝ) (w : Fin Ny → ℝ) (x : Fin Nx → ℝ)
      (E1 E2 : Finset (Fin Ny)),
    0 < σU → J ≠ 0 → 0 < ∑ k : Fin Nx, (x k) ^ 2 →
    (pertReadoutMSE σU w x E1 = 0 ↔ learnabilityGradSq J w x E1 = 0) ∧
    (learnabilityGradSq J w x E1 < learnabilityGradSq J w x E2 ↔
      pertReadoutMSE σU w x E1 < pertReadoutMSE σU w x E2)) ∧
  (∀ (Nx Ny Nz P : ℕ) (hP : P ≤ Nx) (α σU Jν : ℝ)
      (W : Matrix (Fin Nz) (Fin Ny) ℝ) (w : Fin Ny → ℝ) (b : Fin Ny → ℝ)
      (U : Matrix (Fin Ny) (Fin Nx) ℝ) (X : Matrix (Fin Nx) (Fin P) ℝ)
      (Xext XextInv : Matrix (Fin Nx) (Fin Nx) ℝ) (μ ν : Fin P)
      (Edrift : Finset (Fin Ny)),
    IsExtendedBasis hP X Xext XextInv →
    μ ≠ ν → 0 < α → 0 < σU → Jν ≠ 0 →
    0 < ∑ k : Fin Nx, (X k μ) ^ 2 →
    0 < ∑ k : Fin Nx, (X k ν) ^ 2 →
    (∃ j : Fin Ny, j ∉ Edrift ∧ w j ≠ 0) →
    let colAlloc : Fin Ny → ℝ := fun i => α / 2 - b i
    let U' := etaColumnReplace (U * Xext) (Fin.castLE hP ν) colAlloc * XextInv
    (∀ i : Fin Nz, batchReadout α W U' X b i μ = batchReadout α W U X b i μ) ∧
    (∀ j : Fin Ny, (U' * X) j ν + b j = α / 2) ∧
    pertReadoutMSE σU w (fun k => X k μ) Edrift <
      pertReadoutMSE σU w (fun k => X k μ) Finset.univ ∧
    learnabilityGradSq Jν w (fun k => X k ν) Edrift <
      learnabilityGradSq Jν w (fun k => X k ν) Finset.univ)

theorem nonvacuous :
    clippedReLU 5 2 = 2 ∧
    eq10ExactDerivJ2 5 1 4 = 1 ∧
    eq10PrintedDerivJ2 5 1 1 2 4 4 = 12 ∧
    inducedWeightEntryVar 1 fig4InputInv 0 = 13 / 10 ∧
    inducedWeightEntryVar 1 fig4InputInv 1 = 7 / 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold clippedReLU; norm_num
  · unfold eq10ExactDerivJ2 clippedReLUDeriv; norm_num
  · unfold eq10PrintedDerivJ2 toyResidual2 clippedReLU clippedReLUDeriv; norm_num
  · unfold inducedWeightEntryVar etaWeightScaleSq fig4InputInv
    simp [Fin.sum_univ_two]
    norm_num
  · unfold inducedWeightEntryVar etaWeightScaleSq fig4InputInv
    simp [Fin.sum_univ_two]
    norm_num

end BioProblems.RepresentationalDriftRobustMemory
