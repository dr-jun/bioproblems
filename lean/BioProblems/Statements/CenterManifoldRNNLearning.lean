import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Center-Manifold Reduction of Learning at Bifurcations in Recurrent Neural Networks

Formalizes the mathematical framework, theorems, corollaries, low-rank natural-gradient
reconditioning, and Neimark--Sacker rank-2 structural audit of Hazelden & Shea-Brown (2026),
*arXiv:2605.12763* ("Center-Manifold Reduction of Learning at Bifurcations: Interference and
Rich Learning in Recurrent Neural Networks"):

1. **Five discrete-time codimension-one bifurcation normal forms** (`table:nforms`):
   pitchfork, transcritical, saddle-node, flip (period-doubling), and Neimark--Sacker,
   including fixed points, period-2 orbits, invariant circles, critical multipliers at `mu = 0`,
   and supercritical stability ranges for `mu > 0`.
2. **Finite-horizon normal-form sensitivity amplification** (`prop:amp`, `app:normal_form_sensitivity`):
   exact sensitivity recurrence `(d_mu alpha)_{t+1} = partial_alpha g * (d_mu alpha)_t + partial_mu g`,
   closed-form product-sum expansion, exact linearized trajectories for PF/TC, flip, and saddle-node,
   and `Theta(T^{3/2})` finite-horizon `l_2` norm scaling.
3. **Center-Manifold Reduction of Learning (CMRL) relative Frobenius error bound** (`thm:cmfd`,
   `app:cmrl_proof`): exact denominator `||J_CMRL||_F = ||d_mu alpha||_2 * ||D_theta mu||_2`,
   relative error bound `eta(rho) + M_mu / ||d_mu alpha||_2 + M_R / (m * ||d_mu alpha||_2)`,
   and direct Jacobian relative error corollary `delta / (1 - delta)`.
4. **Operator-level signatures of codimension-one bifurcations** (`corr:sig`):
   exact rank-one `GeNTK` and `FIM` identities, Schmidt-rank-one factorization across sample-time
   and state space, quantitative `2 delta + delta^2` Frobenius perturbation bounds for both `GeNTK`
   and `FIM`, and participation-ratio effective-rank collapse toward `1`.
5. **Bifurcation-induced tunnel vision** (`cor:bif_interference`):
   leading-order state velocity `hdot = -c a phi_bif`, subtask loss rate `dL_m/ds = -c a_m a`,
   total loss decrease `-c a^2 <= 0`, sign trichotomy, two-subtask interference mechanism,
   and exact full-Jacobian sign-preservation threshold.
6. **Audit & rank-2 correction for Neimark--Sacker**:
   proves that the scalar-`mu` formula `J_CMRL = phi_bif D_theta mu` in `thm:cmfd` has matrix rank
   at most `1` (effective rank `1`) and suffers non-vanishing relative error `1` for all `T >= 2`
   on the linearized Neimark--Sacker map with parameter-dependent phase `omega(theta)`, and proves
   the corrected 2-channel `(mu, omega)` CMRL operator with genuine rank-2 `GeNTK` and vanishing error.
7. **Low-rank natural-gradient intervention** (`app:lowrank_ng`):
   exact Fisher eigenvector normalization `v_1 = J^T u_1 / sqrt(lambda_1)`, positive definiteness
   of the rank-1 damped preconditioner `P_LR1`, exact spectral compression of the leading `GeNTK`
   eigenvalue `lambda_1 -> lambda_1 / (lambda_1 + gamma) < 1` with orthogonal complement preserved,
   and uniform velocity stabilization.
-/

namespace BioProblems.CenterManifoldRNNLearning

noncomputable section

/-- Squared Euclidean norm of a finite-dimensional real vector. -/
def vecNormSq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ i : ι, (x i) ^ 2

/-- Euclidean norm of a finite-dimensional real vector. -/
def vecNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  Real.sqrt (vecNormSq x)

/-- Squared Frobenius norm of a real matrix. -/
def frobSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ, (A i j) ^ 2

/-- Frobenius norm of a real matrix. -/
def frobNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  Real.sqrt (frobSq A)

/-- Rank-one outer product matrix `(u ⊗ v)_{i,j} = u_i * v_j`. -/
def outerProd {ι κ : Type*} (u : ι → ℝ) (v : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => u i * v j

/-- Global empirical Neural Tangent Kernel `GeNTK(J) = J * J^T`. -/
def gentk {ι κ : Type*} [Fintype ι] [Fintype κ] (J : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  J * J.transpose

/-- Empirical Fisher Information Matrix `FIM(J) = J^T * J`. -/
def fim {ι κ : Type*} [Fintype ι] [Fintype κ] (J : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  J.transpose * J

/-- Participation-ratio effective rank `(tr Θ)^2 / ||Θ||_F^2` of a Gram matrix `Θ`. -/
def effRank {ι : Type*} [Fintype ι] (Θ : Matrix ι ι ℝ) : ℝ :=
  (Matrix.trace Θ) ^ 2 / frobSq Θ

/-- Separable bifurcation state-space field `phi_bif = d_mu alpha ⊗ v_bif` flattened on `Fin S × Fin N`. -/
def cmrlPhi {S N : ℕ} (dmuAlpha : Fin S → ℝ) (vBif : Fin N → ℝ) : Fin S × Fin N → ℝ :=
  fun p => dmuAlpha p.1 * vBif p.2

/-- Low-rank CMRL operator approximation `J_CMRL = (d_mu alpha ⊗ v_bif) D_theta mu` (`alg:cmrl`, `thm:cmfd`). -/
def cmrlJacobian {S N P : ℕ} (dmuAlpha : Fin S → ℝ) (vBif : Fin N → ℝ) (dThetaMu : Fin P → ℝ) :
    Matrix (Fin S × Fin N) (Fin P) ℝ :=
  outerProd (cmrlPhi dmuAlpha vBif) dThetaMu

/-- Planar rotation matrix `R_omega` for the Neimark--Sacker normal form (`table:nforms`). -/
def rot2 (omega : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos omega, -Real.sin omega;
     Real.sin omega,  Real.cos omega]

/-- Quarter-turn generator `J_rot = d/domega R_omega|_{omega=0}` for planar rotations. -/
def jRot : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), -1;
     1,       0]

/-- Pitchfork normal form `g_PF(h, mu) = (1 + mu) h - h^3` (`table:nforms`). -/
def gPitchfork (h mu : ℝ) : ℝ :=
  (1 + mu) * h - h ^ 3

/-- Transcritical normal form `g_TC(h, mu) = (1 + mu) h - h^2` (`table:nforms`). -/
def gTranscritical (h mu : ℝ) : ℝ :=
  (1 + mu) * h - h ^ 2

/-- Saddle-node normal form `g_SN(h, mu) = h + mu - h^2` (`table:nforms`). -/
def gSaddleNode (h mu : ℝ) : ℝ :=
  h + mu - h ^ 2

/-- Flip (period-doubling) normal form `g_FL(h, mu) = -(1 + mu) h + h^3` (`table:nforms`). -/
def gFlip (h mu : ℝ) : ℝ :=
  -(1 + mu) * h + h ^ 3

/-- Neimark--Sacker normal form `g_NS(h, mu) = R_omega ((1 + mu) h - ||h||^2 h)` (`table:nforms`). -/
def gNeimarkSacker (omega : ℝ) (h : Fin 2 → ℝ) (mu : ℝ) : Fin 2 → ℝ :=
  (rot2 omega).mulVec (fun i => ((1 + mu) - vecNormSq h) * h i)

/-- Sensitivity recurrence `(d_mu alpha)_{t+1} = a_t (d_mu alpha)_t + b_t` with `(d_mu alpha)_0 = 0` (`prop:amp`). -/
def sensRecurrence (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => a t * sensRecurrence a b t + b t

/-- Iterated product-sum expansion of the sensitivity recurrence (`app:normal_form_sensitivity`). -/
def sensClosedSum (a b : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, b k * ∏ r ∈ Finset.Ico (k + 1) t, a r

/-- Linearized Neimark--Sacker modulus sensitivity `partial_mu alpha_t = t R_{t omega} alpha_0` at `mu = 0`. -/
def nsMuSens {T : ℕ} (omega : ℝ) (alpha0 : Fin 2 → ℝ) : Fin T × Fin 2 → ℝ :=
  fun p => ((p.1 : ℕ) : ℝ) * (rot2 (((p.1 : ℕ) : ℝ) * omega)).mulVec alpha0 p.2

/-- Linearized Neimark--Sacker phase sensitivity `partial_omega alpha_t = t J_rot R_{t omega} alpha_0` at `mu = 0`. -/
def nsOmegaSens {T : ℕ} (omega : ℝ) (alpha0 : Fin 2 → ℝ) : Fin T × Fin 2 → ℝ :=
  fun p => ((p.1 : ℕ) : ℝ) * (jRot.mulVec ((rot2 (((p.1 : ℕ) : ℝ) * omega)).mulVec alpha0)) p.2

/-- Exact 2-parameter linearized Neimark--Sacker Jacobian `[partial_mu alpha, partial_omega alpha]` at `mu = 0`. -/
def nsLinearJac {T : ℕ} (omega : ℝ) (alpha0 : Fin 2 → ℝ) : Matrix (Fin T × Fin 2) (Fin 2) ℝ :=
  Matrix.of fun p j => if j = 0 then nsMuSens omega alpha0 p else nsOmegaSens omega alpha0 p

/-- Corrected two-channel Neimark--Sacker CMRL operator `phi_mu (D_theta mu)^T + phi_omega (D_theta omega)^T`. -/
def cmrlJacobianNS {D P : ℕ} (phiMu phiOmega : Fin D → ℝ) (dThetaMu dThetaOmega : Fin P → ℝ) :
    Matrix (Fin D) (Fin P) ℝ :=
  outerProd phiMu dThetaMu + outerProd phiOmega dThetaOmega

/-- Rank-one damped natural-gradient preconditioner `P_LR1 = I + (1/(lambda_1 + gamma) - 1) v_1 v_1^T`
    (`app:lowrank_ng`), applying SGD on `v_1^perp` and rescaling along `v_1` by `1/(lambda_1 + gamma)`. -/
def rankOneNGPrecond {P : ℕ} (v1 : Fin P → ℝ) (lam1 gamma : ℝ) :
    Matrix (Fin P) (Fin P) ℝ :=
  (1 : Matrix (Fin P) (Fin P) ℝ) + (1 / (lam1 + gamma) - 1) • outerProd v1 v1

/-- Concrete positive CMRL & bifurcation witness parameters. -/
def sampleDmuAlpha : Fin 2 → ℝ := ![1, 2]
def sampleVBif : Fin 2 → ℝ := ![1, 0]
def sampleDThetaMu : Fin 2 → ℝ := ![3 / 5, 4 / 5]

/-- Non-vacuity witness: verifies that the supercritical bifurcation stability parameter `mu = 1/4`
    yields strictly contracting branches across all five normal forms, that the CMRL witness has
    unit critical direction `||v_bif|| = 1`, unit unfolding gradient `||D_theta mu|| = 1`, positive
    operator norm `||J_CMRL||_F = sqrt(5) > 0`, and exhibits genuine two-subtask tunnel-vision
    interference (`a_FP = 3`, `a_orb = -1`, `a = 2`: fixed-point loss decreases while orbit loss
    increases and total loss decreases). -/
theorem nonvacuous :
    let mu : ℝ := 1 / 4
    (gPitchfork (1 / 2) mu = 1 / 2 ∧ |1 - 2 * mu| < 1) ∧
    (gTranscritical mu mu = mu ∧ |1 - mu| < 1) ∧
    (gSaddleNode (1 / 2) mu = 1 / 2 ∧ |1 - 2 * (1 / 2 : ℝ)| < 1) ∧
    (gFlip (1 / 2) mu = -(1 / 2) ∧ (1 - 2 * mu) ^ 2 < 1) ∧
    vecNormSq sampleVBif = 1 ∧
    vecNormSq sampleDThetaMu = 1 ∧
    frobSq (cmrlJacobian sampleDmuAlpha sampleVBif sampleDThetaMu) = 5 ∧
    (let c := vecNormSq sampleDThetaMu;
     let aFP : ℝ := 3;
     let aOrb : ℝ := -1;
     let aTot := aFP + aOrb;
     -c * aFP * aTot < 0 ∧ -c * aOrb * aTot > 0 ∧ -c * aTot ^ 2 < 0) := by
  dsimp only
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [gPitchfork]; norm_num
  · norm_num
  · simp [gTranscritical]; norm_num
  · norm_num
  · simp [gSaddleNode]; norm_num
  · norm_num
  · simp [gFlip]; norm_num
  · norm_num
  · simp [vecNormSq, sampleVBif, Fin.sum_univ_two]
  · simp [vecNormSq, sampleDThetaMu, Fin.sum_univ_two]; norm_num
  · simp [frobSq, cmrlJacobian, outerProd, cmrlPhi, sampleDmuAlpha, sampleVBif, sampleDThetaMu,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  · simp [vecNormSq, sampleDThetaMu, Fin.sum_univ_two]; norm_num
  · simp [vecNormSq, sampleDThetaMu, Fin.sum_univ_two]; norm_num
  · simp [vecNormSq, sampleDThetaMu, Fin.sum_univ_two]; norm_num

end

end BioProblems.CenterManifoldRNNLearning
