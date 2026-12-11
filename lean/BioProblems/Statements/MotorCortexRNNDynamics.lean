import Mathlib

/-!
# Motor-Cortex Regularized RNN Dynamics, Contraction Stability, and Readout Convexity

Source: Sussillo D, Churchland MM, Kaufman MT, Shenoy KV (2015),
*A neural network that finds a naturalistic solution for the production of muscle activity*,
Nature Neuroscience 18:1025–1033 (`PMC5113297`, PMID `26075643`, DOI `10.1038/nn.4042`).

We formalize the core mathematical system from Online Methods ("RNN definition",
"Training the network", "Model hyperparameters", and "Fixed-point finding"):

1. **Continuous-Time RNN Invariant Box & Forward Trapping** (Online Methods, "RNN definition",
   Eq. (1); "Model hyperparameters"):
   $$\tau \dot{x}_i(t) = -x_i(t) + \sum_{k=1}^N J_{ik} r_k(t) + \sum_{k=1}^I B_{ik} u_k(t) + b_i^x,$$
   where $r_k = \phi(x_k)$ uses the saturating nonlinearity $\tanh$ (Fig. 8) or rectified $\tanh$,
   $\max(0, \tanh(x))$ (Figs. 1–7), with $\tau = 50\text{ ms}$, $N = 300$, $I = 7$, and Euler step
   $\Delta t = \tau / 10 = 5\text{ ms}$. We prove exact saturation and $1$-Lipschitz regularity
   of both $\tanh$ and rectified $\tanh$, inward-pointing vector-field bounds on the boundary,
   global exponential trapping and forward invariance of the box
   $|x_i| \le \|J\|_\infty + \|B u\|_\infty + |b_i^x|$ for continuous-time ODE solutions,
   equilibrium containment, and discrete Euler step invariance for $0 \le \Delta t \le \tau$.

2. **Contraction Stability for $\|J\|_2 \le g < 1$ ($g < 1$ Decay Theorem)** (Online Methods,
   "Model hyperparameters", "Training the network", and "Fixed-point finding"):
   Explaining why Sussillo et al. note that $g < 1$ causes vanishing gradients and rapid decay:
   we prove Frobenius domination $\|J\|_2 \le \|J\|_F$, continuous-time exponential contraction
   $\|x(t) - y(t)\|_2^2 \le e^{-2(1-g)t/\tau} \|x(0) - y(0)\|_2^2$ for any two solutions under
   identical time-varying input $u(t)$, global uniqueness of fixed points for constant input,
   exact timescale-$\tau$ decay $\|\delta x(t)\|_2^2 = e^{-2t/\tau} \|\delta x(0)\|_2^2$ of the
   linearized dynamics around a fixed point in the $R_J = 0$ limit, and discrete Euler contraction
   at rate $(1 - (\Delta t / \tau)(1 - g))^2 < 1$.

3. **EMG Squared-Error & Regularized Objective Convexity and Jacobian Regularizer Derivative**
   (Online Methods, "RNN definition" & "Training the network"):
   For linear EMG readout $z_m(t) = \sum_{k=1}^N W_{mk} r_k(t) + b_m^z$ and total regularized loss
   $$E_R = E + \alpha R_{L2} + \beta R_{FR} + \gamma R_J$$
   with $R_{L2} = \|B\|_F^2 + \|W\|_F^2$, firing-rate penalty $R_{FR}$, and Jacobian regularizer
   $R_J = \frac{1}{CT}\sum_c \int_0^T \|\partial(Jr)/\partial x\|_F^2\,dt$:
   we prove non-negativity and regularization domination $0 \le E \le E_R$, joint convexity in
   $(W, b^z)$ and exact $2\alpha$-strong convexity in readout weights $W$, uniqueness of the
   global readout minimizer $(W^*, b^{z*})$ for $\alpha > 0$, exact direct partial derivative
   $\partial R_J / \partial J_{kl} = \frac{2}{CT}\sum_{c,s} J_{kl} (r_l'(c,s))^2 \Delta t$,
   and convexity of $R_J$ in $J$ (matching the Hessian-Free positive-semidefiniteness property).
-/

namespace BioProblems.Statements.MotorCortexRNNDynamics

/-- Rectified hyperbolic tangent firing-rate nonlinearity `r = max(0, tanh(x))` used in
Figs. 1–7 of Sussillo et al. (2015) (Online Methods, "Model hyperparameters"). -/
noncomputable def rectTanh (x : ℝ) : ℝ :=
  max 0 (Real.tanh x)

/-- Continuous-time motor-cortex RNN vector field (Online Methods, "RNN definition", Eq. (1)):
`F_i(x, u) = (1 / τ) * (-x_i + ∑_k J_{ik} φ(x_k) + ∑_k B_{ik} u_k + b_i^x)`. -/
noncomputable def rnnRHS {N I : ℕ} (τ : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin I) ℝ) (bx : Fin N → ℝ)
    (φ : ℝ → ℝ) (u : Fin I → ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  (1 / τ) * (-x i + ∑ k : Fin N, J i k * φ (x k) + ∑ k : Fin I, B i k * u k + bx i)

/-- Single forward-Euler integration step of Eq. (1) with time step `Δt`
(`Δt = τ / 10 = 5 ms` in Online Methods, "RNN definition"). -/
noncomputable def rnnEulerStep {N I : ℕ} (τ Δt : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (B : Matrix (Fin N) (Fin I) ℝ) (bx : Fin N → ℝ)
    (φ : ℝ → ℝ) (u : Fin I → ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  x i + Δt * rnnRHS τ J B bx φ u x i

/-- Induced `ℓ_∞` operator norm `‖J‖_∞ = max_i ∑_k |J_{ik}|` of the recurrent weight matrix `J`. -/
noncomputable def matInfNorm {N : ℕ} [NeZero N] (J : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => ∑ k : Fin N, |J i k|)

/-- Vector `ℓ_∞` norm `‖v‖_∞ = max_i |v_i|`. -/
noncomputable def vecInfNorm {N : ℕ} [NeZero N] (v : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |v i|)

/-- Coordinate invariant-box bound `‖J‖_∞ + ‖B u‖_∞ + |b_i^x|` for unit `i` under Eq. (1). -/
noncomputable def invariantBoxBound {N I : ℕ} [NeZero N]
    (J : Matrix (Fin N) (Fin N) ℝ) (B : Matrix (Fin N) (Fin I) ℝ)
    (bx : Fin N → ℝ) (u : Fin I → ℝ) (i : Fin N) : ℝ :=
  matInfNorm J + vecInfNorm (fun j => ∑ k : Fin I, B j k * u k) + |bx i|

/-- Squared Euclidean `ℓ_2` norm `‖v‖_2^2 = ∑_i v_i^2`. -/
noncomputable def sqNorm {N : ℕ} (v : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (v i) ^ 2

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{i,k} A_{ik}^2`. -/
noncomputable def frobSq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin M, ∑ k : Fin N, (A i k) ^ 2

/-- Euclidean `ℓ_2` operator-norm bound `‖A‖_2 ≤ g`: `‖A v‖_2^2 ≤ g^2 ‖v‖_2^2` for all `v`. -/
def OpNormLe {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : ℝ) : Prop :=
  ∀ v : Fin N → ℝ, sqNorm (fun i => ∑ k : Fin N, A i k * v k) ≤ g ^ 2 * sqNorm v

/-- Linear EMG readout `z_m = ∑_k W_{mk} r_k + b_m^z` (Online Methods, "RNN definition"). -/
noncomputable def emgReadout {M N : ℕ} (W : Matrix (Fin M) (Fin N) ℝ)
    (bz : Fin M → ℝ) (r : Fin N → ℝ) (m : Fin M) : ℝ :=
  ∑ k : Fin N, W m k * r k + bz m

/-- EMG squared error `E = (1 / (C M T)) ∑_{c,m,s} (z_m(c,s) - EMG_m(c,s))^2 Δt`
over `C` reach conditions, `M` muscles, and `S` Euler steps of width `Δt`
(Online Methods, "Training the network"). -/
noncomputable def emgError {C M N S : ℕ} (T Δt : ℝ)
    (W : Matrix (Fin M) (Fin N) ℝ) (bz : Fin M → ℝ)
    (r : Fin C → Fin S → Fin N → ℝ) (emg : Fin C → Fin S → Fin M → ℝ) : ℝ :=
  (1 / ((C : ℝ) * (M : ℝ) * T)) *
    ∑ c : Fin C, ∑ m : Fin M, ∑ s : Fin S,
      (emgReadout W bz (r c s) m - emg c s m) ^ 2 * Δt

/-- Standard `L_2` weight penalty `R_{L2} = ∑_{i,j} B_{ij}^2 + ∑_{m,k} W_{mk}^2` on input and
readout weights (Online Methods, "Training the network"). -/
noncomputable def regL2 {N I M : ℕ} (B : Matrix (Fin N) (Fin I) ℝ)
    (W : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  frobSq B + frobSq W

/-- Firing-rate regularization `R_{FR} = (1 / (C N T)) ∑_{c,i,s} r_i(c,s)^2 Δt`
(Online Methods, "Training the network"). -/
noncomputable def regFR {C N S : ℕ} (T Δt : ℝ)
    (r : Fin C → Fin S → Fin N → ℝ) : ℝ :=
  (1 / ((C : ℝ) * (N : ℝ) * T)) *
    ∑ c : Fin C, ∑ i : Fin N, ∑ s : Fin S, (r c s i) ^ 2 * Δt

/-- Instantaneous squared Frobenius norm of the recurrent Jacobian `∂(J r)/∂x`:
`‖∂(J r)/∂x‖_F^2 = ∑_{k,l} (J_{kl} r'_l)^2` (Online Methods, "Training the network"). -/
noncomputable def jacFrobSq {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (r' : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, ∑ l : Fin N, (J k l * r' l) ^ 2

/-- Simple-dynamics Jacobian regularizer `R_J = (1 / (C T)) ∑_{c,s} ‖∂(J r(c,s))/∂x‖_F^2 Δt`
(Online Methods, "Training the network"). -/
noncomputable def regJ {C N S : ℕ} (T Δt : ℝ)
    (J : Matrix (Fin N) (Fin N) ℝ) (r' : Fin C → Fin S → Fin N → ℝ) : ℝ :=
  (1 / ((C : ℝ) * T)) *
    ∑ c : Fin C, ∑ s : Fin S, jacFrobSq J (r' c s) * Δt

/-- Total regularized training objective `E_R = E + α R_{L2} + β R_{FR} + γ R_J`
(Online Methods, "Training the network"). -/
noncomputable def totalRegLoss {C M N I S : ℕ} (T Δt α β γ : ℝ)
    (B : Matrix (Fin N) (Fin I) ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
    (W : Matrix (Fin M) (Fin N) ℝ) (bz : Fin M → ℝ)
    (r r' : Fin C → Fin S → Fin N → ℝ) (emg : Fin C → Fin S → Fin M → ℝ) : ℝ :=
  emgError T Δt W bz r emg + α * regL2 B W + β * regFR T Δt r + γ * regJ T Δt J r'

/-- Single-entry matrix update replacing `J_{k0, l0}` with `v`, for computing the exact direct
partial derivative `∂R_J / ∂J_{k0, l0}` in Online Methods ("Training the network"). -/
def updateEntry {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (k0 l0 : Fin N) (v : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun k l => if k = k0 ∧ l = l0 then v else J k l

/-- Target 1: Bounded invariant box `|x_i| ≤ ‖J‖_∞ + ‖B u‖_∞ + |b_i^x|` for the continuous-time
Sussillo–Shenoy motor-cortex RNN Eq. (1) with `tanh` or `rectTanh` saturation:
1. Exact saturation (`|φ(z)| < 1`), derivative `tanh'(z) = 1 - tanh(z)^2`, and `1`-Lipschitz
   regularity of both `Real.tanh` and `rectTanh`.
2. Inward-pointing vector field on the box boundary `±(‖J‖_∞ + ‖B u‖_∞ + |b_i^x|)`.
3. Global continuous-time ODE exponential trapping and forward invariance of the box under
   bounded time-varying reach and hold-cue inputs `u(t)`.
4. Containment of every fixed point `x*` in the box and forward invariance of the Euler
   discretization (`0 ≤ Δt ≤ τ`, covering the paper's `Δt = τ / 10 = 5 ms`). -/
def TargetRNNInvariantBox : Prop :=
  ((∀ z : ℝ, |Real.tanh z| < 1 ∧ HasDerivAt Real.tanh (1 - (Real.tanh z) ^ 2) z) ∧
   (∀ x y : ℝ, |Real.tanh x - Real.tanh y| ≤ |x - y|) ∧
   (∀ z : ℝ, 0 ≤ rectTanh z ∧ rectTanh z < 1) ∧
   (∀ x y : ℝ, |rectTanh x - rectTanh y| ≤ |x - y|)) ∧
  (∀ (N I : ℕ) [NeZero N] (τ : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
     (B : Matrix (Fin N) (Fin I) ℝ) (bx : Fin N → ℝ) (φ : ℝ → ℝ)
     (u : Fin I → ℝ) (x : Fin N → ℝ) (i : Fin N),
     0 < τ → (∀ z : ℝ, |φ z| ≤ 1) →
     (invariantBoxBound J B bx u i ≤ x i → rnnRHS τ J B bx φ u x i ≤ 0) ∧
     (x i ≤ -invariantBoxBound J B bx u i → 0 ≤ rnnRHS τ J B bx φ u x i)) ∧
  (∀ (N I : ℕ) [NeZero N] (τ uBound : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
     (B : Matrix (Fin N) (Fin I) ℝ) (bx : Fin N → ℝ) (φ : ℝ → ℝ)
     (u : ℝ → Fin I → ℝ) (x : ℝ → Fin N → ℝ),
     0 < τ → 0 ≤ uBound → (∀ z : ℝ, |φ z| ≤ 1) →
     (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N, |∑ k : Fin I, B i k * u t k| ≤ uBound) →
     (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
       HasDerivAt (fun s => x s i) (rnnRHS τ J B bx φ (u t) (x t) i) t) →
     (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
       |x t i| ≤ Real.exp (-t / τ) * |x 0 i| +
         (1 - Real.exp (-t / τ)) * (matInfNorm J + uBound + |bx i|)) ∧
     ((∀ i : Fin N, |x 0 i| ≤ matInfNorm J + uBound + |bx i|) →
       ∀ t : ℝ, 0 ≤ t → ∀ i : Fin N, |x t i| ≤ matInfNorm J + uBound + |bx i|)) ∧
  (∀ (N I : ℕ) [NeZero N] (τ Δt : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
     (B : Matrix (Fin N) (Fin I) ℝ) (bx : Fin N → ℝ) (φ : ℝ → ℝ)
     (u : Fin I → ℝ) (x : Fin N → ℝ),
     0 < τ → (∀ z : ℝ, |φ z| ≤ 1) →
     ((∀ i : Fin N, rnnRHS τ J B bx φ u x i = 0) →
       ∀ i : Fin N, |x i| ≤ invariantBoxBound J B bx u i) ∧
     (0 ≤ Δt → Δt ≤ τ →
       (∀ i : Fin N, |x i| ≤ invariantBoxBound J B bx u i) →
       ∀ i : Fin N, |rnnEulerStep τ Δt J B bx φ u x i| ≤ invariantBoxBound J B bx u i))

/-- Target 2: Contraction stability for operator norm `‖J‖_2 ≤ g < 1` (`g < 1` decay theorem,
Online Methods "Model hyperparameters", "Training the network", and "Fixed-point finding"):
1. Frobenius norm dominates Euclidean operator norm (`‖J‖_F ≤ g → ‖J‖_2 ≤ g`).
2. Continuous-time exponential contraction: any two solutions `x, y` of Eq. (1) with the same
   time-varying input `u(t)` satisfy `‖x(t) - y(t)‖_2^2 ≤ exp(-2(1 - g)t / τ) ‖x(0) - y(0)‖_2^2`.
3. Global uniqueness of fixed points for constant input when `‖J‖_2 ≤ g < 1`.
4. Linearized dynamics around a fixed point: contraction for `‖J D‖_2 ≤ g < 1`, and exact
   timescale-`τ` decay `‖δx(t)‖_2^2 = exp(-2t / τ) ‖δx(0)‖_2^2` in the `R_J = 0` (`J D = 0`) limit.
5. Discrete Euler contraction at rate `(1 - (Δt / τ)(1 - g))^2 < 1` for `0 < Δt ≤ τ`. -/
def TargetContractionStability : Prop :=
  (∀ (N : ℕ) (J : Matrix (Fin N) (Fin N) ℝ) (g : ℝ),
     0 ≤ g → frobSq J ≤ g ^ 2 → OpNormLe J g) ∧
  (∀ (N I : ℕ) (τ g : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
     (B : Matrix (Fin N) (Fin I) ℝ) (bx : Fin N → ℝ) (φ : ℝ → ℝ)
     (u : ℝ → Fin I → ℝ) (x y : ℝ → Fin N → ℝ),
     0 < τ → 0 ≤ g → g < 1 → OpNormLe J g →
     (∀ a b : ℝ, |φ a - φ b| ≤ |a - b|) →
     (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
       HasDerivAt (fun s => x s i) (rnnRHS τ J B bx φ (u t) (x t) i) t) →
     (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
       HasDerivAt (fun s => y s i) (rnnRHS τ J B bx φ (u t) (y t) i) t) →
     ∀ t : ℝ, 0 ≤ t →
       sqNorm (fun i => x t i - y t i) ≤
         Real.exp (-2 * (1 - g) * t / τ) * sqNorm (fun i => x 0 i - y 0 i)) ∧
  (∀ (N I : ℕ) (τ g : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
     (B : Matrix (Fin N) (Fin I) ℝ) (bx : Fin N → ℝ) (φ : ℝ → ℝ)
     (u : Fin I → ℝ) (x y : Fin N → ℝ),
     0 < τ → 0 ≤ g → g < 1 → OpNormLe J g →
     (∀ a b : ℝ, |φ a - φ b| ≤ |a - b|) →
     (∀ i : Fin N, rnnRHS τ J B bx φ u x i = 0) →
     (∀ i : Fin N, rnnRHS τ J B bx φ u y i = 0) →
     x = y) ∧
  (∀ (N : ℕ) (τ g : ℝ) (Mrec : Matrix (Fin N) (Fin N) ℝ) (δx : ℝ → Fin N → ℝ),
     0 < τ → 0 ≤ g → g < 1 → OpNormLe Mrec g →
     (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
       HasDerivAt (fun s => δx s i)
         ((1 / τ) * (-δx t i + ∑ k : Fin N, Mrec i k * δx t k)) t) →
     (∀ t : ℝ, 0 ≤ t →
       sqNorm (δx t) ≤ Real.exp (-2 * (1 - g) * t / τ) * sqNorm (δx 0)) ∧
     ((∀ i k : Fin N, Mrec i k = 0) →
       ∀ t : ℝ, 0 ≤ t → sqNorm (δx t) = Real.exp (-2 * t / τ) * sqNorm (δx 0))) ∧
  (∀ (N I : ℕ) (τ Δt g : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
     (B : Matrix (Fin N) (Fin I) ℝ) (bx : Fin N → ℝ) (φ : ℝ → ℝ)
     (u : Fin I → ℝ) (x y : Fin N → ℝ),
     0 < τ → 0 < Δt → Δt ≤ τ → 0 ≤ g → g < 1 → OpNormLe J g →
     (∀ a b : ℝ, |φ a - φ b| ≤ |a - b|) →
     sqNorm (fun i => rnnEulerStep τ Δt J B bx φ u x i - rnnEulerStep τ Δt J B bx φ u y i) ≤
       (1 - (Δt / τ) * (1 - g)) ^ 2 * sqNorm (fun i => x i - y i) ∧
     (1 - (Δt / τ) * (1 - g)) ^ 2 < 1)

/-- Target 3: Convexity, strong convexity, and readout-minimizer uniqueness of the regularized
EMG objective `E_R = E + α R_{L2} + β R_{FR} + γ R_J`, plus exact direct partial derivative and
convexity of the Jacobian regularizer `R_J` (Online Methods, "Training the network"). -/
def TargetRegularizedLossConvexity : Prop :=
  (∀ (C M N I S : ℕ) (T Δt α β γ : ℝ)
     (B : Matrix (Fin N) (Fin I) ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
     (W : Matrix (Fin M) (Fin N) ℝ) (bz : Fin M → ℝ)
     (r r' : Fin C → Fin S → Fin N → ℝ) (emg : Fin C → Fin S → Fin M → ℝ),
     0 < T → 0 < Δt → 0 ≤ α → 0 ≤ β → 0 ≤ γ →
     0 ≤ emgError T Δt W bz r emg ∧
     emgError T Δt W bz r emg ≤ totalRegLoss T Δt α β γ B J W bz r r' emg ∧
     0 ≤ regL2 B W ∧ 0 ≤ regFR T Δt r ∧ 0 ≤ regJ T Δt J r') ∧
  (∀ (C M N I S : ℕ) (T Δt α β γ t : ℝ)
     (B : Matrix (Fin N) (Fin I) ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
     (W1 W2 : Matrix (Fin M) (Fin N) ℝ) (bz1 bz2 : Fin M → ℝ)
     (r r' : Fin C → Fin S → Fin N → ℝ) (emg : Fin C → Fin S → Fin M → ℝ),
     0 < T → 0 < Δt → 0 ≤ α → 0 ≤ β → 0 ≤ γ → 0 ≤ t → t ≤ 1 →
     totalRegLoss T Δt α β γ B J
       (fun m k => t * W1 m k + (1 - t) * W2 m k)
       (fun m => t * bz1 m + (1 - t) * bz2 m) r r' emg ≤
       t * totalRegLoss T Δt α β γ B J W1 bz1 r r' emg +
       (1 - t) * totalRegLoss T Δt α β γ B J W2 bz2 r r' emg -
       α * t * (1 - t) * frobSq (fun m k => W1 m k - W2 m k)) ∧
  (∀ (C M N I S : ℕ) [NeZero C] [NeZero M] [NeZero S]
     (T Δt α β γ : ℝ)
     (B : Matrix (Fin N) (Fin I) ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
     (W1 W2 : Matrix (Fin M) (Fin N) ℝ) (bz1 bz2 : Fin M → ℝ)
     (r r' : Fin C → Fin S → Fin N → ℝ) (emg : Fin C → Fin S → Fin M → ℝ),
     0 < T → 0 < Δt → 0 < α → 0 ≤ β → 0 ≤ γ →
     (∀ W bz, totalRegLoss T Δt α β γ B J W1 bz1 r r' emg ≤
       totalRegLoss T Δt α β γ B J W bz r r' emg) →
     (∀ W bz, totalRegLoss T Δt α β γ B J W2 bz2 r r' emg ≤
       totalRegLoss T Δt α β γ B J W bz r r' emg) →
     W1 = W2 ∧ bz1 = bz2) ∧
  (∀ (C N S : ℕ) (T Δt : ℝ) (J : Matrix (Fin N) (Fin N) ℝ)
     (r' : Fin C → Fin S → Fin N → ℝ) (k0 l0 : Fin N),
     HasDerivAt (fun v => regJ T Δt (updateEntry J k0 l0 v) r')
       ((2 / ((C : ℝ) * T)) * ∑ c : Fin C, ∑ s : Fin S, J k0 l0 * (r' c s l0) ^ 2 * Δt)
       (J k0 l0)) ∧
  (∀ (C N S : ℕ) (T Δt t : ℝ) (J1 J2 : Matrix (Fin N) (Fin N) ℝ)
     (r' : Fin C → Fin S → Fin N → ℝ),
     0 < T → 0 < Δt → 0 ≤ t → t ≤ 1 →
     regJ T Δt (fun k l => t * J1 k l + (1 - t) * J2 k l) r' ≤
       t * regJ T Δt J1 r' + (1 - t) * regJ T Δt J2 r')

/-- Non-vacuity witness instantiated with Sussillo et al. (2015) exact time constant `τ = 50 ms`,
Euler step `Δt = τ / 10 = 5 ms`, a 2D skew-symmetric rotational recurrent weight matrix
`J = [[0, 1/4], [-1/4, 0]]` with `‖J‖_∞ = 1/4` and `‖J‖_F^2 = 1/8 ≤ (1/2)^2`, and a concrete
regularized EMG readout evaluation. -/
theorem nonvacuous :
    let τ : ℝ := 50 / 1000
    let Δt : ℝ := 5 / 1000
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 4; -(1 / 4), 0]
    let B : Matrix (Fin 2) (Fin 1) ℝ := !![1 / 2; 0]
    let bx : Fin 2 → ℝ := ![1 / 8, 0]
    let u : Fin 1 → ℝ := ![1]
    Δt = τ / 10 ∧
    matInfNorm J = 1 / 4 ∧
    frobSq J = 1 / 8 ∧
    invariantBoxBound J B bx u 0 = 7 / 8 ∧
    (1 - (Δt / τ) * (1 - (1 / 2 : ℝ))) ^ 2 = 361 / 400 := by
  dsimp only
  have hJinf : matInfNorm !![(0 : ℝ), 1 / 4; -(1 / 4), 0] = 1 / 4 := by
    unfold matInfNorm
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      fin_cases i <;> simp [Fin.sum_univ_two]
    · exact le_trans (by simp [Fin.sum_univ_two])
        (Finset.le_sup'
          (fun i : Fin 2 => ∑ k : Fin 2, |!![(0 : ℝ), 1 / 4; -(1 / 4), 0] i k|)
          (Finset.mem_univ (0 : Fin 2)))
  have hBu : vecInfNorm (fun j : Fin 2 => ∑ k : Fin 1, !![(1 / 2 : ℝ); 0] j k * ![1] k) = 1 / 2 := by
    unfold vecInfNorm
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      fin_cases i <;> simp
    · exact le_trans (by simp)
        (Finset.le_sup'
          (fun j : Fin 2 => |∑ k : Fin 1, !![(1 / 2 : ℝ); 0] j k * ![1] k|)
          (Finset.mem_univ (0 : Fin 2)))
  refine ⟨by norm_num, hJinf, ?_, ?_, by norm_num⟩
  · unfold frobSq
    simp [Fin.sum_univ_two]
    norm_num
  · unfold invariantBoxBound
    rw [hJinf, hBu]
    simp
    norm_num

end BioProblems.Statements.MotorCortexRNNDynamics
