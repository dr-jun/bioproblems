import Mathlib

/-!
# A Biological Gradient Descent for Prediction Through a Combination of STDP and Homeostatic Plasticity

Formal specification for Mathieu Galtier and Gilles Wainrib (2012/2013),
Neural Computation, arXiv:1206.4812 (q-bio.NC, cs.NE).
Encodes the bilinear STDP + homeostatic plasticity operator decomposition (L253-L261),
the exact complex Fourier exponential-filter convolution identities g_gamma * g'_gamma =
(g_gamma + g'_gamma)/2 and STDP time-derivative identity (L340-L357), exact convexity and
Frobenius-norm gradient descent dissipation of the prediction energy H_u(W) (L199-L215, L379),
causal exponential kernel normalization and time-reversal adjointness (L346-L348), and exact
zero-energy connectivity recovery at W = W* (L199-L202).
-/

namespace BioProblems.STDPHomeostaticGradientDescent

/-- Bilinear STDP + homeostatic plasticity operator delta[x, y] (L253). -/
noncomputable def bioPlasticityOp (gamma l x y xg yg : ℝ) : ℝ :=
  ((gamma + l) / 2) * x * yg - ((gamma - l) / 2) * xg * y

/-- Fourier transform of causal exponential kernel g_gamma(t) = gamma * exp(-gamma t) 1_{t>=0} (L342). -/
noncomputable def gHat (gamma xi : ℝ) : ℂ :=
  (gamma : ℂ) / ((gamma : ℂ) + 2 * Real.pi * Complex.I * (xi : ℂ))

/-- Fourier transform of anticausal exponential kernel g'_gamma(t) = gamma * exp(gamma t) 1_{t<=0} (L342). -/
noncomputable def gPrimeHat (gamma xi : ℝ) : ℂ :=
  (gamma : ℂ) / ((gamma : ℂ) - 2 * Real.pi * Complex.I * (xi : ℂ))

/-- Discrete-time quadratic prediction loss H_u(W) = (1/2) * sum_{t,i} (-l u_{t,i} + (W s_t)_i - xi_{t,i})^2 (L199). -/
noncomputable def predEnergy {T n : ℕ} (l : ℝ)
    (u s xi : Fin T → Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ t : Fin T, ∑ i : Fin n,
    (-l * u t i + (∑ j : Fin n, W i j * s t j) - xi t i) ^ 2

/-- Gradient matrix nabla_W H_u(W) with respect to synaptic weights W (L204-L215). -/
def predEnergyGrad {T n : ℕ} (l : ℝ)
    (u s xi : Fin T → Fin n → ℝ) (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j =>
    ∑ t : Fin T, (-l * u t i + (∑ k : Fin n, W i k * s t k) - xi t i) * s t j)

/-- Frobenius inner product of two n x n matrices. -/
def frobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Statement 1: Exact decomposition of delta[x, y] into antisymmetric STDP and symmetric
    homeostatic parts, plus exact sum/difference symmetrization (L253-L261). -/
def StatementSTDPHomeostaticDecomposition : Prop :=
  ∀ gamma l x y xg yg : ℝ,
    bioPlasticityOp gamma l x y xg yg =
      (gamma / 2) * (x * yg - xg * y) + (l / 2) * (x * yg + xg * y) ∧
    bioPlasticityOp gamma l x y xg yg + bioPlasticityOp gamma l y x yg xg =
      l * (x * yg + y * xg) ∧
    bioPlasticityOp gamma l x y xg yg - bioPlasticityOp gamma l y x yg xg =
      gamma * (x * yg - y * xg)

/-- Statement 2: Exact Fourier kernel identities (L340-L357):
    (1) gHat * gPrimeHat = gamma^2 / (gamma^2 + 4 pi^2 xi^2),
    (2) (gHat + gPrimeHat)/2 = gHat * gPrimeHat,
    (3) gPrimeHat - gHat = (2 pi i xi / gamma) * (gHat + gPrimeHat). -/
def StatementFourierKernelIdentities : Prop :=
  ∀ gamma xi : ℝ, 0 < gamma →
    gHat gamma xi * gPrimeHat gamma xi =
      ((gamma ^ 2 / (gamma ^ 2 + 4 * Real.pi ^ 2 * xi ^ 2) : ℝ) : ℂ) ∧
    (gHat gamma xi + gPrimeHat gamma xi) / 2 = gHat gamma xi * gPrimeHat gamma xi ∧
    gPrimeHat gamma xi - gHat gamma xi =
      (2 * Real.pi * Complex.I * (xi : ℂ) / (gamma : ℂ)) * (gHat gamma xi + gPrimeHat gamma xi)

/-- Statement 3: Exact quadratic Taylor identity (convexity) and non-positive gradient-descent
    dissipation -<nabla H, nabla H> <= 0 of H_u(W) (L199-L215, L379). -/
def StatementGradientDescentConvexity : Prop :=
  ∀ {T n : ℕ} (l : ℝ) (u s xi : Fin T → Fin n → ℝ) (W dW : Matrix (Fin n) (Fin n) ℝ),
    predEnergy l u s xi (W + dW) - predEnergy l u s xi W -
        frobInner (predEnergyGrad l u s xi W) dW =
      (1 / 2 : ℝ) * ∑ t : Fin T, ∑ i : Fin n, (∑ j : Fin n, dW i j * s t j) ^ 2 ∧
    0 ≤ predEnergy l u s xi (W + dW) - predEnergy l u s xi W -
        frobInner (predEnergyGrad l u s xi W) dW ∧
    -frobInner (predEnergyGrad l u s xi W) (predEnergyGrad l u s xi W) ≤ 0

/-- Statement 4: Causal exponential filter positivity and finite-horizon integral 1 - exp(-gamma T)
    in [0, 1), plus discrete convolution time-reversal adjointness (L346-L348). -/
def StatementCausalKernelAndAdjoint : Prop :=
  (∀ gamma T : ℝ, 0 < gamma → 0 ≤ T →
    (∀ t : ℝ, 0 < gamma * Real.exp (-gamma * t)) ∧
    0 ≤ 1 - Real.exp (-gamma * T) ∧
    1 - Real.exp (-gamma * T) < 1 ∧
    deriv (fun t => 1 - Real.exp (-gamma * t)) T = gamma * Real.exp (-gamma * T)) ∧
  (∀ {M : ℕ} (x y : Fin M → ℝ) (k : ℤ → ℝ),
    (∑ s : Fin M, (∑ t : Fin M, x t * k ((t.val : ℤ) - (s.val : ℤ))) * y s) =
      (∑ t : Fin M, x t * (∑ s : Fin M, y s * k ((t.val : ℤ) - (s.val : ℤ)))))

/-- Statement 5: Exact zero-energy and zero-gradient recovery at target connectivity W* (L199-L202). -/
def StatementExactConnectivityRecovery : Prop :=
  ∀ {T n : ℕ} (l : ℝ) (u s : Fin T → Fin n → ℝ) (WStar W : Matrix (Fin n) (Fin n) ℝ),
    let xi : Fin T → Fin n → ℝ := fun t i => -l * u t i + ∑ j : Fin n, WStar i j * s t j
    predEnergy l u s xi WStar = 0 ∧
    predEnergyGrad l u s xi WStar = 0 ∧
    predEnergy l u s xi W =
      (1 / 2 : ℝ) * ∑ t : Fin T, ∑ i : Fin n, (∑ j : Fin n, (W i j - WStar i j) * s t j) ^ 2

theorem nonvacuous :
    ∃ gamma l : ℝ, 0 < gamma ∧ 0 < l ∧ bioPlasticityOp gamma l 1 1 1 1 = l := by
  refine ⟨1, 2, one_pos, by norm_num, ?_⟩
  unfold bioPlasticityOp
  norm_num

end BioProblems.STDPHomeostaticGradientDescent
