import Mathlib

/-!
# Stochastic Neural Field Equations: A Rigorous Footing

Formal specification for Olivier Faugeras and James Inglis (2015),
*Journal of Mathematical Biology* 71(2):259–300
(DOI:10.1007/s00285-014-0807-6, PMC4496531, PMID:25069787).

Encodes all five core analytical pillars of the paper together with verbatim audits
(explicit counterexamples + corrected theorems) of five published errata families:
1. Hilbert-space `Q`-Wiener processes, Example 2.1 Hilbert-Schmidt embedding
   `L_0(U, H) ↪ L_2(Q^{1/2}(U), H)`, corrected boundedness and `H`-Lipschitz estimates
   for the spatially correlated multiplicative noise operator `B(h)(u)` (Eqs. `(2.6)`,
   `(2.14)-(2.15)`), and verbatim audits of Section 2.3's wrong `‖g - h‖_U` norm,
   Section 2.7's missing `C_σ^2` factor below Eq. `(2.15)`, and Eq. `(2.17)` / Remark 2.5's
   false spatial stationarity claim for trace-class `Q` (proving asymptotic variance decay
   to `0` for every trace-class `Q` plus an exact rank-1 Gaussian counterexample).
2. Neural field operator `F` well-posedness (Sections 2.4–2.5, Theorem 2.2):
   the Kuehn–Riedler (2014) counterexample `w(x,y) = (1+|x|)^{-1}(1+|y|)^{-1}` satisfying
   `(C1)` (`= 4`) while failing `(C2)`, sharp Lipschitz constant `1/4` for the sigmoid gain
   `G(a) = (1 + e^{-a})^{-1}`, operator stability and global Lipschitz estimates under both
   Case (i) `(C1)+(C2)` and Case (ii) `(C1')+(C2')`, and verbatim refutation of the missing
   square on `‖g - h‖_{L^2}` in Proof of Theorem 2.2(c)(i).
3. Cortical connectivity kernels (Sections 2.6 & 2.8, Eqs. `(2.11)-(2.13)`, `(2.19)`):
   local Gaussian and Mexican-hat kernels, Example 1 positive-cone spectral-radius lower
   bound, verbatim refutation of Section 2.6's claim that the V1 long-range kernel `w_lr`
   lies in `L^2` (fails both `(C1)` and `(C2)`) with corrected isotropic Gaussian domination,
   and verbatim audit of Section 2.8 Example 2 Eq. `(2.19)` — refuting both its sign-flipped
   convolution for asymmetric homogeneous kernels (`w(u) = exp(-(u-4)^2/2)` violates `(C1')`
   by `> 100×` at `y = -4`) and its false Schwartz-space claim (`w(x) = (1+x^2)^{-2}` fails
   `C^3` at `ξ = 0`), restored by the positive Neumann-series weight built from `|w(-u)|`.
4. Walsh spatially smoothed white noise, Picard iteration, and Hölder regularity
   (Sections 3.1–3.4, Lemmas 3.3–3.4, Remark 3.5, Theorems 3.7, 3.8, 3.10):
   spatial covariance symmetry/positivity/peak, exact Gaussian 2nd & 4th moments with
   verbatim refutation of Lemma 3.3 proof's `‖φ‖_{L^2}^2` exponent erratum, exact Nikolskii
   `α = 1/2` shift norm for `φ = 1_{[0,1]}`, Gronwall uniqueness, Picard `t^n / n!` decay
   and `L^2`-Cauchy convergence (Eq. `(3.14)`), and Theorem 3.10's `2^{2(p-1)}` factor and
   spatial Gronwall inequality.
5. Equivalence Theorem 4.1 & Example 4.2 (Section 4 & Appendix Eqs. `(4.1)-(4.3)`, `(6.1)-(6.4)`):
   Hilbert-Schmidt property `B(h) ∈ L_2(U, H)` restoring exact equivalence against the
   cylindrical Wiener process `W_cyl` (or rescaled `B ∘ J^{-1}` against trace-class `W`),
   verbatim refutation of Theorem 4.1 & Appendix Eq. `(6.3)` for trace-class `Q` with
   unscaled `B`, and closed-form `(C1')` weight `ρ(y) = exp(-α|y|)` for Example 4.2's
   Bressloff–Webber exponential kernel.
-/

namespace BioProblems.StochasticNeuralFieldRigorous

/-- Nonlocal neural field integral operator `F(h)(x) = ∫ w(x, y) G(h(y)) dy` (Eq. `(2.7)`). -/
noncomputable def neuralFieldOp (w : ℝ → ℝ → ℝ) (G h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, w x y * G (h y)

/-- Spatially correlated multiplicative noise operator
    `B(h)(u)(x) = σ(h(x)) ∫ φ(x - y) u(y) dy` (Eqs. `(2.6)`, `(2.14)`). -/
noncomputable def noiseOp (σ φ h u : ℝ → ℝ) (x : ℝ) : ℝ :=
  σ (h x) * ∫ y : ℝ, φ (x - y) * u y

/-- Squared `L^2(ℝ)` norm `∫ |f(x)|^2 dx`. -/
noncomputable def l2NormSq (f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (f x) ^ 2

/-- Squared weighted `L^2(ℝ, ρ)` norm `∫ |f(x)|^2 ρ(x) dx`. -/
noncomputable def weightedL2NormSq (ρ f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, (f x) ^ 2 * ρ x

/-- `L^1(ℝ)` norm `∫ |f(x)| dx`. -/
noncomputable def l1Norm (f : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, |f x|

/-- Standard sigmoid nonlinear gain function `G(a) = (1 + e^{-a})^{-1}` (Section 2.3). -/
noncomputable def sigmoidGain (a : ℝ) : ℝ :=
  1 / (1 + Real.exp (-a))

/-- Kuehn–Riedler (2014) counterexample kernel `w(x, y) = (1 + |x|)^{-1}(1 + |y|)^{-1}`
    (Section 2.4, Eq. `(2.8)`). -/
noncomputable def kuehnRiedlerKernel (x y : ℝ) : ℝ :=
  1 / ((1 + |x|) * (1 + |y|))

/-- Admissible bounded globally Lipschitz gain `clamp_{[-1, 1]}(a)` (`C_G = 1`). -/
def clampUnit (a : ℝ) : ℝ :=
  max (-1) (min 1 a)

/-- Normalized 1D Gaussian `L^2(ℝ)` basis function `e_0(z) = π^{-1/4} exp(-z^2 / 2)`. -/
noncomputable def unitGaussBasis (z : ℝ) : ℝ :=
  Real.pi ^ (-(1 / 4 : ℝ)) * Real.exp (-(z ^ 2) / 2)

/-- Local isotropic homogeneous Gaussian neural field kernel `w_loc` (Eq. `(2.11)`). -/
noncomputable def localGaussKernel (K β x y : ℝ) : ℝ :=
  K * Real.exp (-((x - y) ^ 2) / (2 * β ^ 2))

/-- Homogeneous Mexican-hat neural field kernel `w_mh` (Eq. `(2.13)`). -/
noncomputable def mexicanHatKernel (K1 K2 β1 β2 x y : ℝ) : ℝ :=
  K1 * Real.exp (-((x - y) ^ 2) / (2 * β1 ^ 2)) -
    K2 * Real.exp (-((x - y) ^ 2) / (2 * β2 ^ 2))

/-- Bressloff–Webber exponential connectivity kernel `w(x, y) = (1 / (2β)) exp(-|x - y| / β)`
    (Example 4.2). -/
noncomputable def expKernelBW (β x y : ℝ) : ℝ :=
  (1 / (2 * β)) * Real.exp (-|x - y| / β)

/-- Anisotropic 2D long-range V1 envelope `A(χ, u) = exp(-((1-χ)^2 u_1^2 + u_2^2)/(2 β_lr^2))`
    (Section 2.6). -/
noncomputable def anisoEnvelopeV1 (χ βlr u1 u2 : ℝ) : ℝ :=
  Real.exp (-(((1 - χ) ^ 2 * u1 ^ 2 + u2 ^ 2) / (2 * βlr ^ 2)))

/-- Planar rotation `R_α(u_1, u_2)` by angle `α` (Section 2.6). -/
noncomputable def rot2D (α u1 u2 : ℝ) : ℝ × ℝ :=
  (Real.cos α * u1 - Real.sin α * u2, Real.sin α * u1 + Real.cos α * u2)

/-- 1D zero-mean Gaussian density `G_β(t) = (1 / (√(2π) β)) exp(-t^2 / (2 β^2))`
    (Section 2.6). -/
noncomputable def gaussDensity1D (β t : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * β)) * Real.exp (-(t ^ 2) / (2 * β ^ 2))

/-- Primary visual area long-range connectivity kernel `w_lr(x, y)` (Section 2.6). -/
noncomputable def v1LongRangeKernel (εlr χ βlr βθ : ℝ) (θ : ℝ × ℝ → ℝ) (x y : ℝ × ℝ) : ℝ :=
  let r := rot2D (-2 * θ x) (x.1 - y.1) (x.2 - y.2)
  εlr * anisoEnvelopeV1 χ βlr r.1 r.2 * gaussDensity1D βθ (θ x - θ y)

/-- Iterated positive integral operator `J^k f` from Section 2.8 Example 1. -/
noncomputable def iteratePosKernel (K : ℝ → ℝ → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | k + 1, f => fun y => ∫ x : ℝ, K x y * iteratePosKernel K k f x

/-- Asymmetric shifted Gaussian kernel `w(u) = exp(-(u - c)^2 / 2)` for Example 2 Eq. `(2.19)`
    audit. -/
noncomputable def shiftedGaussKernel (c u : ℝ) : ℝ :=
  Real.exp (-((u - c) ^ 2) / 2)

/-- Closed-form `n`-th Gaussian Neumann-series term `Λ^{-(n+1)} (z * v^{*n})(x)` for
    `z(x) = exp(-x^2/2)` and `v(u) = exp(-(u-c)^2/2)`. -/
noncomputable def neumannGaussTerm (Lam c : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 / Lam ^ (n + 1)) *
    ((2 * Real.pi) ^ ((n : ℝ) / 2) / Real.sqrt ((n : ℝ) + 1)) *
    Real.exp (-((x - (n : ℝ) * c) ^ 2) / (2 * ((n : ℝ) + 1)))

/-- Exact inverse Fourier transform `ρ = F^{-1} ρ_hat` defined by printed Eq. `(2.19)` for
    the shifted Gaussian kernel `w(u) = exp(-(u - c)^2 / 2)` with `Λ_w = √(2π) + 1`. -/
noncomputable def rhoPrintedEq219 (c x : ℝ) : ℝ :=
  ∑' n : ℕ, neumannGaussTerm (Real.sqrt (2 * Real.pi) + 1) c n x

/-- Corrected positive Neumann-series weight using reflected kernel `ṽ(u) = |w(-u)|`. -/
noncomputable def rhoCorrectedEq219 (c x : ℝ) : ℝ :=
  ∑' n : ℕ, neumannGaussTerm (Real.sqrt (2 * Real.pi) + 1) (-c) n x

/-- Even algebraic kernel `w(x) = (1 + x^2)^{-2}` satisfying all Example 2 hypotheses (`N = 1`). -/
noncomputable def algKernel (x : ℝ) : ℝ :=
  1 / (1 + x ^ 2) ^ 2

/-- Exact Fourier transform `F[algKernel](ξ) = (π / 2)(1 + 2π|ξ|) exp(-2π|ξ|)`. -/
noncomputable def algKernelFT (ξ : ℝ) : ℝ :=
  (Real.pi / 2) * (1 + 2 * Real.pi * |ξ|) * Real.exp (-(2 * Real.pi * |ξ|))

/-- Eq. `(2.19)` Fourier-domain weight `ρ_hat(ξ) = F[z](ξ) / (Λ_w - F[w](ξ))` for `algKernel`
    with `Λ_w = π / 2 + 1`. -/
noncomputable def rhoHatAlg (ξ : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * Real.exp (-(2 * Real.pi ^ 2 * ξ ^ 2))) /
    ((Real.pi / 2 + 1) - algKernelFT ξ)

/-- Zero-mean 1D Gaussian density with variance `v > 0`. -/
noncomputable def gaussPDF (v x : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-(x ^ 2) / (2 * v))

/-- Indicator function `1_{[0, 1]}` on `ℝ` (Remark 3.5 Nikolskii witness). -/
noncomputable def indUnit (x : ℝ) : ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) x

/-- Exact Ornstein–Uhlenbeck variance time factor `∫_0^t exp(-2(t - s)) ds = (1 - e^{-2t}) / 2`. -/
noncomputable def timeVarFactor (t : ℝ) : ℝ :=
  (1 - Real.exp (-(2 * t))) / 2

/-- Statement 1: Hilbert-space `Q`-Wiener Hilbert-Schmidt embedding (Example 2.1),
    corrected boundedness and `H`-Lipschitz estimates for `B(h)(u)` (Eqs. `(2.14)-(2.15)`),
    verbatim audits of Section 2.7's missing `C_σ^2` factor and Section 2.3's wrong
    `‖g - h‖_U` norm, and refutation of Eq. `(2.17)`'s spatial stationarity claim for
    trace-class `Q` (exact rank-1 Gaussian counterexample + general trace-class decay to `0`). -/
def StatementQWienerHilbertSchmidtAndNoiseCovarianceAudit : Prop :=
  (∀ {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (B : U →L[ℝ] H) (e : ℕ → U) (lam : ℕ → ℝ),
      (∀ k, ‖e k‖ ≤ 1) → (∀ k, 0 ≤ lam k) → Summable lam →
      Summable (fun k => ‖B (Real.sqrt (lam k) • e k)‖ ^ 2) ∧
      ∑' k, ‖B (Real.sqrt (lam k) • e k)‖ ^ 2 ≤ ‖B‖ ^ 2 * ∑' k, lam k) ∧
  (∀ (Cσ : ℝ) (σ φ ρ g h u : ℝ → ℝ),
      0 ≤ Cσ →
      (∀ a b, |σ a - σ b| ≤ Cσ * |a - b|) →
      (∀ a, |σ a| ≤ Cσ * (1 + |a|)) →
      (∀ x, 0 ≤ ρ x) →
      MeasureTheory.AEStronglyMeasurable φ MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable u MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable (noiseOp σ φ h u) MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable (fun x => noiseOp σ φ g u x - noiseOp σ φ h u x)
        MeasureTheory.volume →
      MeasureTheory.Integrable ρ MeasureTheory.volume →
      MeasureTheory.Integrable (fun x => (φ x) ^ 2) MeasureTheory.volume →
      MeasureTheory.Integrable (fun x => (u x) ^ 2) MeasureTheory.volume →
      MeasureTheory.Integrable (fun x => (h x) ^ 2 * ρ x) MeasureTheory.volume →
      MeasureTheory.Integrable (fun x => (g x - h x) ^ 2 * ρ x) MeasureTheory.volume →
      weightedL2NormSq ρ (noiseOp σ φ h u) ≤
        2 * Cσ ^ 2 * l2NormSq u * l2NormSq φ * (l1Norm ρ + weightedL2NormSq ρ h) ∧
      weightedL2NormSq ρ (fun x => noiseOp σ φ g u x - noiseOp σ φ h u x) ≤
        Cσ ^ 2 * l2NormSq φ * l2NormSq u * weightedL2NormSq ρ (fun x => g x - h x)) ∧
  (let σ : ℝ → ℝ := fun _ => 3
   let h : ℝ → ℝ := fun _ => 0
   let ρ : ℝ → ℝ := indUnit
   let φ : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ))
   let u : ℝ → ℝ := indUnit
   (∀ a b, |σ a - σ b| ≤ 3 * |a - b|) ∧
   (∀ a, |σ a| ≤ 3 * (1 + |a|)) ∧
   weightedL2NormSq ρ (noiseOp σ φ h u) = 9 ∧
   2 * l2NormSq u * l2NormSq φ * (l1Norm ρ + weightedL2NormSq ρ h) = 4 ∧
   2 * (3 : ℝ) ^ 2 * l2NormSq u * l2NormSq φ * (l1Norm ρ + weightedL2NormSq ρ h) = 36) ∧
  (let ρ : ℝ → ℝ := fun x => Real.exp (-(x ^ 2) / 2)
   weightedL2NormSq ρ (fun _ => (1 : ℝ) - 0) = Real.sqrt (2 * Real.pi) ∧
   ¬ MeasureTheory.Integrable (fun _ : ℝ => ((1 : ℝ) - 0) ^ 2) MeasureTheory.volume) ∧
  (l2NormSq unitGaussBasis = 1 ∧
   (∀ x y : ℝ,
     (∫ z : ℝ, unitGaussBasis (x - z) * unitGaussBasis z) *
       (∫ z : ℝ, unitGaussBasis (y - z) * unitGaussBasis z) =
       Real.exp (-((x ^ 2 + y ^ 2) / 4)) ∧
     ∫ z : ℝ, unitGaussBasis (x - z) * unitGaussBasis (y - z) =
       Real.exp (-((x - y) ^ 2) / 4)) ∧
   Real.exp (-(((2 : ℝ) ^ 2 + (2 : ℝ) ^ 2) / 4)) <
     Real.exp (-(((2 : ℝ) - (2 : ℝ)) ^ 2) / 4)) ∧
  (∀ (φ : ℝ → ℝ) (e : ℕ → ℝ → ℝ) (lam : ℕ → ℝ),
      MeasureTheory.AEStronglyMeasurable φ MeasureTheory.volume →
      MeasureTheory.Integrable (fun z => (φ z) ^ 2) MeasureTheory.volume →
      (∀ k, MeasureTheory.AEStronglyMeasurable (e k) MeasureTheory.volume) →
      (∀ k, MeasureTheory.Integrable (fun z => (e k z) ^ 2) MeasureTheory.volume) →
      (∀ k, l2NormSq (e k) ≤ 1) →
      (∀ k, 0 ≤ lam k) →
      Summable lam →
      Filter.Tendsto
        (fun x : ℝ => ∑' k : ℕ, lam k * (∫ z : ℝ, φ (x - z) * e k z) ^ 2)
        Filter.atTop (nhds 0))

/-- Statement 2: Neural field operator well-posedness (Sections 2.4–2.5, Theorem 2.2):
    Kuehn–Riedler (2014) counterexample `(C1) = 4` vs failing `(C2)`, sharp `1/4`-Lipschitz
    sigmoid gain, Theorem 2.2(a),(c) stability and global Lipschitz bounds for Cases (i) & (ii),
    and verbatim refutation of Proof of Theorem 2.2(c)(i)'s missing square on `‖g - h‖_{L^2}`. -/
def StatementNeuralFieldOperatorWellPosednessAndKuehnRiedlerAudit : Prop :=
  ((∫ x : ℝ, ∫ y : ℝ, (kuehnRiedlerKernel x y) ^ 2) = 4 ∧
   ∀ x : ℝ, ¬ MeasureTheory.Integrable (fun y : ℝ => kuehnRiedlerKernel x y) MeasureTheory.volume) ∧
  ((∀ a : ℝ, 0 < sigmoidGain a ∧ sigmoidGain a < 1 ∧
      HasDerivAt sigmoidGain (sigmoidGain a * (1 - sigmoidGain a)) a) ∧
   (∀ a b : ℝ, |sigmoidGain a - sigmoidGain b| ≤ (1 / 4 : ℝ) * |a - b|) ∧
   sigmoidGain 0 * (1 - sigmoidGain 0) = 1 / 4) ∧
  (∀ (CG : ℝ) (w : ℝ → ℝ → ℝ) (G g h : ℝ → ℝ),
      0 ≤ CG →
      (∀ a, |G a| ≤ CG) →
      (∀ a b, |G a - G b| ≤ CG * |a - b|) →
      (∀ x, MeasureTheory.Integrable (fun y => w x y) MeasureTheory.volume) →
      (∀ x, MeasureTheory.Integrable (fun y => (w x y) ^ 2) MeasureTheory.volume) →
      MeasureTheory.Integrable (fun x => (l1Norm (w x)) ^ 2) MeasureTheory.volume →
      MeasureTheory.Integrable (fun x => ∫ y : ℝ, (w x y) ^ 2) MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable h MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable (neuralFieldOp w G h) MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable
        (fun x => neuralFieldOp w G g x - neuralFieldOp w G h x) MeasureTheory.volume →
      MeasureTheory.Integrable (fun y => (g y - h y) ^ 2) MeasureTheory.volume →
      (∀ x, MeasureTheory.Integrable (fun y => w x y * G (h y)) MeasureTheory.volume) →
      (∀ x, MeasureTheory.Integrable (fun y => w x y * G (g y)) MeasureTheory.volume) →
      l2NormSq (neuralFieldOp w G h) ≤ CG ^ 2 * ∫ x : ℝ, (l1Norm (w x)) ^ 2 ∧
      l2NormSq (fun x => neuralFieldOp w G g x - neuralFieldOp w G h x) ≤
        CG ^ 2 * (∫ x : ℝ, ∫ y : ℝ, (w x y) ^ 2) * l2NormSq (fun y => g y - h y)) ∧
  (∀ (CG Cw Lam : ℝ) (w : ℝ → ℝ → ℝ) (ρw G g h : ℝ → ℝ),
      0 ≤ CG → 0 ≤ Cw → 0 ≤ Lam →
      (∀ a, |G a| ≤ CG) →
      (∀ a b, |G a - G b| ≤ CG * |a - b|) →
      (∀ x, 0 ≤ ρw x) →
      MeasureTheory.Integrable ρw MeasureTheory.volume →
      (∀ x, MeasureTheory.Integrable (fun y => w x y) MeasureTheory.volume) →
      (∀ x, l1Norm (w x) ≤ Cw) →
      (∀ y, ∫ x : ℝ, |w x y| * ρw x ≤ Lam * ρw y) →
      MeasureTheory.Integrable
        (Function.uncurry fun x y : ℝ => |w x y| * (g y - h y) ^ 2 * ρw x)
        (MeasureTheory.volume.prod MeasureTheory.volume) →
      MeasureTheory.Integrable (fun y => (g y - h y) ^ 2 * ρw y) MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable h MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable (neuralFieldOp w G h) MeasureTheory.volume →
      MeasureTheory.AEStronglyMeasurable
        (fun x => neuralFieldOp w G g x - neuralFieldOp w G h x) MeasureTheory.volume →
      (∀ x, MeasureTheory.Integrable (fun y => w x y * G (h y)) MeasureTheory.volume) →
      (∀ x, MeasureTheory.Integrable (fun y => w x y * G (g y)) MeasureTheory.volume) →
      weightedL2NormSq ρw (neuralFieldOp w G h) ≤ CG ^ 2 * Cw ^ 2 * l1Norm ρw ∧
      weightedL2NormSq ρw (fun x => neuralFieldOp w G g x - neuralFieldOp w G h x) ≤
        CG ^ 2 * Lam * Cw * weightedL2NormSq ρw (fun y => g y - h y)) ∧
  (let ind4 : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 4) (fun _ => (1 : ℝ))
   let wBox : ℝ → ℝ → ℝ := fun x y => ind4 x * ind4 y
   let hZero : ℝ → ℝ := fun _ => 0
   (∀ a, |clampUnit a| ≤ 1) ∧
   (∀ a b, |clampUnit a - clampUnit b| ≤ |a - b|) ∧
   (∫ x : ℝ, ∫ y : ℝ, (wBox x y) ^ 2) = 16 ∧
   Real.sqrt (l2NormSq (fun y => ind4 y - hZero y)) = 2 ∧
   l2NormSq (fun y => ind4 y - hZero y) = 4 ∧
   l2NormSq (fun x => neuralFieldOp wBox clampUnit ind4 x - neuralFieldOp wBox clampUnit hZero x) =
     64 ∧
   (1 : ℝ) ^ 2 * 16 * 2 < 64 ∧
   (1 : ℝ) ^ 2 * 16 * 4 = 64)

/-- Statement 3: Cortical connectivity kernels (Sections 2.6 & 2.8):
    Gaussian local kernel and Mexican-hat local excitation / remote inhibition, Example 1
    positive-cone spectral-radius lower bound, verbatim refutation of Section 2.6's
    `w_lr ∈ L^2` claim with corrected isotropic Gaussian domination, and verbatim audit of
    Section 2.8 Example 2 Eq. `(2.19)` (asymmetric sign-flip counterexample + positive
    Neumann-series fix + non-Schwartz counterexample `w(x) = (1 + x^2)^{-2}`). -/
def StatementVisualCortexKernelsAndHomogeneousWeightAudit : Prop :=
  ((∀ K β x : ℝ, 0 < K → 0 < β →
      (∫ y : ℝ, localGaussKernel K β x y) = K * Real.sqrt (2 * Real.pi) * β) ∧
   (∀ K β : ℝ, 0 < K → 0 < β →
      ¬ MeasureTheory.Integrable (fun x : ℝ => (l1Norm (localGaussKernel K β x)) ^ 2)
        MeasureTheory.volume) ∧
   (∀ K1 K2 β1 β2 : ℝ, 0 < K2 → K2 < K1 → 0 < β1 → β1 < β2 →
      let uStar := Real.sqrt (2 * β1 ^ 2 * β2 ^ 2 * Real.log (K1 / K2) / (β2 ^ 2 - β1 ^ 2))
      0 < uStar ∧
      mexicanHatKernel K1 K2 β1 β2 uStar 0 = 0 ∧
      (∀ u : ℝ, |u| < uStar → 0 < mexicanHatKernel K1 K2 β1 β2 u 0) ∧
      (∀ u : ℝ, uStar < |u| → mexicanHatKernel K1 K2 β1 β2 u 0 < 0))) ∧
  (∀ (K : ℝ → ℝ → ℝ) (Ω : Set ℝ) (m : ℝ),
      MeasurableSet Ω →
      0 < m →
      (∀ x y, 0 ≤ K x y) →
      (∀ y ∈ Ω, m ≤ ∫ x in Ω, K x y) →
      (∀ (k : ℕ) (y : ℝ),
        MeasureTheory.Integrable
          (fun x => K x y * iteratePosKernel K k (Set.indicator Ω (fun _ => (1 : ℝ))) x)
          MeasureTheory.volume) →
      ∀ (k : ℕ) (y : ℝ),
        0 ≤ iteratePosKernel K k (Set.indicator Ω (fun _ => (1 : ℝ))) y ∧
        (y ∈ Ω → m ^ k ≤ iteratePosKernel K k (Set.indicator Ω (fun _ => (1 : ℝ))) y)) ∧
  ((∀ χ βlr α : ℝ, ∀ x : ℝ × ℝ, 0 ≤ χ → χ < 1 → 0 < βlr →
      (∫ y : ℝ × ℝ,
        (anisoEnvelopeV1 χ βlr
          (rot2D α (x.1 - y.1) (x.2 - y.2)).1
          (rot2D α (x.1 - y.1) (x.2 - y.2)).2) ^ 2) =
        Real.pi * βlr ^ 2 / (1 - χ) ∧
      (∫ y : ℝ × ℝ,
        anisoEnvelopeV1 χ βlr
          (rot2D α (x.1 - y.1) (x.2 - y.2)).1
          (rot2D α (x.1 - y.1) (x.2 - y.2)).2) =
        2 * Real.pi * βlr ^ 2 / (1 - χ)) ∧
   (∀ (εlr χ βlr βθ : ℝ) (θ : ℝ × ℝ → ℝ),
      0 < εlr → 0 ≤ χ → χ < 1 → 0 < βlr → 0 < βθ →
      Measurable θ →
      (∀ p, 0 ≤ θ p ∧ θ p < Real.pi) →
      (∀ x : ℝ × ℝ,
        (εlr ^ 2 * βlr ^ 2 / (2 * (1 - χ) * βθ ^ 2)) * Real.exp (-(Real.pi ^ 2 / βθ ^ 2)) ≤
          ∫ y : ℝ × ℝ, (v1LongRangeKernel εlr χ βlr βθ θ x y) ^ 2 ∧
        (εlr * Real.sqrt (2 * Real.pi) * βlr ^ 2 / ((1 - χ) * βθ)) *
          Real.exp (-(Real.pi ^ 2 / (2 * βθ ^ 2))) ≤
          ∫ y : ℝ × ℝ, |v1LongRangeKernel εlr χ βlr βθ θ x y|) ∧
      ¬ MeasureTheory.Integrable
          (fun x : ℝ × ℝ => ∫ y : ℝ × ℝ, (v1LongRangeKernel εlr χ βlr βθ θ x y) ^ 2)
          MeasureTheory.volume ∧
      ¬ MeasureTheory.Integrable
          (fun x : ℝ × ℝ => (∫ y : ℝ × ℝ, |v1LongRangeKernel εlr χ βlr βθ θ x y|) ^ 2)
          MeasureTheory.volume ∧
      (∀ x y : ℝ × ℝ,
        0 ≤ v1LongRangeKernel εlr χ βlr βθ θ x y ∧
        v1LongRangeKernel εlr χ βlr βθ θ x y ≤
          (εlr / (Real.sqrt (2 * Real.pi) * βθ)) *
            Real.exp (-((1 - χ) ^ 2 * ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * βlr ^ 2)))))) ∧
  (let Lam := Real.sqrt (2 * Real.pi) + 1
   (∀ y : ℝ,
     Lam * rhoPrintedEq219 4 y -
       ∫ x : ℝ, shiftedGaussKernel 4 (y - x) * rhoPrintedEq219 4 x = Real.exp (-(y ^ 2) / 2)) ∧
   Lam * rhoPrintedEq219 4 (-4) ≤ Lam * Real.exp (-8) ∧
   Real.sqrt Real.pi / Lam ≤
     ∫ x : ℝ, shiftedGaussKernel 4 (x - (-4)) * rhoPrintedEq219 4 x ∧
   Lam * Real.exp (-8) < Real.sqrt Real.pi / Lam ∧
   (∀ y : ℝ, 0 < rhoCorrectedEq219 4 y) ∧
   MeasureTheory.Integrable (rhoCorrectedEq219 4) MeasureTheory.volume ∧
   (∫ x : ℝ, rhoCorrectedEq219 4 x) = Real.sqrt (2 * Real.pi) ∧
   (∀ y : ℝ,
     Lam * rhoCorrectedEq219 4 y -
       ∫ x : ℝ, shiftedGaussKernel 4 (x - y) * rhoCorrectedEq219 4 x = Real.exp (-(y ^ 2) / 2))) ∧
  ((∫ x : ℝ, algKernel x) = Real.pi / 2 ∧
   (∫ x : ℝ, x ^ 2 * algKernel x) = Real.pi / 2 ∧
   (∀ ξ : ℝ,
     FourierTransform.fourier (fun x : ℝ => (algKernel x : ℂ)) ξ = (algKernelFT ξ : ℂ)) ∧
   ¬ DifferentiableAt ℝ (deriv (deriv rhoHatAlg)) 0)

/-- Statement 4: Walsh spatially smoothed white noise, Picard iteration, and Hölder regularity
    (Sections 3.1–3.4, Lemmas 3.3–3.4, Remark 3.5, Theorems 3.7, 3.8, 3.10):
    spatial covariance properties, exact Gaussian 2nd & 4th moments and refutation of
    Lemma 3.3 proof's `‖φ‖_{L^2}^2` exponent erratum, exact Nikolskii `α = 1/2` shift norm
    for `1_{[0, 1]}`, Gronwall uniqueness, Picard `t^n / n!` convergence (Eq. `(3.14)`), and
    Theorem 3.10's `2^{2(p-1)}` factor and spatial Gronwall bound. -/
def StatementWalshPicardContractionGronwallAndHolderRegularity : Prop :=
  (∀ (φ : ℝ → ℝ),
      MeasureTheory.AEStronglyMeasurable φ MeasureTheory.volume →
      MeasureTheory.Integrable (fun z => (φ z) ^ 2) MeasureTheory.volume →
      (∀ x y : ℝ,
        ∫ z : ℝ, φ (x - z) * φ (y - z) = ∫ z : ℝ, φ (y - z) * φ (x - z)) ∧
      (∀ x y a : ℝ,
        ∫ z : ℝ, φ ((x + a) - z) * φ ((y + a) - z) = ∫ z : ℝ, φ (x - z) * φ (y - z)) ∧
      (∀ x y : ℝ,
        |∫ z : ℝ, φ (x - z) * φ (y - z)| ≤ l2NormSq φ) ∧
      (∀ (m : ℕ) (c xs : Fin m → ℝ),
        0 ≤ ∑ i : Fin m, ∑ j : Fin m,
          c i * c j * ∫ z : ℝ, φ (xs i - z) * φ (xs j - z))) ∧
  ((∀ v : ℝ, 0 < v →
      (∫ x : ℝ, gaussPDF v x) = 1 ∧
      (∫ x : ℝ, x ^ 2 * gaussPDF v x) = v ∧
      (∫ x : ℝ, x ^ 4 * gaussPDF v x) = 3 * v ^ 2) ∧
   (∀ c4 s t M : ℝ, 0 < c4 → s < t → Real.sqrt (c4 / 3) < M →
      c4 * M ^ 2 * (t - s) ^ 2 < 3 * M ^ 4 * (t - s) ^ 2)) ∧
  ((∀ z : ℝ, l2NormSq (fun y => indUnit y - indUnit (y + z)) = 2 * min |z| 1) ∧
   (∀ z : ℝ, Real.sqrt (l2NormSq (fun y => indUnit y - indUnit (y + z))) ≤
      Real.sqrt 2 * Real.sqrt |z|) ∧
   (∀ α C : ℝ, 1 / 2 < α → 0 ≤ C →
      ∃ z : ℝ, 0 < z ∧ C * z ^ α < Real.sqrt (l2NormSq (fun y => indUnit y - indUnit (y + z))))) ∧
  ((∀ (T M : ℝ) (H : ℝ → ℝ),
      0 ≤ T → 0 ≤ M →
      ContinuousOn H (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ H t ∧ H t ≤ M * ∫ s in (0 : ℝ)..t, H s) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, H t = 0) ∧
   (∀ (T M B : ℝ) (H : ℕ → ℝ → ℝ),
      0 ≤ T → 0 ≤ M → 0 ≤ B →
      (∀ n, ContinuousOn (H n) (Set.Icc 0 T)) →
      (∀ n, ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ H n t) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, H 0 t ≤ B) →
      (∀ n, ∀ t ∈ Set.Icc (0 : ℝ) T, H (n + 1) t ≤ M * ∫ s in (0 : ℝ)..t, H n s) →
      (∀ n, ∀ t ∈ Set.Icc (0 : ℝ) T, H n t ≤ B * (M * t) ^ n / (n.factorial : ℝ)) ∧
      Summable (fun n : ℕ => Real.sqrt (H n T)))) ∧
  ((∀ (p : ℕ) (a b : ℝ), 2 ≤ p → 0 ≤ a → 0 ≤ b →
      (a + b) ^ p ≤ (2 : ℝ) ^ (p - 1) * (a ^ p + b ^ p)) ∧
   (∀ (T A L : ℝ) (ψ : ℝ → ℝ),
      0 ≤ T → 0 ≤ A → 0 ≤ L →
      ContinuousOn ψ (Set.Icc 0 T) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ ψ t ∧ ψ t ≤ A + L * ∫ s in (0 : ℝ)..t, ψ s) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, ψ t ≤ A * Real.exp (L * t)))

/-- Statement 5: Equivalence Theorem 4.1 audit (cylindrical vs trace-class `Q`-Wiener) &
    Example 4.2 (Section 4 & Appendix Eqs. `(4.1)-(4.3)`, `(6.1)-(6.4)`):
    Hilbert-Schmidt property `B(h) ∈ L_2(U, H)`, exact time-variance factor and cylindrical /
    rescaled-`Q` equivalence with Walsh's integral, verbatim refutation of Theorem 4.1 and
    Appendix Eq. `(6.3)` for trace-class `Q` with unscaled `B` (mode discrepancy, global
    shortfall for `Tr(Q) < 1`, and asymptotic spatial decay for every trace-class `Q`), and
    closed-form `(C1')` weight `ρ(y) = exp(-α|y|)` for Example 4.2's Bressloff–Webber kernel. -/
def StatementEquivalenceTheorem41AndCylindricalTraceClassAudit : Prop :=
  (∀ (Cσ : ℝ) (σ φ ρ h : ℝ → ℝ) (e : ℕ → ℝ → ℝ),
      0 ≤ Cσ →
      (∀ a, |σ a| ≤ Cσ * (1 + |a|)) →
      (∀ x, 0 ≤ ρ x) →
      MeasureTheory.AEStronglyMeasurable φ MeasureTheory.volume →
      MeasureTheory.Integrable (fun z => (φ z) ^ 2) MeasureTheory.volume →
      MeasureTheory.Integrable ρ MeasureTheory.volume →
      MeasureTheory.Integrable (fun x => (h x) ^ 2 * ρ x) MeasureTheory.volume →
      MeasureTheory.Integrable (fun x => (σ (h x)) ^ 2 * ρ x) MeasureTheory.volume →
      (∀ k, MeasureTheory.AEStronglyMeasurable (noiseOp σ φ h (e k)) MeasureTheory.volume) →
      (∀ k, MeasureTheory.Integrable
        (fun x => (noiseOp σ φ h (e k) x) ^ 2 * ρ x) MeasureTheory.volume) →
      (∀ x, Summable (fun k : ℕ => (∫ y : ℝ, φ (x - y) * e k y) ^ 2)) →
      (∀ x, ∑' k : ℕ, (∫ y : ℝ, φ (x - y) * e k y) ^ 2 = l2NormSq φ) →
      (∑' k : ℕ, weightedL2NormSq ρ (noiseOp σ φ h (e k))) =
        l2NormSq φ * ∫ x : ℝ, (σ (h x)) ^ 2 * ρ x ∧
      l2NormSq φ * ∫ x : ℝ, (σ (h x)) ^ 2 * ρ x ≤
        2 * Cσ ^ 2 * l2NormSq φ * (l1Norm ρ + weightedL2NormSq ρ h)) ∧
  ((∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, Real.exp (-(2 * (t - s)))) = timeVarFactor t) ∧
   (∀ t : ℝ, 0 < t → 0 < timeVarFactor t) ∧
   (∀ (t : ℝ) (φ : ℝ → ℝ) (e : ℕ → ℝ → ℝ) (lam : ℕ → ℝ) (x : ℝ),
      (∀ k, 0 < lam k) →
      (∑' k : ℕ, (∫ y : ℝ, φ (x - y) * e k y) ^ 2) = l2NormSq φ →
      timeVarFactor t *
        ∑' k : ℕ, (Real.sqrt (lam k) * ((1 / Real.sqrt (lam k)) *
          ∫ y : ℝ, φ (x - y) * e k y)) ^ 2 =
        timeVarFactor t * l2NormSq φ)) ∧
  ((∀ (t : ℝ) (e : ℕ → ℝ → ℝ),
      0 < t →
      e 0 = unitGaussBasis →
      (∀ k, k ≠ 0 → ∫ z : ℝ, unitGaussBasis (-z) * e k z = 0) →
      let lam : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 1)
      (∑' k : ℕ, lam k) = 1 ∧
      timeVarFactor t * ∑' k : ℕ, lam k * (∫ z : ℝ, unitGaussBasis (0 - z) * e k z) ^ 2 =
        timeVarFactor t / 2 ∧
      timeVarFactor t / 2 < timeVarFactor t * l2NormSq unitGaussBasis ∧
      timeVarFactor t *
        ∑' k : ℕ, (Real.sqrt (lam k) - 1) ^ 2 *
          (∫ z : ℝ, unitGaussBasis (0 - z) * e k z) ^ 2 =
        timeVarFactor t * (1 - 1 / Real.sqrt 2) ^ 2 ∧
      0 < timeVarFactor t * (1 - 1 / Real.sqrt 2) ^ 2) ∧
   (∀ (t : ℝ) (φ : ℝ → ℝ) (e : ℕ → ℝ → ℝ) (lam : ℕ → ℝ),
      0 < t →
      MeasureTheory.AEStronglyMeasurable φ MeasureTheory.volume →
      MeasureTheory.Integrable (fun z => (φ z) ^ 2) MeasureTheory.volume →
      0 < l2NormSq φ →
      (∀ k, MeasureTheory.AEStronglyMeasurable (e k) MeasureTheory.volume) →
      (∀ k, MeasureTheory.Integrable (fun z => (e k z) ^ 2) MeasureTheory.volume) →
      (∀ k, l2NormSq (e k) ≤ 1) →
      (∀ k, 0 ≤ lam k) →
      Summable lam →
      ((∑' k : ℕ, lam k) < 1 →
        ∀ x : ℝ,
          timeVarFactor t * ∑' k : ℕ, lam k * (∫ z : ℝ, φ (x - z) * e k z) ^ 2 <
            timeVarFactor t * l2NormSq φ) ∧
      (∃ R : ℝ, ∀ x : ℝ, R ≤ x →
        timeVarFactor t * ∑' k : ℕ, lam k * (∫ z : ℝ, φ (x - z) * e k z) ^ 2 <
          (timeVarFactor t * l2NormSq φ) / 2))) ∧
  ((∀ β α : ℝ, 0 < β → 0 < α → α < 1 / β →
      (∀ x : ℝ, ∫ y : ℝ, expKernelBW β x y = 1) ∧
      (∀ x : ℝ, 0 < Real.exp (-α * |x|) ∧ Real.exp (-α * |x|) ≤ 1) ∧
      (∫ x : ℝ, Real.exp (-α * |x|)) = 2 / α ∧
      (∀ y : ℝ,
        (∫ x : ℝ, expKernelBW β x y * Real.exp (-α * |x|)) =
          (Real.exp (-α * |y|) - α * β * Real.exp (-|y| / β)) / (1 - α ^ 2 * β ^ 2)) ∧
      (∀ y : ℝ,
        (∫ x : ℝ, expKernelBW β x y * Real.exp (-α * |x|)) <
          (1 / (1 - α ^ 2 * β ^ 2)) * Real.exp (-α * |y|))) ∧
   (∀ lam a b : ℝ, |lam * a - lam * b| ≤ |lam| * |a - b| ∧ |lam * a| ≤ |lam| * (1 + |a|)))

theorem nonvacuous :
    ∃ (β α Cσ K1 K2 β1 β2 : ℝ),
      0 < β ∧ 0 < α ∧ α < 1 / β ∧ 0 < Cσ ∧
      0 < K2 ∧ K2 < K1 ∧ 0 < β1 ∧ β1 < β2 ∧
      sigmoidGain 0 * (1 - sigmoidGain 0) = 1 / 4 ∧
      (1 : ℝ) ^ 2 * 16 * 2 < 64 ∧
      0 < timeVarFactor 1 := by
  refine ⟨1, 1 / 2, 3, 2, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · unfold sigmoidGain; norm_num
  · unfold timeVarFactor
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))) two_pos

end BioProblems.StochasticNeuralFieldRigorous
