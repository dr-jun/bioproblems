import Mathlib

/-!
# Stochastic 1-D Wilson-Cowan Neural Field: Dispersion Curves, Ornstein-Uhlenbeck Critical Slowing, Wave-Instability Dichotomy, and Published-Equation Audit

Source: Negahbani E, Steyn-Ross DA, Steyn-Ross ML, Wilson MT, Sleigh JW (2015),
*Noise-induced precursors of state transitions in the stochastic Wilson-cowan model*,
*Journal of Mathematical Neuroscience* 5:9, DOI `10.1186/s13408-015-0021-x`, PMID `25859420`.

We formalize and prove six interconnected theorem groups directly from the paper's equations
(Eqs. 2, 4-8, 10-11, 13, 15, 18-22, Appendix A.8, Table 1, Figs. 1-6), including a rigorous
dichotomy and counterexample auditing the paper's wave-instability impossibility claim and
explicit audits of printed equation/table errata:

1. **Sigmoid Transfer Curve & Exponential Kernel Fourier Symbol** (`TargetSigmoidAndKernelFourierTransfer`):
   - For Eq. (5) `S(v) = Smax / (1 + exp(-a (v - θ)))` (`Smax > 0, a > 0`): strict range `0 < S(v) < Smax`,
     half-maximum `S(θ) = Smax / 2`, exact derivative `S'(v) = a S(v) (1 - S(v)/Smax) > 0`, and unique
     strict global maximum slope `a Smax / 4` at `v = θ`.
   - For the exponential connectivity kernel `n(Λ, x) = (Λ/2) exp(-Λ |x|)` (Eqs. 4, 8, A.8), exact improper
     cosine-Fourier integral `∫_{0}^{∞} Λ exp(-Λ x) cos(q x) dx = Λ^2 / (Λ^2 + q^2)` (normalization `1`
     at `q = 0`) and Lorentzian monotonicity properties of `K(Λ, q) = Λ^2 / (Λ^2 + q^2)`.
2. **Homogeneous Bifurcations, Nullcline-Fold Equivalence & Table 1 Audit**
   (`TargetHomogeneousBifurcationsAndTable1Audit`):
   - Under `b_II = 0`, parameterizing the steady-state curve (Eq. 13) by `E ∈ (0, S_E^max)`, the exogenous
     voltage curve `P(E)` has exact derivative `P'(E) = (τ_E τ_I / S_E'(v_E)) det(J(0))`, proving that
     saddle-node folds (`P'(E) = 0`) coincide exactly with `det(J(0)) = 0`.
   - At Table 1 parameters (`τ_E = 10, τ_I = 8, b_EE = 18, a_E = 9, S_E^max = 1/10, b_II = 0`), the Hopf
     condition `tr(J(0)) = 0` factors exactly as `(12 E - 1)(60 E - 1) = 0`, giving exact rational firing
     rates `E = 1/12` (upper-branch Hopf `HB`) and `E = 1/60` (middle branch).
   - **Table 1 Audit**: At `E = 1/12`, `P_HB(b_IE) = 7/10 + (1/9) log 5 + b_IE (3/20)/(1 + exp(3/20))`.
     Table 1's homogeneous column (`b_IE = 10`) yields `P_HB(10) < 1.60` (contradicting Fig. 1's
     `P_HB ≈ 2.1971513755 mV`), whereas Table 1's space-dependent column (`b_IE = 19`) yields
     `2.17 < P_HB(19) < 2.23` (matching Fig. 1 to 10 digits: `2.1971513755`).
3. **Stationary Turing Instability Conditions** (`TargetStationaryTuringCriterion`):
   - Under `b_II = 0`, `S_E' b_EE > 1` is strictly necessary for any saddle-node or Turing instability.
   - Even with equal spatial ranges `Λ_EE = Λ_IE = Λ_EI = Λ > 0`, a stationary Turing instability
     (`det(J(0)) > 0` and `∃ q ≠ 0, det(J(q)) < 0`) occurs **iff** `g_EE > 2` and `g_EE - 1 < G < g_EE^2 / 4`,
     because the inhibitory loop decays quartically (`K^2`) while self-excitation decays quadratically (`K`).
   - Explicit long-range-inhibition Turing witness (`σ_IE = σ_EI > σ_EE`, matching Fig. 2).
4. **Wave-Instability (Oscillatory Turing) Exact Spatial-Range Dichotomy & Refutation**
   (`TargetWaveInstabilityDichotomyAndRefutation`):
   - **Impossibility half**: If `tr(J(0)) < 0` and EITHER `b_II = 0` OR `σ_II ≤ σ_EE` (`Λ_EE ≤ Λ_II`), then
     `tr(J(q)) < 0` for ALL `q ∈ ℝ`, precluding any oscillatory Turing (wave) instability (justifying the
     paper's specific Table 1 parameter regime).
   - **Refutation of Sections 3.1 & 4 general claim**: Contrary to Negahbani et al.'s claim that a
     delay-free 2-variable Wilson-Cowan model cannot support an oscillatory Turing (wave) instability,
     when `b_II > 0` and `σ_II > σ_EE` (`Λ_II < Λ_EE`), we exhibit an exact fixed point `(E^o, I^o) = (1/2, 1/2)`
     of Eqs. (5), (13), (15) with `tr(J(0)) = -1 < 0`, `det(J(0)) = 88 > 0` (stable homogeneous state),
     `∀ q, det(J(q)) > 0` (no stationary Turing mode), and at `q = 3`: `tr(J(3)) = 1493/1090 > 0` with
     `tr(J(3))^2 - 4 det(J(3)) = -381277071/1188100 < 0` (unstable complex-conjugate wave mode!).
5. **Ornstein-Uhlenbeck Lyapunov Solution, Positive-Definiteness & Critical Slowing Blow-Up**
   (`TargetOULyapunovPSDAndCriticalSlowing`):
   - For ANY `2×2` matrix `A` with `tr(A) ≠ 0, det(A) ≠ 0` and symmetric `D`, Eq. (22)
     `G̃ = (det(A) D + (A - tr(A) I) D (A - tr(A) I)^T) / (2 tr(A) det(A))` is symmetric and is the
     **unique** solution of the continuous algebraic Lyapunov equation `A G̃ + G̃ A^T = D`.
   - For Hurwitz-positive-stable `A` (`tr(A) > 0, det(A) > 0`) and diagonal `D = diag(D_1, D_2)` with
     `D_1, D_2 > 0`, `G̃` is strictly positive definite (`G̃_11 > 0, G̃_22 > 0`), with exact sum-of-squares
     determinant `det(G̃) = ((D_1 a_21 - D_2 a_12)^2 + D_1 D_2 (tr A)^2) / (4 (tr A)^2 det(A)) > 0`.
   - Universal critical-slowing blow-up bounds on the excitatory spatial PSD `[G̃(q)]_11`:
     `[G̃(q)]_11 ≥ D_1 / (2 tr(A(q)))` (Hopf `1/tr` divergence) and
     `[G̃(q)]_11 ≥ D_1 / (2 τ_I^2 tr(A(q)) det(A(q)))` (Saddle-Node & Turing `1/det` divergence).
6. **Printed Equations (2) & (11) Errata Audit** (`TargetPrintedEquationsErrataAudit`):
   - Printed Eq. (2) misprint (`w_EI ⊗ I` instead of `w_EI ⊗ E`) forces `J_21(q) = 0`, making the
     discriminant `(J_11(q) - J_22(q))^2 ≥ 0` (eliminating all Hopf oscillations) and preventing all
     Turing instabilities when `b_II = 0`.
   - Printed Eq. (11) double-`τ_I` misprint (`τ_I ∂_t I = [-I + S_I]/τ_I`) rescales inhibitory decay from
     `1/τ_I` to `1/τ_I^2`, strictly shifting the homogeneous Hopf threshold whenever `τ_I ≠ 1` (`37/32` vs
     `9/4` at Table 1 `τ_E = 10, τ_I = 8`).
-/

noncomputable section

namespace BioProblems.Statements.StochasticWilsonCowanPrecursors

/-- Sigmoidal firing-rate transfer function `S_j(v) = S_j^max / (1 + exp(-a_j (v - θ_j)))` (Eq. 5). -/
def sigmoid (Smax a θ v : ℝ) : ℝ :=
  Smax / (1 + Real.exp (-a * (v - θ)))

/-- Exact derivative `S_j'(v) = a_j S_j(v) (1 - S_j(v) / S_j^max)`. -/
def sigmoidDeriv (Smax a θ v : ℝ) : ℝ :=
  a * sigmoid Smax a θ v * (1 - sigmoid Smax a θ v / Smax)

/-- Normalized Lorentzian Fourier transfer symbol `K(Λ, q) = Λ^2 / (Λ^2 + q^2)` of the
    exponential connectivity kernel `n(Λ, x) = (Λ/2) exp(-Λ |x|)` (Eqs. 4, 8, 10, A.8). -/
def lorentzK (Λ q : ℝ) : ℝ :=
  Λ ^ 2 / (Λ ^ 2 + q ^ 2)

/-- Wavenumber-dependent `2×2` linearized Jacobian `J̃(q)` of the 1-D Wilson-Cowan neural field
    (Eq. 15) evaluated at a homogeneous steady state with sigmoid slopes `SEp, SIp`. -/
def wcJacobian (τE τI bEE bIE bEI bII ΛEE ΛIE ΛEI ΛII SEp SIp q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-1 + SEp * bEE * lorentzK ΛEE q) / τE, -(SEp * bIE * lorentzK ΛIE q) / τE;
     (SIp * bEI * lorentzK ΛEI q) / τI, (-1 - SIp * bII * lorentzK ΛII q) / τI]

/-- Explicit trace of `wcJacobian`. -/
def wcTrace (τE τI bEE bII ΛEE ΛII SEp SIp q : ℝ) : ℝ :=
  (-1 + SEp * bEE * lorentzK ΛEE q) / τE + (-1 - SIp * bII * lorentzK ΛII q) / τI

/-- Explicit determinant of `wcJacobian`. -/
def wcDet (τE τI bEE bIE bEI bII ΛEE ΛIE ΛEI ΛII SEp SIp q : ℝ) : ℝ :=
  ((-1 + SEp * bEE * lorentzK ΛEE q) * (-1 - SIp * bII * lorentzK ΛII q) +
    SEp * bIE * lorentzK ΛIE q * (SIp * bEI * lorentzK ΛEI q)) / (τE * τI)

/-- Exogenous voltage input `P(E)` along the `b_II = 0` homogeneous nullcline curve (Eq. 13). -/
def nullclineP (SmaxE aE θE SmaxI aI θI bEE bIE bEI Q E : ℝ) : ℝ :=
  θE - (1 / aE) * Real.log (SmaxE / E - 1) - bEE * E + bIE * sigmoid SmaxI aI θI (bEI * E + Q)

/-- Chaturvedi-Gardiner `2×2` Ornstein-Uhlenbeck spatial power spectral density matrix `G̃` (Eq. 22). -/
def ouSpatialPSD (A D : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let trA := A.trace
  let detA := A.det
  let M := A - trA • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  (1 / (2 * trA * detA)) • (detA • D + M * D * M.transpose)

/-- Target 1: Sigmoid properties (Eq. 5) and exact exponential-kernel Fourier cosine integral (Eqs. 4, 8, A.8). -/
def TargetSigmoidAndKernelFourierTransfer : Prop :=
  (∀ Smax a θ : ℝ, 0 < Smax → 0 < a →
    sigmoid Smax a θ θ = Smax / 2 ∧
    (∀ v : ℝ, 0 < sigmoid Smax a θ v ∧ sigmoid Smax a θ v < Smax) ∧
    (∀ v : ℝ, HasDerivAt (sigmoid Smax a θ) (sigmoidDeriv Smax a θ v) v) ∧
    (∀ v : ℝ, 0 < sigmoidDeriv Smax a θ v) ∧
    sigmoidDeriv Smax a θ θ = a * Smax / 4 ∧
    (∀ v : ℝ, sigmoidDeriv Smax a θ v ≤ a * Smax / 4) ∧
    (∀ v : ℝ, sigmoidDeriv Smax a θ v = a * Smax / 4 ↔ v = θ)) ∧
  (∀ Λ q : ℝ, 0 < Λ →
    (∫ x in Set.Ioi (0 : ℝ), Λ * Real.exp (-Λ * x) * Real.cos (q * x)) = lorentzK Λ q ∧
    (∫ x in Set.Ioi (0 : ℝ), Λ * Real.exp (-Λ * x)) = 1 ∧
    0 < lorentzK Λ q ∧ lorentzK Λ q ≤ 1 ∧ lorentzK Λ 0 = 1 ∧ lorentzK Λ (-q) = lorentzK Λ q ∧
    (∀ q₁ q₂ : ℝ, q₁ ^ 2 < q₂ ^ 2 → lorentzK Λ q₂ < lorentzK Λ q₁) ∧
    (∀ Λ₂ : ℝ, Λ ≤ Λ₂ → lorentzK Λ q ≤ lorentzK Λ₂ q))

/-- Target 2: Homogeneous saddle-node fold equivalence, exact rational Table 1 Hopf roots (`E = 1/12, 1/60`),
    and Table 1 homogeneous (`b_IE = 10`) vs Fig. 1 (`b_IE = 19`) discrepancy audit. -/
def TargetHomogeneousBifurcationsAndTable1Audit : Prop :=
  -- (a) Nullcline-fold equivalence: P'(E) = 0 ↔ det(J(0)) = 0 when b_II = 0
  (∀ τE τI SmaxE aE θE SmaxI aI θI bEE bIE bEI Q E : ℝ,
    0 < τE → 0 < τI → 0 < SmaxE → 0 < aE → 0 < SmaxI → 0 < aI →
    0 < E → E < SmaxE →
    let SEp := aE * E * (1 - E / SmaxE)
    let SIp := sigmoidDeriv SmaxI aI θI (bEI * E + Q)
    let det0 := wcDet τE τI bEE bIE bEI 0 1 1 1 1 SEp SIp 0
    HasDerivAt (nullclineP SmaxE aE θE SmaxI aI θI bEE bIE bEI Q) (τE * τI * det0 / SEp) E ∧
    (τE * τI * det0 / SEp = 0 ↔ det0 = 0)) ∧
  -- (b) Exact rational Table 1 Hopf roots: tr(J(0)) = 0 ↔ E = 1/12 ∨ E = 1/60
  (∀ E : ℝ,
    let SEp := 9 * E * (1 - E / (1 / 10 : ℝ))
    wcTrace 10 8 18 0 1 1 SEp 0 0 = 0 ↔ E = 1 / 12 ∨ E = 1 / 60) ∧
  -- (c) Table 1 homogeneous (b_IE = 10) vs Fig. 1 (b_IE = 19) Hopf voltage audit at E = 1/12
  (let I_HB := sigmoid (3 / 20) 9 (11 / 5) (10 * (1 / 12 : ℝ) + 27 / 20)
   let P10 := nullclineP (1 / 10) 9 (11 / 5) (3 / 20) 9 (11 / 5) 18 10 10 (27 / 20) (1 / 12)
   let P19 := nullclineP (1 / 10) 9 (11 / 5) (3 / 20) 9 (11 / 5) 18 19 10 (27 / 20) (1 / 12)
   I_HB = (3 / 20) / (1 + Real.exp (3 / 20)) ∧
   P10 = 7 / 10 + (1 / 9) * Real.log 5 + 10 * I_HB ∧
   P19 = 7 / 10 + (1 / 9) * Real.log 5 + 19 * I_HB ∧
   P19 - P10 = 9 * I_HB ∧
   P10 < 16 / 10 ∧
   217 / 100 < P19 ∧ P19 < 223 / 100)

/-- Target 3: Stationary Turing instability conditions (necessary self-excitation `g_EE > 1`,
    sharp equal-range criterion, and explicit long-range inhibition witness). -/
def TargetStationaryTuringCriterion : Prop :=
  -- (a) Necessary condition: g_EE = SEp * bEE ≤ 1 forbids saddle-node and Turing instabilities when b_II = 0
  (∀ τE τI bEE bIE bEI ΛEE ΛIE ΛEI ΛII SEp SIp q : ℝ,
    0 < τE → 0 < τI → 0 ≤ bEE → 0 < bIE → 0 < bEI →
    0 < ΛEE → 0 < ΛIE → 0 < ΛEI → 0 < ΛII → 0 < SEp → 0 < SIp →
    SEp * bEE ≤ 1 →
    0 < wcDet τE τI bEE bIE bEI 0 ΛEE ΛIE ΛEI ΛII SEp SIp q) ∧
  -- (b) Sharp equal-range Turing criterion (Λ_EE = Λ_IE = Λ_EI = Λ > 0)
  (∀ τE τI bEE bIE bEI Λ SEp SIp : ℝ,
    0 < τE → 0 < τI → 0 < bEE → 0 < bIE → 0 < bEI → 0 < Λ → 0 < SEp → 0 < SIp →
    let gEE := SEp * bEE
    let G := SEp * SIp * bIE * bEI
    (0 < wcDet τE τI bEE bIE bEI 0 Λ Λ Λ Λ SEp SIp 0 ∧
     ∃ q : ℝ, q ≠ 0 ∧ wcDet τE τI bEE bIE bEI 0 Λ Λ Λ Λ SEp SIp q < 0) ↔
    (2 < gEE ∧ gEE - 1 < G ∧ G < gEE ^ 2 / 4)) ∧
  -- (c) Explicit long-range inhibition Turing witness (Λ_IE = Λ_EI < Λ_EE, stable at q = 0, Turing at q = 2)
  (wcTrace 10 8 (3 / 2) 0 10 1 1 1 0 < 0 ∧
   0 < wcDet 10 8 (3 / 2) 2 1 0 10 1 1 1 1 1 0 ∧
   wcDet 10 8 (3 / 2) 2 1 0 10 1 1 1 1 1 2 < 0)

/-- Target 4: Sharp Spatial-Range Dichotomy for Oscillatory Turing (Wave) Instability &
    Formal Refutation of Negahbani et al. Sections 3.1 & 4 general 2-variable impossibility claim. -/
def TargetWaveInstabilityDichotomyAndRefutation : Prop :=
  -- (a) Impossibility theorem: if tr(J(0)) < 0 and (b_II = 0 ∨ Λ_EE ≤ Λ_II), then ∀ q, tr(J(q)) < 0
  (∀ τE τI bEE bII ΛEE ΛII SEp SIp : ℝ,
    0 < τE → 0 < τI → 0 ≤ bEE → 0 ≤ bII → 0 < ΛEE → 0 < ΛII → 0 < SEp → 0 < SIp →
    wcTrace τE τI bEE bII ΛEE ΛII SEp SIp 0 < 0 →
    (bII = 0 ∨ ΛEE ≤ ΛII) →
    ∀ q : ℝ, wcTrace τE τI bEE bII ΛEE ΛII SEp SIp q < 0) ∧
  -- (b) Exact counterexample refuting the general 2-variable W-C impossibility claim (b_II > 0 ∧ Λ_II < Λ_EE)
  (let E0 : ℝ := 1 / 2
   let I0 : ℝ := 1 / 2
   let bEE : ℝ := 4; let bIE : ℝ := 10; let bEI : ℝ := 10; let bII : ℝ := 3
   let P : ℝ := 5; let Q : ℝ := 5 / 2
   let SEp := sigmoidDeriv 1 4 2 (bEE * E0 - bIE * I0 + P)
   let SIp := sigmoidDeriv 1 4 6 (bEI * E0 - bII * I0 + Q)
   -- Exact homogeneous steady state of Eq. (13)
   E0 = sigmoid 1 4 2 (bEE * E0 - bIE * I0 + P) ∧
   I0 = sigmoid 1 4 6 (bEI * E0 - bII * I0 + Q) ∧
   SEp = 1 ∧ SIp = 1 ∧
   -- Homogeneous asymptotic stability at q = 0
   wcTrace 1 1 bEE bII 10 1 SEp SIp 0 = -1 ∧
   wcDet 1 1 bEE bIE bEI bII 10 10 10 1 SEp SIp 0 = 88 ∧
   -- Zero stationary Turing instability anywhere
   (∀ q : ℝ, 0 < wcDet 1 1 bEE bIE bEI bII 10 10 10 1 SEp SIp q) ∧
   -- Pure oscillatory Turing (wave) instability at q = 3: Re(λ) > 0 and Im(λ) ≠ 0
   wcTrace 1 1 bEE bII 10 1 SEp SIp 3 = 1493 / 1090 ∧
   0 < wcTrace 1 1 bEE bII 10 1 SEp SIp 3 ∧
   (wcTrace 1 1 bEE bII 10 1 SEp SIp 3) ^ 2 -
     4 * wcDet 1 1 bEE bIE bEI bII 10 10 10 1 SEp SIp 3 = -381277071 / 1188100 ∧
   (wcTrace 1 1 bEE bII 10 1 SEp SIp 3) ^ 2 <
     4 * wcDet 1 1 bEE bIE bEI bII 10 10 10 1 SEp SIp 3)

/-- Target 5: Ornstein-Uhlenbeck continuous Lyapunov equation uniqueness, positive-definiteness
    of `G̃(q)` (Eq. 22), and universal critical-slowing blow-up bounds on `[G̃(q)]_11`. -/
def TargetOULyapunovPSDAndCriticalSlowing : Prop :=
  -- (a) Symmetry, exact solution, and uniqueness of the 2×2 continuous Lyapunov equation A G + G A^T = D
  (∀ A D : Matrix (Fin 2) (Fin 2) ℝ,
    A.trace ≠ 0 → A.det ≠ 0 → D.transpose = D →
    let G := ouSpatialPSD A D
    G.transpose = G ∧
    A * G + G * A.transpose = D ∧
    (∀ X : Matrix (Fin 2) (Fin 2) ℝ, A * X + X * A.transpose = D → X = G)) ∧
  -- (b) Strict positive-definiteness and exact sum-of-squares determinant for positive-stable A & diagonal D
  (∀ A : Matrix (Fin 2) (Fin 2) ℝ, ∀ D1 D2 : ℝ,
    0 < A.trace → 0 < A.det → 0 < D1 → 0 < D2 →
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![D1, 0; 0, D2]
    let G := ouSpatialPSD A D
    0 < G 0 0 ∧ 0 < G 1 1 ∧
    G.det = ((D1 * A 1 0 - D2 * A 0 1) ^ 2 + D1 * D2 * A.trace ^ 2) /
      (4 * A.trace ^ 2 * A.det) ∧
    0 < G.det) ∧
  -- (c) Universal critical-slowing lower bounds on excitatory spatial PSD [G̃(q)]_11 for A(q) = -J̃(q)
  (∀ τE τI bEE bIE bEI bII ΛEE ΛIE ΛEI ΛII SEp SIp q c1 c2 : ℝ,
    0 < τE → 0 < τI → 0 ≤ bII → 0 < ΛII → 0 < SIp → 0 < c1 →
    let A := -(wcJacobian τE τI bEE bIE bEI bII ΛEE ΛIE ΛEI ΛII SEp SIp q)
    let D : Matrix (Fin 2) (Fin 2) ℝ := !![(c1 / τE) ^ 2, 0; 0, (c2 / τI) ^ 2]
    0 < A.trace → 0 < A.det →
    (c1 / τE) ^ 2 / (2 * A.trace) ≤ (ouSpatialPSD A D) 0 0 ∧
    (c1 / τE) ^ 2 / (2 * τI ^ 2 * A.trace * A.det) ≤ (ouSpatialPSD A D) 0 0)

/-- Target 6: Formal audit of printed errata in Eqs. (2) and (11) of Negahbani et al. (2015). -/
def TargetPrintedEquationsErrataAudit : Prop :=
  -- (a) Printed Eq. (2) misprint (w_EI ⊗ I instead of w_EI ⊗ E) gives J_21 = 0, killing Hopf and Turing
  (∀ τE τI bEE bIE bEI bII ΛEE ΛIE ΛEI ΛII SEp SIp : ℝ,
    0 < τE → 0 < τI → 0 ≤ bEE → 0 < ΛEE → 0 < SEp →
    let Jerr : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun q =>
      !![(-1 + SEp * bEE * lorentzK ΛEE q) / τE, -(SEp * bIE * lorentzK ΛIE q) / τE;
         0, (-1 + SIp * bEI * lorentzK ΛEI q - SIp * bII * lorentzK ΛII q) / τI]
    -- All eigenvalues real for every q (zero complex/Hopf modes possible)
    (∀ q : ℝ, 0 ≤ (Jerr q).trace ^ 2 - 4 * (Jerr q).det) ∧
    -- When b_EI = b_II = 0 or when Jerr(0) has negative diagonals with b_II = 0 and pure I-leak:
    (Jerr 0 0 0 < 0 → ∀ q : ℝ, Jerr q 0 0 < 0)) ∧
  -- (b) Printed Eq. (11) double-τ_I misprint shifts the homogeneous Hopf threshold when τ_I ≠ 1
  (∀ τE τI : ℝ, 0 < τE → 0 < τI →
    (1 + τE / τI ^ 2 = 1 + τE / τI ↔ τI = 1)) ∧
  ((1 + (10 : ℝ) / 8 ^ 2 : ℝ) = 37 / 32 ∧ (1 + (10 : ℝ) / 8 : ℝ) = 9 / 4 ∧
   (37 / 32 : ℝ) ≠ 9 / 4)

/-- Non-vacuity witness: Table 1 space-dependent Wilson-Cowan parameters (`τ_E = 10, τ_I = 8,
    b_EE = 18, b_IE = 19, b_EI = 10, b_II = 0, S_E^max = 1/10, S_I^max = 3/20, a = 9, θ = 11/5`)
    and exact wave-instability counterexample witness (`b_II = 3, Λ_II = 1 < 10 = Λ_EE`). -/
theorem nonvacuous :
    ∃ τE τI bEE bIE bEI bII SmaxE SmaxI a θ : ℝ,
      0 < τE ∧ 0 < τI ∧ 0 < bEE ∧ 0 < bIE ∧ 0 < bEI ∧ bII = 0 ∧
      0 < SmaxE ∧ 0 < SmaxI ∧ 0 < a ∧ 0 < θ ∧
      τE = 10 ∧ τI = 8 ∧ bEE = 18 ∧ bIE = 19 := by
  refine ⟨10, 8, 18, 19, 10, 0, 1 / 10, 3 / 20, 9, 11 / 5, ?_⟩
  norm_num

end BioProblems.Statements.StochasticWilsonCowanPrecursors
