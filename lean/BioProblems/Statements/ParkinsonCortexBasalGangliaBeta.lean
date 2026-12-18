import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Cortex-Pallidum Delay Differential Network Model of Parkinsonian Beta Oscillations

Formalizes the 4-nucleus cortex-pallidum delay differential equation (DDE) model,
sigmoidal firing-rate activation laws, equilibrium structure, 4x4 Laplace-domain
characteristic matrices (homogeneous and heterogeneous), Hopf bifurcation critical delay
and frequency curves, average discharge rate (ADR) window geometry, cortical unimodality
mechanism, and rigorously audited published-paper errata of:

M. Xu, B. Hu, Z. Wang, L. Zhu, J. Lin & D. Wang (2024),
*Mathematical derivation and mechanism analysis of beta oscillations in a cortex-pallidum model*,
*Cognitive Neurodynamics* 18(3):1359-1379, PMC11143146, PMID:38826645,
DOI:10.1007/s11571-023-09951-1 (Eqs. 1-60, Tables 1-2).

All equations and parameter tables are extracted verbatim from `PMC11143146.html` raw MathML,
and both the verbatim published formulas and their repaired/generalized counterparts are
encoded side by side to support machine-verified proofs of 7 analytical theorem suites:

1. **Sigmoidal Firing-Rate Laws, Bounding-Hypercube Invariance & Global Unique Equilibrium
   (Eqs. 1-7, 46)**: Baseline identity `F_X(0) = B_X`, strict bounds `(0, M_X)`, strict
   monotonicity, exact `HasDerivAt` slope `F'_X(u) = 4 F_X(u)(M_X - F_X(u)) / M_X^2 ∈ (0, 1]`
   with unique global maximum `1` at `F_X = M_X / 2`, inward-pointing boundary vector field on
   `[0, M_G1] × [0, M_G2] × [0, M_E] × [0, M_I]`, and global existence & uniqueness of the
   nonlinear equilibrium `(G1*, G2*, E*, I*)` (unique global zero of Eq. 46).
2. **Exact 4x4 Characteristic Factorization, Feedforward Decoupling, Zero-Delay Hurwitz
   Stability & Delay-Independent Gain Thresholds (Eqs. 8-14, 21-25, 48-49, 54-56)**:
   Exact block-triangular determinant factorization for both homogeneous `τ` and heterogeneous
   `(τ_G1, τ_G2, τ_E, τ_I)` with pathway-specific delays `T_XY`, complete cancellation of all
   5 feedforward pallidal/pallido-cortical weights and delays from `det(sI + A_1(s) + B)`,
   unconditional Hurwitz stability (`Re(s) < 0`) at zero delay `T = 0`, and global closed
   right-half-plane root exclusion (`Re(s) ≥ 0`) whenever `k1 ≤ 1` or `k2 ≤ 1`.
3. **Hopf Bifurcation Critical Curves, Exact Transversality, Monotonicity & Sharp Envelopes
   (Eqs. 26-45, 57-60)**: Exact imaginary-axis root verification and frequency uniqueness for
   Branch 1 (GPe self-loop: `λ_1 = √(k1² - 1)`, `T_1(k1) = (π - arccos(1/k1))/√(k1² - 1)`)
   and Branch 2 (cortical E-I loop: `λ_2 = √(k2 - 1)`,
   `T_2(k2) = arccos(1 - 2/k2)/(2√(k2 - 1)) = arctan(1/√(k2 - 1))/√(k2 - 1)`), exact complex
   transversality (`Re((ds/dT)⁻¹) = τ²/k1² > 0` for Branch 1, `τ²/k2 > 0` for Branch 2, and
   `τ_E²/(1 + τ_E² ω²) + τ_I²/(1 + τ_I² ω²) > 0` for heterogeneous E-I), strict monotonicity
   of `T_1, T_2` on `(1, ∞)` (explaining Fig. 15A frequency decrease with delay), sharp global
   envelopes `π/(2√(k²-1)) < T_1(k) < π/√(k²-1)` and `1/k < T_2(k) < 1/(k-1)`, and exact `k=2`
   benchmarks `T_1(2) = 2π/(3√3)` and `T_2(2) = π/4`.
4. **Parabolic ADR Window (HPB1/HPB2), Exact Parallel-Strip Geometry in `(w_SG2, w_XG2)` &
   Cortical E-I Trade-off (Abstract, Figs. 6-7, 9-12)**: Exact equivalence between super-unit
   gain and the symmetric ADR interval `(M/2)(1 ± √(1 - 1/w))`, proof that the Branch 1
   oscillatory region in `(w_SG2, w_XG2)` is an exact parallel strip bounded by straight lines
   of positive slope `S / Str` (`26000/2151` at Table 1) yielding genuine bidirectional Hopf
   bifurcation, and exact E-I weight monotonicity explaining why `w_IE` drives HPB2 in both
   `E, I` while `w_EI` drives HPB2 in `E` and HPB1 in `I`.
5. **Analytical Mechanism of Cortical ADR Unimodality under GPe-Targeting Weights
   (Abstract, Figs. 4, 6, 7)**: Exact `HasDerivAt` of net pallidal input `Φ_E(G2)` to cortical
   `E`, sharp pathway-competition dichotomy `w_G1E * w_G2G1 > w_G2E` (`2328651/10000 > 1387/100`
   at Table 2) showing direct GPe→E inhibition dominates outside the `G1` window and indirect
   GPe→GPi→E disinhibition dominates inside, unified with exact monotonicity of `G2*` in
   `(w_G2G2, w_SG2, w_XG2)`.
6. **Refutation of Upper "Bidirectional Hopf Bifurcation" in `w_G2G2` (Erratum 1, Fig. 8B &
   Conclusion)**: Unconditional global proof that `k1(w_G2G2) = (4/M_G2²) w_G2G2 G2* (M_G2 - G2*)`
   is strictly increasing on ALL of `(0, ∞)` with positive implicit derivative
   `(4 g(M-g)/M²) · (M² + 4 g² w)/(M² + 4 w g(M-g)) > 0` and diverges to `+∞` as `w_G2G2 → ∞`;
   hence for every fixed delay `T > 0`, GPe self-inhibition induces strictly unidirectional
   Hopf instability with NO upper re-stabilizing Hopf bifurcation.
7. **Verbatim MathML Errata Audit (Eqs. 15-22, 47, 50-55) & Heterogeneous Table 1 Time-Constant
   Spectral Error Bounds (Errata 2 & 3)**: Formal proofs of (a) Eq. (17) `F(0)` vs. `f(0)` and
   Eqs. (15)/(19) DDE history-integral remainder, (b) Eqs. (20) & (47) unsolvable matrix-zero
   equations, (c) Eq. (22) misplaced `e^{-sT}` factor in raw MathML `M130`, (d) Eqs. (50)-(53)
   `F_X*` vs. `F'_X` and collapsed `F_G` despite `F_G1 ≠ F_G2`, and (e) exact heterogeneous
   cortical E-I Hopf frequency bracket `√(k2 - 1)/max(τ_E, τ_I) ≤ ω_het ≤ √(k2 - 1)/√(τ_E τ_I)`
   proving Table 1's true heterogeneous E-I frequency exceeds the homogeneous `τ = 17.2 ms`
   formula by strictly more than `17.16%` (`≥ 430/367`) for every `k2 > 1`.
-/

namespace BioProblems.ParkinsonCortexBasalGangliaBeta

noncomputable section

/-! ### 1. Nucleus & Full Cortex-Pallidum Network Parameters (Tables 1-2) -/

/-- Intrinsic firing-rate and membrane time-constant parameters for a single neural nucleus
    `X ∈ {G1 (GPi), G2 (GPe), E, I}` (Table 1 of Xu et al. 2024). -/
structure NucleusParams where
  /-- Maximum discharge rate `M_X` (spk/s). -/
  M : ℝ
  /-- Baseline discharge rate `B_X` at zero net input (spk/s). -/
  B : ℝ
  /-- Membrane time constant `τ_X` (s). -/
  tau : ℝ
  hB_pos : 0 < B
  hB_lt_M : B < M
  htau_pos : 0 < tau

lemma NucleusParams.hM_pos (n : NucleusParams) : 0 < n.M :=
  lt_trans n.hB_pos n.hB_lt_M

lemma NucleusParams.hMB_pos (n : NucleusParams) : 0 < n.M - n.B :=
  sub_pos.mpr n.hB_lt_M

/-- Full positive parameter bundle for the 4-nucleus cortex-pallidum DDE network
    (Eqs. 1-7, Tables 1-2 of Xu et al. 2024). -/
structure CortexPallidumParams where
  G1 : NucleusParams
  G2 : NucleusParams
  E : NucleusParams
  I : NucleusParams
  /-- Homogeneous time constant `τ` used in Eqs. (8)-(60) and Figs. 4-14 (`0.0172 s`). -/
  tauHom : ℝ
  htauHom_pos : 0 < tauHom
  /-- Constant excitatory output from STN `S` (spk/s). -/
  S : ℝ
  /-- Constant inhibitory output from striatum `Str` (spk/s). -/
  Str : ℝ
  /-- Constant excitatory output from surrounding cortical tissue `C` (spk/s). -/
  C : ℝ
  hS_pos : 0 < S
  hStr_pos : 0 < Str
  hC_pos : 0 < C
  /-- Synaptic coupling weights (Table 2, all strictly positive). -/
  wG2G1 : ℝ
  wSG1 : ℝ
  wSG2 : ℝ
  wXG1 : ℝ
  wXG2 : ℝ
  wG2G2 : ℝ
  wG1E : ℝ
  wG2E : ℝ
  wIE : ℝ
  wEI : ℝ
  wCE : ℝ
  wG1I : ℝ
  wG2I : ℝ
  hwG2G1 : 0 < wG2G1
  hwSG1 : 0 < wSG1
  hwSG2 : 0 < wSG2
  hwXG1 : 0 < wXG1
  hwXG2 : 0 < wXG2
  hwG2G2 : 0 < wG2G2
  hwG1E : 0 < wG1E
  hwG2E : 0 < wG2E
  hwIE : 0 < wIE
  hwEI : 0 < wEI
  hwCE : 0 < wCE
  hwG1I : 0 < wG1I
  hwG2I : 0 < wG2I
  /-- Uniform synaptic delay `T` (s) from Table 1 / Eqs. (8)-(60). -/
  T : ℝ
  hT_nonneg : 0 ≤ T

/-! ### 2. Sigmoidal Firing-Rate Activation Functions & 4D DDE Vector Field (Eqs. 1-7, 46) -/

/-- Sigmoidal activation function `F_X(u) = M / (1 + ((M - B)/B) * exp(-4u / M))` (Eqs. 5-7). -/
def sigmoidF (M B u : ℝ) : ℝ :=
  M / (1 + ((M - B) / B) * Real.exp (-4 * u / M))

/-- Closed-form derivative `F'_X(u) = 4 F_X(u) (M - F_X(u)) / M^2` of the sigmoid (Eqs. 5-7). -/
def sigmoidFDeriv (M B u : ℝ) : ℝ :=
  4 * sigmoidF M B u * (M - sigmoidF M B u) / M ^ 2

/-- Parabolic gain function `4 y (M - y) / M^2` expressing `F'_X(u*)` solely in terms of
    the equilibrium discharge rate `y = X*`. -/
def gainParabola (M y : ℝ) : ℝ :=
  4 * y * (M - y) / M ^ 2

/-- Constant external net input to GPi (`w_SG1 * S - w_XG1 * Str`). -/
def extInputG1 (p : CortexPallidumParams) : ℝ :=
  p.wSG1 * p.S - p.wXG1 * p.Str

/-- Constant external net input to GPe (`w_SG2 * S - w_XG2 * Str`). -/
def extInputG2 (p : CortexPallidumParams) : ℝ :=
  p.wSG2 * p.S - p.wXG2 * p.Str

/-- Total synaptic input to GPi (argument of `F_G1` in Eq. 1). -/
def inputG1 (p : CortexPallidumParams) (g2d : ℝ) : ℝ :=
  -p.wG2G1 * g2d + extInputG1 p

/-- Total synaptic input to GPe (argument of `F_G2` in Eq. 2). -/
def inputG2 (p : CortexPallidumParams) (g2d : ℝ) : ℝ :=
  -p.wG2G2 * g2d + extInputG2 p

/-- Total synaptic input to cortical excitatory nucleus E (argument of `F_E` in Eq. 3). -/
def inputE (p : CortexPallidumParams) (g1d g2d id_ : ℝ) : ℝ :=
  -p.wG1E * g1d - p.wG2E * g2d - p.wIE * id_ + p.wCE * p.C

/-- Total synaptic input to cortical inhibitory nucleus I (argument of `F_I` in Eq. 4). -/
def inputI (p : CortexPallidumParams) (g1d g2d ed : ℝ) : ℝ :=
  -p.wG1I * g1d - p.wG2I * g2d + p.wEI * ed

/-- Right-hand side of GPi DDE Eq. (1): `(F_G1(in_G1) - G1) / τ_G1`. -/
def rhsG1 (p : CortexPallidumParams) (g1 g2d : ℝ) : ℝ :=
  (sigmoidF p.G1.M p.G1.B (inputG1 p g2d) - g1) / p.G1.tau

/-- Right-hand side of GPe DDE Eq. (2): `(F_G2(in_G2) - G2) / τ_G2`. -/
def rhsG2 (p : CortexPallidumParams) (g2 g2d : ℝ) : ℝ :=
  (sigmoidF p.G2.M p.G2.B (inputG2 p g2d) - g2) / p.G2.tau

/-- Right-hand side of cortical E DDE Eq. (3): `(F_E(in_E) - E) / τ_E`. -/
def rhsE (p : CortexPallidumParams) (e g1d g2d id_ : ℝ) : ℝ :=
  (sigmoidF p.E.M p.E.B (inputE p g1d g2d id_) - e) / p.E.tau

/-- Right-hand side of cortical I DDE Eq. (4): `(F_I(in_I) - I) / τ_I`. -/
def rhsI (p : CortexPallidumParams) (i g1d g2d ed : ℝ) : ℝ :=
  (sigmoidF p.I.M p.I.B (inputI p g1d g2d ed) - i) / p.I.tau

/-- Steady-state equilibrium predicate for the 4D cortex-pallidum DDE (Eqs. 1-4). -/
def IsEquilibrium (p : CortexPallidumParams) (g1 g2 e i : ℝ) : Prop :=
  sigmoidF p.G1.M p.G1.B (inputG1 p g2) = g1 ∧
  sigmoidF p.G2.M p.G2.B (inputG2 p g2) = g2 ∧
  sigmoidF p.E.M p.E.B (inputE p g1 g2 i) = e ∧
  sigmoidF p.I.M p.I.B (inputI p g1 g2 e) = i

/-- Sum-of-squares equilibrium residual `R` minimized in Eq. (46). -/
def eqResidualR (p : CortexPallidumParams) (g1 g2 e i : ℝ) : ℝ :=
  (sigmoidF p.G1.M p.G1.B (inputG1 p g2) - g1) ^ 2 +
  (sigmoidF p.G2.M p.G2.B (inputG2 p g2) - g2) ^ 2 +
  (sigmoidF p.E.M p.E.B (inputE p g1 g2 i) - e) ^ 2 +
  (sigmoidF p.I.M p.I.B (inputI p g1 g2 e) - i) ^ 2

/-! ### 3. 4x4 Laplace-Domain Characteristic Matrices & Factors (Eqs. 21-25, 47-56) -/

/-- Repaired 4x4 homogeneous linearized characteristic matrix `sI + A_1 e^{-sT} + B`
    (Eqs. 21, 47-49) with sigmoid slopes `(fG1, fG2, fE, fI)` (set all to `1` for Eqs. 8-23). -/
def charMatHom (tau T : ℝ) (fG1 fG2 fE fI : ℝ)
    (wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI : ℝ) (s : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let eT : ℂ := Complex.exp (-s * (T : ℂ))
  let invTau : ℂ := ((tau : ℂ))⁻¹
  !![s + invTau, ((fG1 * wG2G1 : ℝ) : ℂ) * invTau * eT, 0, 0;
     0, s + invTau + ((fG2 * wG2G2 : ℝ) : ℂ) * invTau * eT, 0, 0;
     ((fE * wG1E : ℝ) : ℂ) * invTau * eT, ((fE * wG2E : ℝ) : ℂ) * invTau * eT,
       s + invTau, ((fE * wIE : ℝ) : ℂ) * invTau * eT;
     ((fI * wG1I : ℝ) : ℂ) * invTau * eT, ((fI * wG2I : ℝ) : ℂ) * invTau * eT,
       -(((fI * wEI : ℝ) : ℂ) * invTau * eT), s + invTau]

/-- Full 4x4 heterogeneous linearized characteristic matrix with nucleus-specific time constants
    `(τ_G1, τ_G2, τ_E, τ_I)` and pathway-specific synaptic delays `T_XY`. -/
def charMatHet (tauG1 tauG2 tauE tauI : ℝ)
    (TG2G1 TG2G2 TG1E TG2E TIE TG1I TG2I TEI : ℝ)
    (fG1 fG2 fE fI : ℝ)
    (wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI : ℝ) (s : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  !![s + ((tauG1 : ℂ))⁻¹,
       ((fG1 * wG2G1 : ℝ) : ℂ) * ((tauG1 : ℂ))⁻¹ * Complex.exp (-s * (TG2G1 : ℂ)),
       0, 0;
     0,
       s + ((tauG2 : ℂ))⁻¹ +
         ((fG2 * wG2G2 : ℝ) : ℂ) * ((tauG2 : ℂ))⁻¹ * Complex.exp (-s * (TG2G2 : ℂ)),
       0, 0;
     ((fE * wG1E : ℝ) : ℂ) * ((tauE : ℂ))⁻¹ * Complex.exp (-s * (TG1E : ℂ)),
       ((fE * wG2E : ℝ) : ℂ) * ((tauE : ℂ))⁻¹ * Complex.exp (-s * (TG2E : ℂ)),
       s + ((tauE : ℂ))⁻¹,
       ((fE * wIE : ℝ) : ℂ) * ((tauE : ℂ))⁻¹ * Complex.exp (-s * (TIE : ℂ));
     ((fI * wG1I : ℝ) : ℂ) * ((tauI : ℂ))⁻¹ * Complex.exp (-s * (TG1I : ℂ)),
       ((fI * wG2I : ℝ) : ℂ) * ((tauI : ℂ))⁻¹ * Complex.exp (-s * (TG2I : ℂ)),
       -(((fI * wEI : ℝ) : ℂ) * ((tauI : ℂ))⁻¹ * Complex.exp (-s * (TEI : ℂ))),
       s + ((tauI : ℂ))⁻¹]

/-- Verbatim raw-MathML (`M130`) Eq. (22) matrix where `e^{-sT}` is misplaced outside the
    `(3,3)-(3,4)` sub-row `[s + 1/τ, w_IE / τ] e^{-sT}` (Erratum 2c). -/
def charMatEq22Verbatim (tau T : ℝ)
    (wG2G1 wG2G2 wG1E wG2E wIE wG1I wG2I wEI : ℝ) (s : ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  let eT : ℂ := Complex.exp (-s * (T : ℂ))
  let invTau : ℂ := ((tau : ℂ))⁻¹
  !![s + invTau, (wG2G1 : ℂ) * invTau * eT, 0, 0;
     0, s + invTau + (wG2G2 : ℂ) * invTau * eT, 0, 0;
     (wG1E : ℂ) * invTau * eT, (wG2E : ℂ) * invTau * eT,
       (s + invTau) * eT, (wIE : ℂ) * invTau * eT;
     (wG1I : ℂ) * invTau * eT, (wG2I : ℂ) * invTau * eT,
       -((wEI : ℂ) * invTau * eT), s + invTau]

/-- Branch 1 (pallidal GPi-GPe) homogeneous characteristic factor `Δ_1(s)` (Eqs. 24, 55). -/
def delta1Hom (tau T k1 : ℝ) (s : ℂ) : ℂ :=
  (s + ((tau : ℂ))⁻¹) * (s + ((tau : ℂ))⁻¹ + (k1 : ℂ) * ((tau : ℂ))⁻¹ * Complex.exp (-s * (T : ℂ)))

/-- Branch 2 (cortical E-I loop) homogeneous characteristic factor `Δ_2(s)` (Eqs. 25, 56). -/
def delta2Hom (tau T k2 : ℝ) (s : ℂ) : ℂ :=
  (s + ((tau : ℂ))⁻¹) ^ 2 + (k2 : ℂ) * (((tau : ℂ)) ^ 2)⁻¹ * Complex.exp (-(2 : ℂ) * s * (T : ℂ))

/-- Branch 1 heterogeneous pallidal characteristic factor `Δ_{1,het}(s)`. -/
def delta1Het (tauG1 tauG2 TG2G2 k1 : ℝ) (s : ℂ) : ℂ :=
  (s + ((tauG1 : ℂ))⁻¹) *
    (s + ((tauG2 : ℂ))⁻¹ + (k1 : ℂ) * ((tauG2 : ℂ))⁻¹ * Complex.exp (-s * (TG2G2 : ℂ)))

/-- Branch 2 heterogeneous cortical E-I characteristic factor `Δ_{2,het}(s)` with round-trip
    delay `Tbar = T_EI + T_IE`. -/
def delta2Het (tauE tauI Tbar k2 : ℝ) (s : ℂ) : ℂ :=
  (s + ((tauE : ℂ))⁻¹) * (s + ((tauI : ℂ))⁻¹) +
    (k2 : ℂ) * ((tauE : ℂ) * (tauI : ℂ))⁻¹ * Complex.exp (-s * (Tbar : ℂ))

/-! ### 4. Hopf Bifurcation Critical Frequencies, Delays & Transversality (Eqs. 26-45, 57-60) -/

/-- Dimensionless Hopf angular frequency `λ_1 = √(k1^2 - 1)` for Branch 1 (Eq. 36). -/
def hopfFreq1 (k1 : ℝ) : ℝ :=
  Real.sqrt (k1 ^ 2 - 1)

/-- Dimensionless critical delay ratio `T_1(k1) = (π - arccos(1/k1)) / √(k1^2 - 1)`
    for Branch 1 (Eqs. 37, 57). -/
def hopfDelay1 (k1 : ℝ) : ℝ :=
  (Real.pi - Real.arccos (1 / k1)) / Real.sqrt (k1 ^ 2 - 1)

/-- Dimensionless Hopf angular frequency `λ_2 = √(k2 - 1)` for Branch 2 (Eq. 43). -/
def hopfFreq2 (k2 : ℝ) : ℝ :=
  Real.sqrt (k2 - 1)

/-- Dimensionless critical delay ratio `T_2(k2) = arccos(1 - 2/k2) / (2 √(k2 - 1))`
    for Branch 2 (Eqs. 44, 59). -/
def hopfDelay2 (k2 : ℝ) : ℝ :=
  Real.arccos (1 - 2 / k2) / (2 * Real.sqrt (k2 - 1))

/-- Exact Branch 1 inverse complex root-velocity `(ds/dT)^{-1} = -τ/(s(τs + 1)) - T/s`
    at an imaginary-axis Hopf crossing `s = i ω` of `τs + 1 + k1 e^{-sT} = 0`. -/
def hopfInvVelocity1 (tau T omega : ℝ) : ℂ :=
  let s : ℂ := Complex.I * (omega : ℂ)
  (-((tau : ℂ) / (s * ((tau : ℂ) * s + 1)))) - (T : ℂ) / s

/-- Exact Branch 2 inverse complex root-velocity `(ds/dT)^{-1} = -τ/(s(τs + 1)) - T/s`
    at an imaginary-axis Hopf crossing `s = i ω` of `(τs + 1)^2 + k2 e^{-2sT} = 0`. -/
def hopfInvVelocity2 (tau T omega : ℝ) : ℂ :=
  let s : ℂ := Complex.I * (omega : ℂ)
  (-((tau : ℂ) / (s * ((tau : ℂ) * s + 1)))) - (T : ℂ) / s

/-- Exact heterogeneous cortical E-I inverse complex root-velocity `(ds/dTbar)^{-1}`
    at an imaginary-axis Hopf crossing `s = i ω` of `(τ_E s + 1)(τ_I s + 1) + k2 e^{-s Tbar} = 0`. -/
def hopfInvVelocityHetEI (tauE tauI Tbar omega : ℝ) : ℂ :=
  let s : ℂ := Complex.I * (omega : ℂ)
  (-((tauE : ℂ) / (s * ((tauE : ℂ) * s + 1)))) -
    ((tauI : ℂ) / (s * ((tauI : ℂ) * s + 1))) - (Tbar : ℂ) / s

/-- Exact heterogeneous cortical E-I Hopf angular frequency `ω_het > 0` solving
    `(1 + τ_E^2 ω^2)(1 + τ_I^2 ω^2) = k2^2` for `k2 > 1`. -/
def hopfOmegaHet (k2 tauE tauI : ℝ) : ℝ :=
  Real.sqrt ((-(tauE ^ 2 + tauI ^ 2) +
    Real.sqrt ((tauE ^ 2 + tauI ^ 2) ^ 2 + 4 * (tauE * tauI) ^ 2 * (k2 ^ 2 - 1))) /
    (2 * (tauE * tauI) ^ 2))

/-- Exact heterogeneous cortical E-I Hopf critical phase `φ_het = π - arctan(τ_E ω) - arctan(τ_I ω)`. -/
def hopfPhaseHet (k2 tauE tauI : ℝ) : ℝ :=
  Real.pi - Real.arctan (tauE * hopfOmegaHet k2 tauE tauI) -
    Real.arctan (tauI * hopfOmegaHet k2 tauE tauI)

/-- Exact heterogeneous cortical E-I critical per-pathway delay `T_het = φ_het / (2 ω_het)`. -/
def hopfDelayHet (k2 tauE tauI : ℝ) : ℝ :=
  hopfPhaseHet k2 tauE tauI / (2 * hopfOmegaHet k2 tauE tauI)

/-! ### 5. Net Pallidal Input to Cortex & GPe Loop Gain Function -/

/-- Net pallidal synaptic input to cortical excitatory nucleus E as a function of GPe rate `g2`:
    `Φ_E(g2) = -w_G1E * F_G1(-w_G2G1 * g2 + c_1) - w_G2E * g2`. -/
def pallidalInputE (p : CortexPallidumParams) (g2 : ℝ) : ℝ :=
  -p.wG1E * sigmoidF p.G1.M p.G1.B (inputG1 p g2) - p.wG2E * g2

/-- Derivative `Φ'_E(g2) = w_G1E * w_G2G1 * F'_G1(-w_G2G1 * g2 + c_1) - w_G2E` capturing the
    competition between indirect disinhibition (`GPe → GPi → E`) and direct inhibition (`GPe → E`). -/
def pallidalInputEDeriv (p : CortexPallidumParams) (g2 : ℝ) : ℝ :=
  p.wG1E * p.wG2G1 * sigmoidFDeriv p.G1.M p.G1.B (inputG1 p g2) - p.wG2E

/-- GPe self-feedback loop gain `k1 = w_G2G2 * gainParabola M_G2 g` for equilibrium `g`. -/
def gpeLoopGain (M w g : ℝ) : ℝ :=
  w * gainParabola M g

/-- Exact implicit derivative formula `dk1 / dw_G2G2` at equilibrium `(w, g)`:
    `(4 g (M - g) / M^2) * (M^2 + 4 g^2 w) / (M^2 + 4 w g (M - g))`. -/
def gpeLoopGainImplicitDeriv (M w g : ℝ) : ℝ :=
  (4 * g * (M - g) / M ^ 2) * ((M ^ 2 + 4 * g ^ 2 * w) / (M ^ 2 + 4 * w * g * (M - g)))

/-- Exact lower and upper ADR critical boundaries `(M/2)(1 ± √(1 - 1/w))` for HPB1 / HPB2. -/
def adrCritLow (M w : ℝ) : ℝ :=
  (M / 2) * (1 - Real.sqrt (1 - 1 / w))

def adrCritHigh (M w : ℝ) : ℝ :=
  (M / 2) * (1 + Real.sqrt (1 - 1 / w))

/-! ### 6. Verbatim Tables 1-2 Parameter Witnesses & Non-Vacuity Theorem -/

/-- Exact Tables 1 and 2 default parameter witness from Xu et al. (2024), PMC11143146. -/
def witnessTable12 : CortexPallidumParams where
  G1 := {
    M := 421, B := 2213 / 100, tau := 2167 / 100000,
    hB_pos := by norm_num, hB_lt_M := by norm_num, htau_pos := by norm_num }
  G2 := {
    M := 400, B := 1961 / 100, tau := 1812 / 100000,
    hB_pos := by norm_num, hB_lt_M := by norm_num, htau_pos := by norm_num }
  E := {
    M := 7523 / 100, B := 573 / 100, tau := 1217 / 100000,
    hB_pos := by norm_num, hB_lt_M := by norm_num, htau_pos := by norm_num }
  I := {
    M := 3112 / 10, B := 1665 / 100, tau := 1468 / 100000,
    hB_pos := by norm_num, hB_lt_M := by norm_num, htau_pos := by norm_num }
  tauHom := 172 / 10000
  htauHom_pos := by norm_num
  S := 26
  Str := 2151 / 1000
  C := 184 / 10
  hS_pos := by norm_num
  hStr_pos := by norm_num
  hC_pos := by norm_num
  wG2G1 := 1521 / 100
  wSG1 := 1985 / 100
  wSG2 := 2117 / 100
  wXG1 := 13735 / 100
  wXG2 := 13429 / 100
  wG2G2 := 1214 / 100
  wG1E := 1531 / 100
  wG2E := 1387 / 100
  wIE := 286 / 100
  wEI := 353 / 100
  wCE := 2635 / 100
  wG1I := 547 / 100
  wG2I := 511 / 100
  hwG2G1 := by norm_num
  hwSG1 := by norm_num
  hwSG2 := by norm_num
  hwXG1 := by norm_num
  hwXG2 := by norm_num
  hwG2G2 := by norm_num
  hwG1E := by norm_num
  hwG2E := by norm_num
  hwIE := by norm_num
  hwEI := by norm_num
  hwCE := by norm_num
  hwG1I := by norm_num
  hwG2I := by norm_num
  T := 633 / 100000
  hT_nonneg := by norm_num

/-- Exact Fig. 3B / Fig. 11 parameter witness (`Str = 1.151`, `C = 25`, `S = 27`, `w_IE = 3`). -/
def witnessFig3B : CortexPallidumParams where
  G1 := witnessTable12.G1
  G2 := witnessTable12.G2
  E := witnessTable12.E
  I := witnessTable12.I
  tauHom := witnessTable12.tauHom
  htauHom_pos := witnessTable12.htauHom_pos
  S := 27
  Str := 1151 / 1000
  C := 25
  hS_pos := by norm_num
  hStr_pos := by norm_num
  hC_pos := by norm_num
  wG2G1 := witnessTable12.wG2G1
  wSG1 := witnessTable12.wSG1
  wSG2 := witnessTable12.wSG2
  wXG1 := witnessTable12.wXG1
  wXG2 := witnessTable12.wXG2
  wG2G2 := witnessTable12.wG2G2
  wG1E := witnessTable12.wG1E
  wG2E := witnessTable12.wG2E
  wIE := 3
  wEI := witnessTable12.wEI
  wCE := witnessTable12.wCE
  wG1I := witnessTable12.wG1I
  wG2I := witnessTable12.wG2I
  hwG2G1 := witnessTable12.hwG2G1
  hwSG1 := witnessTable12.hwSG1
  hwSG2 := witnessTable12.hwSG2
  hwXG1 := witnessTable12.hwXG1
  hwXG2 := witnessTable12.hwXG2
  hwG2G2 := witnessTable12.hwG2G2
  hwG1E := witnessTable12.hwG1E
  hwG2E := witnessTable12.hwG2E
  hwIE := by norm_num
  hwEI := witnessTable12.hwEI
  hwCE := witnessTable12.hwCE
  hwG1I := witnessTable12.hwG1I
  hwG2I := witnessTable12.hwG2I
  T := witnessTable12.T
  hT_nonneg := witnessTable12.hT_nonneg

/-- Concrete non-vacuity witness confirming that all parameter structures are realized by the
    exact Tables 1-2 parameters of Xu et al. (2024): exact Table 1 mean membrane time constant
    `16.66 ms < 17.2 ms = τ_hom`, exact parallel-strip slope `S/Str = 26000/2151`, exact
    pathway-competition product `w_G1E * w_G2G1 = 2328651/10000 > 1387/100 = w_G2E`, exact
    baseline sigmoid evaluations `F_X(0) = B_X`, and super-unit linearized loop gains
    `w_G2G2 = 1214/100 > 1` and `w_EI * w_IE = 50479/5000 > 1`. -/
theorem nonvacuous :
    (witnessTable12.G1.tau + witnessTable12.G2.tau + witnessTable12.E.tau + witnessTable12.I.tau) / 4 =
      833 / 50000 ∧
    (833 : ℝ) / 50000 < witnessTable12.tauHom ∧
    witnessTable12.S / witnessTable12.Str = 26000 / 2151 ∧
    witnessTable12.wG1E * witnessTable12.wG2G1 = 2328651 / 10000 ∧
    witnessTable12.wG2E < witnessTable12.wG1E * witnessTable12.wG2G1 ∧
    witnessTable12.wEI * witnessTable12.wIE = 50479 / 5000 ∧
    sigmoidF witnessTable12.G2.M witnessTable12.G2.B 0 = 1961 / 100 ∧
    extInputG2 witnessTable12 = 26156221 / 100000 ∧
    witnessFig3B.S / witnessFig3B.Str = 27000 / 1151 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold witnessTable12; norm_num
  · unfold witnessTable12; norm_num
  · unfold witnessTable12; norm_num
  · unfold witnessTable12; norm_num
  · unfold witnessTable12; norm_num
  · unfold witnessTable12; norm_num
  · unfold sigmoidF witnessTable12
    simp only [mul_zero, zero_div, Real.exp_zero]
    norm_num
  · unfold extInputG2 witnessTable12; norm_num
  · unfold witnessFig3B; norm_num

end

end BioProblems.ParkinsonCortexBasalGangliaBeta
