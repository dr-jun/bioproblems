import Mathlib

/-!
# Firing Statistics in the Bistable Regime of Neurons with Homoclinic Spike Generation

Formal specification for Jan-Hendrik Schleimer, Janina Hesse, Susana Andrea Contreras,
and Susanne Schreiber (2021), *Physical Review E* 103(1):012407
(DOI:10.1103/PhysRevE.103.012407), `arXiv:1902.00951` (`q-bio.NC`).

Anchors all 5 formal statements to exact equations and line ranges in `stuttering-arxiv.tex`:
1. Renewal ISI mixture Laplace transform, exact mean/variance, super-Poissonian CV²/Fano
   peak, and geometric burst-length renewal statistics (`L476, L884, L942-L956`).
2. Projected 1D Fokker-Planck stationary density, exact Gaussian splitting probability,
   cubic saddle-node potential barrier, and verbatim audit of the coupled published
   errata at `L648`, `L667`, `L835`, and `L850` (`L602, L636, L645-L667, L835-L850`).
3. Limit-cycle-to-separatrix distance `d_lc(I)`, homoclinic logarithmic period scaling
   `τ_lc(d)`, and verbatim audit of the `√2` linearization erratum at `L712` (`L699, L712, L775`).
4. Inverse Gaussian `L770` exact mode vs printed `L985` erratum, plus exact Volterra
   exponential-convolution ODE derivation and HOM mixture unimodality theorem
   (`L770, L821, L833, L985-L1028`).
5. Exact 2D saddle eigenvalues/eigenvectors and Appendix C perturbation-expansion errata
   (`L1496-L1526`), together with the subcritical Hopf uniform-exit ellipse and Lyapunov
   diffusion equation (`L1113, L1200-L1209`).
-/

namespace BioProblems.HomoclinicBistableNeuronStats

open MeasureTheory

/-! ### Definitions for Statement 1: Renewal ISI Mixture, Laplace Moments, and Burst Length -/

/-- Inverse Gaussian Laplace transform `P_lc(s)` (`L946`). -/
noncomputable def invGaussLaplace (tlc siglc s : ℝ) : ℝ :=
  Real.exp ((1 - Real.sqrt (1 + 2 * s * siglc ^ 2 * tlc ^ 2)) / (siglc ^ 2 * tlc))

/-- Complete bistable ISI mixture Laplace transform `P_isi(s)` (`L949`, `eq:isilaplace`). -/
noncomputable def isiLaplace (w tlc siglc te s : ℝ) : ℝ :=
  (1 - w) * invGaussLaplace tlc siglc s + w * invGaussLaplace tlc siglc s / (1 + s * te)

/-- Closed-form ISI mean `μ_isi = w * τ_e + τ_lc` (`L953`, `eq:samplemean`). -/
def isiMean (w tlc te : ℝ) : ℝ := w * te + tlc

/-- Closed-form ISI variance `σ_isi^2 = (2 - w) * w * τ_e^2 + τ_lc^3 * σ_lc^2` (`L956`, `eq:samplevar`). -/
def isiVar (w tlc siglc te : ℝ) : ℝ := (2 - w) * w * te ^ 2 + tlc ^ 3 * siglc ^ 2

/-- Zero-jitter switching squared coefficient of variation (asymptotic renewal Fano factor). -/
noncomputable def switchingCV2 (w tlc te : ℝ) : ℝ :=
  (2 - w) * w * te ^ 2 / (w * te + tlc) ^ 2

/-- Geometric burst-length PMF `p(k+1) = w * (1 - w)^k` for `k : ℕ` (`L884`, `eq:burstlength`). -/
def burstLengthPMF (w : ℝ) (k : ℕ) : ℝ := w * (1 - w) ^ k

/-! ### Definitions for Statement 2: 1D Fokker-Planck, Splitting Probability, and Kramers Barrier -/

/-- Error function `erf(z) = (2 / √π) ∫₀ᶻ exp(-u²) du`. -/
noncomputable def erf (z : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ u in (0 : ℝ)..z, Real.exp (-(u ^ 2))

/-- Gaussian splitting ratio `(∫_d^∞ exp(-α y²) dy) / (∫_{-∞}^∞ exp(-α y²) dy)` (`L636`, `eq:mixfacdef`). -/
noncomputable def gaussianTailRatio (alpha d : ℝ) : ℝ :=
  (∫ y in Set.Ioi d, Real.exp (-alpha * y ^ 2)) / (∫ y : ℝ, Real.exp (-alpha * y ^ 2))

/-- True stationary Fokker-Planck density `N * exp(-2 U(y) / σ²)` for `L645`. -/
noncomputable def fpStationaryTrue (U : ℝ → ℝ) (N sigma y : ℝ) : ℝ :=
  N * Real.exp (-2 * U y / sigma ^ 2)

/-- Printed `L648` stationary density `N * exp(-U(y) / (2 σ²))` (erratum: exponent off by factor 4). -/
noncomputable def fpStationaryPrintedL648 (U : ℝ → ℝ) (N sigma y : ℝ) : ℝ :=
  N * Real.exp (-U y / (2 * sigma ^ 2))

/-- Quadratic saddle-barrier potential `U_quad(y) = -(λ₁ / 2) y²` (`L661`). -/
noncomputable def quadBarrierPotential (lam1 y : ℝ) : ℝ := -(lam1 / 2) * y ^ 2

/-- Exact splitting probability derived from the true stationary FPE density of `L645`. -/
noncomputable def splitProbExact (dlc lam1 sigm : ℝ) : ℝ :=
  (1 - erf (dlc * Real.sqrt lam1 / sigm)) / 2

/-- Printed `L667` splitting probability (`eq:splitprob`), inherited from `L648`. -/
noncomputable def splitProbPrintedL667 (dlc lam1 sigm : ℝ) : ℝ :=
  (1 - erf (dlc * Real.sqrt lam1 / (2 * sigm))) / 2

/-- Cubic saddle-node potential `U_sn(y)` (`L846`). -/
noncomputable def cubicSNPotential (I Isn Cm a ysn y : ℝ) : ℝ :=
  (Isn - I) * (y - ysn) / Cm + a * (y - ysn) ^ 3 / 3

/-- Printed `L850` cubic potential barrier formula (erratum: `+ a/12` instead of `- a/12`). -/
noncomputable def deltaUSNPrintedL850 (I Isn Cm a ys yn : ℝ) : ℝ :=
  (I - Isn) * (yn - ys) / Cm + a / 12 * (yn - ys) ^ 3

/-! ### Definitions for Statement 3: Limit-Cycle Distance and Homoclinic Period Scaling -/

/-- Exact limit-cycle-to-separatrix distance `d_lc(I)` (`L699`, `eq:distlc`). -/
noncomputable def distLC (l11 a Cm Isn Ihom I : ℝ) : ℝ :=
  Real.sqrt (l11 / (a * Cm)) * (Real.sqrt (Isn - Ihom) - Real.sqrt (Isn - I))

/-- Exact first-order Taylor linearization of `d_lc(I)` at `I = I_hom`. -/
noncomputable def distLCLinExact (l11 a Cm Isn Ihom I : ℝ) : ℝ :=
  Real.sqrt (l11 / (4 * a * Cm)) * ((I - Ihom) / Real.sqrt (Isn - Ihom))

/-- Printed `L712` linearization (`eq:dlcappr`; erratum: `2` instead of `4` inside `√`). -/
noncomputable def distLCPrintedL712 (l11 a Cm Isn Ihom I : ℝ) : ℝ :=
  Real.sqrt (l11 / (2 * a * Cm)) * ((I - Ihom) / Real.sqrt (Isn - Ihom))

/-- Homoclinic logarithmic limit-cycle period scaling `τ_lc(d) = -(1/λ₁) ln d` (`L775`, `eq:meanintra`). -/
noncomputable def homoclinicPeriod (lam1 d : ℝ) : ℝ := -(1 / lam1) * Real.log d

/-! ### Definitions for Statement 4: Inverse Gaussian Mode and HOM Unimodality Convolution -/

/-- Inverse Gaussian intraburst density `p_lc(t)` as printed in `L770` (`eq:invGauss`). -/
noncomputable def invGaussL770 (tlc Dlc t : ℝ) : ℝ :=
  Real.exp (-((t - tlc) ^ 2) / (tlc ^ 2 * Dlc * t)) / Real.sqrt (Real.pi * Dlc * t ^ 3)

/-- Exact unique mode of `invGaussL770`. -/
noncomputable def invGaussModeExactL770 (tlc Dlc : ℝ) : ℝ :=
  tlc * (Real.sqrt (1 + (9 / 16 : ℝ) * tlc ^ 2 * Dlc ^ 2) - (3 / 4 : ℝ) * tlc * Dlc)

/-- Mode formula printed in `L985` (corresponds to shape `λ = 1 / D_lc`, not `L770`'s `2 / D_lc`). -/
noncomputable def invGaussModePrintedL985 (tlc Dlc : ℝ) : ℝ :=
  tlc * (Real.sqrt (1 + (9 / 4 : ℝ) * tlc ^ 2 * Dlc ^ 2) - (3 / 2 : ℝ) * tlc * Dlc)

/-- Exponential-kernel convolution `p_fp(t) = ∫₀ᵗ p_lc(t - r) (e^{-r/τ_e}/τ_e) dr` (`L821, L833`). -/
noncomputable def expConvPDF (plc : ℝ → ℝ) (te t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, plc (t - r) * (Real.exp (-r / te) / te)

/-- Full ISI mixture density `p_isi(t) = (1 - w) p_lc(t) + w p_fp(t)` (`L476`, `eq:isipdf`). -/
def isiMixturePDF (w : ℝ) (plc pfp : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - w) * plc t + w * pfp t

/-! ### Definitions for Statement 5: Saddle Eigenvectors and Subcritical Hopf Uniform Exit -/

/-- Planar Jacobian `J = [[a, b], [c, d]]` (`L1496`). -/
def planarJac (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![a, b; c, d]

/-- Exact unstable and stable eigenvalues `λ_{1,2} = (a + d ± √((a-d)² + 4bc)) / 2` (`L1499-L1500`). -/
noncomputable def saddleLam1 (a b c d : ℝ) : ℝ :=
  (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2

noncomputable def saddleLam2 (a b c d : ℝ) : ℝ :=
  (a + d - Real.sqrt ((a - d) ^ 2 + 4 * b * c)) / 2

/-- Second component of the saddle right/left eigenvectors as a function of `λ₁` (`L1506-L1507`). -/
noncomputable def saddleR1Comp2 (sn taun lam1 : ℝ) : ℝ := sn / (1 + taun * lam1)
noncomputable def saddleL1Comp2 (b taun lam1 : ℝ) : ℝ := taun * b / (1 + taun * lam1)

/-- Outer product `u vᵀ` for vectors in `ℝ²`. -/
def outer2 (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => u i * v j

/-- Hopf ellipse covariance matrix `Σ = q_Re q_Reᵀ + q_Im q_Imᵀ` (`L1207`). -/
def hopfSigma (qRe qIm : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  outer2 qRe qRe + outer2 qIm qIm

/-- Exact stationary OU diffusion matrix `D_exact = -(J Σ + Σ Jᵀ) / 2` matching `L1113`. -/
noncomputable def hopfDiffExact (J Sigma : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-(1 / 2 : ℝ)) • (J * Sigma + Sigma * J.transpose)

/-- Printed `L1209` (`eq:optnoise`) diffusion matrix `D_L1209 = -(J Σ + Σ Jᵀ)`. -/
def hopfDiffPrintedL1209 (J Sigma : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(J * Sigma + Sigma * J.transpose)

/-- Hopf ellipse trajectory `Γ(t) = ε (cos(ω t) q_Re - sin(ω t) q_Im)` (`L1202`). -/
noncomputable def hopfEllipse (eps omega : ℝ) (qRe qIm : Fin 2 → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  fun i => eps * (Real.cos (omega * t) * qRe i - Real.sin (omega * t) * qIm i)

/-! ### The 5 Formal Statements -/

/-- Statement 1 (`L476, L884, L942-L956`):
    (i) Exact normalization and first/second Laplace derivatives of `P_isi(s)` at `s = 0`
        recovering `μ_isi = w τ_e + τ_lc` (`L953`) and `σ_isi² = (2 - w) w τ_e² + τ_lc³ σ_lc²` (`L956`).
    (ii) Exact global maximum of switching `CV_0²(w)` on `(0, 1]` at `w* = τ_lc / (τ_e + τ_lc)`,
         sub-Poissonian endpoint `CV_0²(1) < 1`, and exact super-Poissonian threshold
         `CV_0²(w*) > 1 ↔ τ_e > (1 + √2) τ_lc`.
    (iii) Exact geometric burst-length renewal series (`L884`): normalization `= 1`, mean `= 1/w`,
          and second moment `= (2 - w) / w²` (hence variance `(1 - w) / w²`). -/
def StatementISIMixtureMomentsAndBurstRenewal : Prop :=
  (∀ w tlc siglc te : ℝ, 0 < tlc → 0 < siglc → 0 < te →
    invGaussLaplace tlc siglc 0 = 1 ∧
    isiLaplace w tlc siglc te 0 = 1 ∧
    HasDerivAt (isiLaplace w tlc siglc te) (-(isiMean w tlc te)) 0 ∧
    HasDerivAt (deriv (isiLaplace w tlc siglc te))
      (isiMean w tlc te ^ 2 + isiVar w tlc siglc te) 0) ∧
  (∀ tlc te : ℝ, 0 < tlc → 0 < te →
    let wStar := tlc / (te + tlc)
    0 < wStar ∧ wStar < 1 ∧
    switchingCV2 wStar tlc te = te ^ 2 / (tlc * (2 * te + tlc)) ∧
    switchingCV2 1 tlc te < 1 ∧
    (∀ w : ℝ, 0 < w → w ≤ 1 →
      switchingCV2 wStar tlc te - switchingCV2 w tlc te =
        te ^ 2 * ((te + tlc) * w - tlc) ^ 2 /
          (tlc * (2 * te + tlc) * (w * te + tlc) ^ 2) ∧
      switchingCV2 w tlc te ≤ switchingCV2 wStar tlc te) ∧
    (1 < switchingCV2 wStar tlc te ↔ (1 + Real.sqrt 2) * tlc < te)) ∧
  (∀ w : ℝ, 0 < w → w < 1 →
    HasSum (burstLengthPMF w) 1 ∧
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * burstLengthPMF w k) (1 / w) ∧
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * burstLengthPMF w k) ((2 - w) / w ^ 2))

/-- Statement 2 (`L602, L636, L645-L667, L835-L850`):
    (i) Fokker-Planck stationary audit (`L645` vs `L648`): `fpStationaryTrue` produces zero
        probability flux identically, whereas `fpStationaryPrintedL648` leaves flux
        `(3/4) U'(y) p_L648(y)` and nonzero FPE divergence `-(3/4) λ₁ N < 0` at `y = 0`
        for the quadratic saddle barrier `U_quad(y) = -(λ₁/2) y²`.
    (ii) Exact Gaussian integral evaluation of `eq:mixfacdef` (`L636`) proves
         `gaussianTailRatio (λ₁ / σ_m²) d_lc = splitProbExact` while `L648` produces
         `gaussianTailRatio (λ₁ / (4 σ_m²)) d_lc = splitProbPrintedL667` (`L667`), with
         agreement `= 1/2` at `d_lc = 0` and strict overestimation
         `0 < splitProbExact < splitProbPrintedL667 < 1/2` for all `d_lc > 0`.
    (iii) Cubic saddle-node potential `U_sn` (`L846`) vs printed barrier `L850`: exact
          difference has `- (a/12)(y_n - y_s)³` (differing from `L850` by `-(a/6)(y_n - y_s)³`),
          and at the saddle/node critical points (`I < I_sn, a < 0, C_m > 0`) the exact barrier
          is `(4 / (3 √(-a))) ((I_sn - I)/C_m)^(3/2)`, `U_sn''(y_s) = -λ₁ < 0 < +λ₁ = U_sn''(y_n)`,
          `deltaUSNPrintedL850 = 2 * ΔU_exact`, and the printed Kramers exponent
          `deltaUSNPrintedL850 / (2 σ²)` is still half of the true Arrhenius exponent `2 ΔU_exact / σ²`. -/
def StatementFokkerPlanckSplittingAndKramersAudit : Prop :=
  (∀ (U : ℝ → ℝ) (N sigma y U' : ℝ), sigma ≠ 0 → HasDerivAt U U' y →
    HasDerivAt (fpStationaryTrue U N sigma)
      (-(2 * U' / sigma ^ 2) * fpStationaryTrue U N sigma y) y ∧
    U' * fpStationaryTrue U N sigma y +
      (sigma ^ 2 / 2) * (-(2 * U' / sigma ^ 2) * fpStationaryTrue U N sigma y) = 0 ∧
    HasDerivAt (fpStationaryPrintedL648 U N sigma)
      (-(U' / (2 * sigma ^ 2)) * fpStationaryPrintedL648 U N sigma y) y ∧
    U' * fpStationaryPrintedL648 U N sigma y +
      (sigma ^ 2 / 2) * (-(U' / (2 * sigma ^ 2)) * fpStationaryPrintedL648 U N sigma y) =
      (3 / 4 : ℝ) * U' * fpStationaryPrintedL648 U N sigma y) ∧
  (∀ N sigma lam1 : ℝ, 0 < N → 0 < sigma → 0 < lam1 →
    HasDerivAt
      (fun y => deriv (quadBarrierPotential lam1) y *
          fpStationaryPrintedL648 (quadBarrierPotential lam1) N sigma y +
        (sigma ^ 2 / 2) *
          deriv (fpStationaryPrintedL648 (quadBarrierPotential lam1) N sigma) y)
      (-(3 / 4 : ℝ) * lam1 * N) 0) ∧
  (∀ dlc lam1 sigm : ℝ, 0 < lam1 → 0 < sigm →
    gaussianTailRatio (lam1 / sigm ^ 2) dlc = splitProbExact dlc lam1 sigm ∧
    gaussianTailRatio (lam1 / (4 * sigm ^ 2)) dlc = splitProbPrintedL667 dlc lam1 sigm ∧
    splitProbExact 0 lam1 sigm = 1 / 2 ∧
    splitProbPrintedL667 0 lam1 sigm = 1 / 2 ∧
    (0 < dlc →
      0 < splitProbExact dlc lam1 sigm ∧
      splitProbExact dlc lam1 sigm < splitProbPrintedL667 dlc lam1 sigm ∧
      splitProbPrintedL667 dlc lam1 sigm < 1 / 2)) ∧
  (∀ I Isn Cm a ys yn : ℝ, Cm ≠ 0 →
    let ysn := (ys + yn) / 2
    cubicSNPotential I Isn Cm a ysn ys - cubicSNPotential I Isn Cm a ysn yn =
      (I - Isn) * (yn - ys) / Cm - a / 12 * (yn - ys) ^ 3 ∧
    (cubicSNPotential I Isn Cm a ysn ys - cubicSNPotential I Isn Cm a ysn yn) -
      deltaUSNPrintedL850 I Isn Cm a ys yn = -(a / 6) * (yn - ys) ^ 3) ∧
  (∀ I Isn Cm a ysn sigma : ℝ, I < Isn → 0 < Cm → a < 0 → 0 < sigma →
    let delta := Real.sqrt ((Isn - I) / ((-a) * Cm))
    let ys := ysn + delta
    let yn := ysn - delta
    let lam1 := 2 * Real.sqrt ((-a) * (Isn - I) / Cm)
    let dU := cubicSNPotential I Isn Cm a ysn ys - cubicSNPotential I Isn Cm a ysn yn
    HasDerivAt (cubicSNPotential I Isn Cm a ysn) 0 ys ∧
    HasDerivAt (cubicSNPotential I Isn Cm a ysn) 0 yn ∧
    HasDerivAt (deriv (cubicSNPotential I Isn Cm a ysn)) (-lam1) ys ∧
    HasDerivAt (deriv (cubicSNPotential I Isn Cm a ysn)) lam1 yn ∧
    dU = (2 / 3 : ℝ) * ((I - Isn) * (yn - ys) / Cm) ∧
    dU = (4 / (3 * Real.sqrt (-a))) * ((Isn - I) / Cm) ^ (3 / 2 : ℝ) ∧
    0 < dU ∧
    deltaUSNPrintedL850 I Isn Cm a ys yn = 2 * dU ∧
    deltaUSNPrintedL850 I Isn Cm a ys yn / (2 * sigma ^ 2) = (1 / 2 : ℝ) * (2 * dU / sigma ^ 2))

/-- Statement 3 (`L699, L712, L775`):
    (i) Exact rationalization, boundary values, strict monotonicity, `HasDerivAt` tangent
        at `I_hom`, and strict two-sided convex envelope for `distLC` (`L699`).
    (ii) Exact audit of the printed `L712` (`eq:dlcappr`) linearization:
         `distLCPrintedL712 = √2 * distLCLinExact`, exact crossover at
         `I - I_hom = (2√2 - 2)(I_sn - I_hom)`, and strict overestimation
         `distLC < distLCPrintedL712` on `0 < I - I_hom < (2√2 - 2)(I_sn - I_hom)`.
    (iii) Homoclinic logarithmic period scaling `τ_lc(d) = -(1/λ₁) ln d` (`L775`):
          positivity, strict antitone monotonicity, multiplicativity, and divergence as `d → 0⁺`. -/
def StatementLimitCycleDistanceAndHomoclinicScaling : Prop :=
  (∀ l11 a Cm Isn Ihom : ℝ, 0 < l11 → 0 < a → 0 < Cm → Ihom < Isn →
    distLC l11 a Cm Isn Ihom Ihom = 0 ∧
    distLC l11 a Cm Isn Ihom Isn = Real.sqrt (l11 * (Isn - Ihom) / (a * Cm)) ∧
    HasDerivAt (distLC l11 a Cm Isn Ihom)
      (Real.sqrt (l11 / (4 * a * Cm)) / Real.sqrt (Isn - Ihom)) Ihom ∧
    (∀ I : ℝ, Ihom ≤ I → I ≤ Isn →
      distLC l11 a Cm Isn Ihom I =
        Real.sqrt (l11 / (a * Cm)) *
          ((I - Ihom) / (Real.sqrt (Isn - Ihom) + Real.sqrt (Isn - I)))) ∧
    (∀ I1 I2 : ℝ, Ihom ≤ I1 → I1 < I2 → I2 ≤ Isn →
      distLC l11 a Cm Isn Ihom I1 < distLC l11 a Cm Isn Ihom I2) ∧
    (∀ I : ℝ, Ihom < I → I ≤ Isn →
      distLCLinExact l11 a Cm Isn Ihom I < distLC l11 a Cm Isn Ihom I ∧
      distLC l11 a Cm Isn Ihom I ≤ 2 * distLCLinExact l11 a Cm Isn Ihom I ∧
      distLCPrintedL712 l11 a Cm Isn Ihom I =
        Real.sqrt 2 * distLCLinExact l11 a Cm Isn Ihom I ∧
      distLCPrintedL712 l11 a Cm Isn Ihom I ≠ distLCLinExact l11 a Cm Isn Ihom I) ∧
    (let Icross := Ihom + (2 * Real.sqrt 2 - 2) * (Isn - Ihom)
     distLC l11 a Cm Isn Ihom Icross = distLCPrintedL712 l11 a Cm Isn Ihom Icross ∧
     (∀ I : ℝ, Ihom < I → I < Icross →
       distLC l11 a Cm Isn Ihom I < distLCPrintedL712 l11 a Cm Isn Ihom I))) ∧
  (∀ lam1 : ℝ, 0 < lam1 →
    (∀ d : ℝ, 0 < d → d < 1 → 0 < homoclinicPeriod lam1 d) ∧
    (∀ d1 d2 : ℝ, 0 < d1 → d1 < d2 → homoclinicPeriod lam1 d2 < homoclinicPeriod lam1 d1) ∧
    (∀ d1 d2 : ℝ, 0 < d1 → 0 < d2 →
      homoclinicPeriod lam1 (d1 * d2) = homoclinicPeriod lam1 d1 + homoclinicPeriod lam1 d2) ∧
    (∀ M : ℝ, ∃ delta : ℝ, 0 < delta ∧ ∀ d : ℝ, 0 < d → d < delta → M < homoclinicPeriod lam1 d))

/-- Statement 4 (`L770, L821, L833, L985-L1028`):
    (i) Exact derivative and unique mode `invGaussModeExactL770 ∈ (0, τ_lc)` of `invGaussL770`
        (`L770`), plus refutation of the printed `L985` mode formula:
        `0 < invGaussModePrintedL985 < invGaussModeExactL770 < τ_lc` and
        `deriv (invGaussL770 τ_lc D_lc) (invGaussModePrintedL985 τ_lc D_lc) > 0`.
    (ii) Exact FTC proof that the Volterra exponential convolution `expConvPDF plc te` (`L821, L833`)
         satisfies `τ_e p_fp'(t) = p_lc(t) - p_fp(t)` (`L990`) and second-derivative curvature
         `p_fp''(t) = (p_lc'(t) - p_fp'(t)) / τ_e` (`L995`).
    (iii) Complete HOM mixture unimodality theorem (`L992-L1028`): crossing at `p_fp'(t_fp) = 0`,
          mode ordering `t_lc < t_fp`, mode confinement to `[t_lc, t_fp]`, strict concavity on
          `[t_lc, min(t_tilde, t_fp)]` giving at most one critical point there, and explicit
          large-`τ_e` threshold `τ_e > w M / ((1 - w) c)` yielding strict decay on `[t_tilde, t_fp]`
          and global unimodality. -/
def StatementInverseGaussianModeAndHOMUnimodality : Prop :=
  (∀ tlc Dlc : ℝ, 0 < tlc → 0 < Dlc →
    let tHat := invGaussModeExactL770 tlc Dlc
    let tL985 := invGaussModePrintedL985 tlc Dlc
    0 < tL985 ∧ tL985 < tHat ∧ tHat < tlc ∧
    (∀ t : ℝ, 0 < t →
      HasDerivAt (invGaussL770 tlc Dlc)
        (invGaussL770 tlc Dlc t *
          ((-2 * t ^ 2 - 3 * tlc ^ 2 * Dlc * t + 2 * tlc ^ 2) / (2 * tlc ^ 2 * Dlc * t ^ 2)))
        t) ∧
    HasDerivAt (invGaussL770 tlc Dlc) 0 tHat ∧
    (∀ t : ℝ, 0 < t → t < tHat → 0 < deriv (invGaussL770 tlc Dlc) t) ∧
    (∀ t : ℝ, tHat < t → deriv (invGaussL770 tlc Dlc) t < 0) ∧
    0 < deriv (invGaussL770 tlc Dlc) tL985) ∧
  (∀ (plc : ℝ → ℝ) (te : ℝ), Continuous plc → 0 < te →
    (∀ t : ℝ,
      HasDerivAt (expConvPDF plc te) ((plc t - expConvPDF plc te t) / te) t) ∧
    (∀ t p' : ℝ, HasDerivAt plc p' t →
      HasDerivAt (deriv (expConvPDF plc te))
        ((p' - deriv (expConvPDF plc te) t) / te) t)) ∧
  (∀ (plc pfp : ℝ → ℝ) (w te tlc tfp ttilde M c : ℝ),
    0 < w → w < 1 → 0 < te → 0 < tlc → tlc < tfp → tlc ≤ ttilde →
    0 < M → 0 < c →
    (∀ t : ℝ, 0 < t → HasDerivAt pfp ((plc t - pfp t) / te) t) →
    (∀ t : ℝ, 0 < t → HasDerivAt (deriv pfp) ((deriv plc t - deriv pfp t) / te) t) →
    (∀ t : ℝ, 0 < t → DifferentiableAt ℝ plc t) →
    (∀ t : ℝ, 0 < t → t < tlc → 0 < deriv plc t ∧ 0 < deriv pfp t) →
    (∀ t : ℝ, tlc < t → t < tfp → deriv plc t < 0 ∧ 0 < deriv pfp t) →
    (∀ t : ℝ, tfp < t → deriv plc t < 0 ∧ deriv pfp t < 0) →
    (deriv pfp tfp = 0) →
    (∀ t : ℝ, tlc ≤ t → t ≤ min ttilde tfp →
      HasDerivAt (deriv plc) (deriv (deriv plc) t) t ∧ deriv (deriv plc) t ≤ 0) →
    (∀ t : ℝ, ttilde ≤ t → t ≤ tfp → plc t ≤ M ∧ 0 ≤ pfp t ∧ deriv plc t ≤ -c) →
    -- Crossing and strict concavity on (tlc, tfp)
    plc tfp = pfp tfp ∧
    (∀ t : ℝ, tlc < t → t < tfp → deriv (deriv pfp) t < 0) ∧
    -- Mode confinement to [tlc, tfp]
    (∀ t : ℝ, 0 < t → t < tlc → 0 < deriv (isiMixturePDF w plc pfp) t) ∧
    (∀ t : ℝ, tfp < t → deriv (isiMixturePDF w plc pfp) t < 0) ∧
    -- At most one critical point on [tlc, min(ttilde, tfp)]
    (∀ t1 t2 : ℝ, tlc ≤ t1 → t1 < t2 → t2 ≤ min ttilde tfp →
      deriv (isiMixturePDF w plc pfp) t2 < deriv (isiMixturePDF w plc pfp) t1) ∧
    -- Large-te strict decay on [ttilde, tfp] completing global unimodality
    (w * M / ((1 - w) * c) < te →
      ∀ t : ℝ, ttilde ≤ t → t ≤ tfp → deriv (isiMixturePDF w plc pfp) t < 0))

/-- Statement 5 (`L1113, L1200-L1209, L1496-L1526`):
    (i) Exact 2D Jacobian eigenvalues, right/left saddle eigenvectors, and biorthogonality
        `l₁ · r₂ = 0` (`L1496-L1507`).
    (ii) Exact first-order Taylor expansion with quadratic remainder and `HasDerivAt` at
         `λ₁ = 0` for `r₁,₂(λ₁)` and `l₁,₂(λ₁)`, formally refuting the printed Appendix C
         errata at `L1517` (`+τ_n λ₁` instead of `-τ_n s_n λ₁`) and `L1521`
         (`+τ_n λ₁` instead of `-τ_n² b λ₁`).
    (iii) Exact subcritical Hopf uniform-exit ellipse & Lyapunov theorem (`L1113, L1202-L1209`):
          symmetry of `Σ = q_Re q_Reᵀ + q_Im q_Imᵀ`, exact frequency cancellation
          `J Σ + Σ Jᵀ = 2 α Σ`, constant Mahalanobis radius along `Γ(t)`, exact stationary OU
          Lyapunov solution `J Σ + Σ Jᵀ + 2 D_exact = 0`, and factor-of-2 audit of printed
          `L1209` (`D_L1209 = 2 D_exact`, giving stationary covariance `2 Σ` instead of `Σ`). -/
def StatementSaddleEigenvectorsAndHopfUniformExit : Prop :=
  (∀ a b c d : ℝ, 0 < (a - d) ^ 2 + 4 * b * c →
    let l1 := saddleLam1 a b c d
    let l2 := saddleLam2 a b c d
    let J := planarJac a b c d
    l1 + l2 = a + d ∧
    l1 * l2 = a * d - b * c ∧
    2 * (l1 - d) = Real.sqrt ((a - d) ^ 2 + 4 * b * c) + a - d ∧
    (l1 - d ≠ 0 →
      let r1 : Fin 2 → ℝ := ![1, c / (l1 - d)]
      let lv1 : Fin 2 → ℝ := ![1, b / (l1 - d)]
      J.mulVec r1 = l1 • r1 ∧
      J.transpose.mulVec lv1 = l1 • lv1 ∧
      (l2 - d ≠ 0 → b ≠ 0 → c ≠ 0 →
        dotProduct lv1 ![1, c / (l2 - d)] = 0))) ∧
  (∀ sn b taun : ℝ, 0 < taun →
    HasDerivAt (saddleR1Comp2 sn taun) (-(taun * sn)) 0 ∧
    HasDerivAt (saddleL1Comp2 b taun) (-(taun ^ 2 * b)) 0 ∧
    (∀ lam1 : ℝ, 1 + taun * lam1 ≠ 0 →
      saddleR1Comp2 sn taun lam1 - (sn - taun * sn * lam1) =
        taun ^ 2 * sn * lam1 ^ 2 / (1 + taun * lam1) ∧
      saddleL1Comp2 b taun lam1 - (taun * b - taun ^ 2 * b * lam1) =
        taun ^ 3 * b * lam1 ^ 2 / (1 + taun * lam1)) ∧
    -- Refutation of L1517 (printed slope +taun vs true -taun*sn) and L1521 (printed +taun vs true -taun^2*b)
    (sn ≠ -1 → taun ≠ -(taun * sn)) ∧
    (0 < sn → -(taun * sn) < 0 ∧ 0 < taun) ∧
    (taun * b ≠ -1 → taun ≠ -(taun ^ 2 * b))) ∧
  (∀ (J : Matrix (Fin 2) (Fin 2) ℝ) (qRe qIm : Fin 2 → ℝ) (alpha omega eps t : ℝ),
    J.mulVec qRe = alpha • qRe - omega • qIm →
    J.mulVec qIm = omega • qRe + alpha • qIm →
    let Sigma := hopfSigma qRe qIm
    let Dex := hopfDiffExact J Sigma
    let DL := hopfDiffPrintedL1209 J Sigma
    Sigma.transpose = Sigma ∧
    J * Sigma + Sigma * J.transpose = (2 * alpha) • Sigma ∧
    Dex = (-alpha) • Sigma ∧
    J * Sigma + Sigma * J.transpose + (2 : ℝ) • Dex = 0 ∧
    DL = (2 : ℝ) • Dex ∧
    J * ((2 : ℝ) • Sigma) + ((2 : ℝ) • Sigma) * J.transpose + (2 : ℝ) • DL = 0 ∧
    (let Q : Matrix (Fin 2) (Fin 2) ℝ := !![qRe 0, qIm 0; qRe 1, qIm 1]
     let u : Fin 2 → ℝ := ![eps * Real.cos (omega * t), -eps * Real.sin (omega * t)]
     Sigma = Q * Q.transpose ∧
     hopfEllipse eps omega qRe qIm t = Q.mulVec u ∧
     dotProduct u u = eps ^ 2))

theorem nonvacuous :
    ∃ w tlc te : ℝ,
      0 < w ∧ w < 1 ∧ 0 < tlc ∧ 0 < te ∧
      isiMean w tlc te = 2 ∧
      switchingCV2 (tlc / (te + tlc)) tlc te = 9 / 7 ∧
      1 < switchingCV2 (tlc / (te + tlc)) tlc te := by
  refine ⟨1 / 3, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold isiMean; norm_num
  · unfold switchingCV2; norm_num
  · unfold switchingCV2; norm_num

end BioProblems.HomoclinicBistableNeuronStats
