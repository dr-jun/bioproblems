import Mathlib

/-!
# Trained Recurrent Neural Networks Develop Phase-Locked Limit Cycles in a Working Memory Task

Formal specification for Matthijs Pals, Jakob H. Macke, and Omri Barak (2024),
*PLoS Computational Biology* 20(2): e1011852
(DOI:10.1371/journal.pcbi.1011852, PMC10868787, PMID:38315736).

Encodes all five core analytical components of the paper together with verbatim
audits of five published mathematical errata found in the peer-reviewed XML:
1. Rank-2 RNN orthogonal subspace reduction (Eqs. `(1)-(2)`, `(4)`, `(7)-(8)`,
   `e029`-`e038`), closed-form low-pass filtered sinusoidal reference oscillation
   (`e037`) and LFP RMS normalization (`e021`), global trapping barrier (`e043`),
   toroidal phase-space embedding injectivity (`e040`), and verbatim audit of
   **Erratum 1** (`e042` vs `e044`: reversed inequality `rTilde < kappa_1(t)`
   contradicting the authors' own choice `rTilde > kappa_1(0) >= B_1` at `t = 0`).
2. Poincaré return map, Floquet linear stability, 2x2 variational monodromy ODE
   and Liouville determinant identity (`e046`-`e053`), exact 2D Schur-Cohn / Jury
   Floquet stability criterion (`|tr M| < 1 + det M` and `det M < 1`), and verbatim
   audit of **Erratum 2** (Eq. `(9)` `e050` and `e052` evaluate `F(0, psi(t, kappa_c))`
   and `D_psi F(0, psi(t, kappa_c))` at frozen time `t = 0` instead of `t`, violating
   the Fundamental Theorem of Calculus and contradicting `e053`).
3. Gaussian-mixture mean-field reduction (`e058`-`e066`, Eqs. `(10)-(11)`), exact
   scaled-`erf` derivative, Stein's lemma, and Gaussian gain integral `G(Delta) =
   (1 + (pi/2) Delta)^(-1/2)` (noting the omitted chain-rule factor `sqrt(pi)/2` in
   line 1 of `e064`), exact polar projection (`e056`), and verbatim audits of
   **Erratum 3** (`e070` oscillator population `p_1` prints `+sigma_{n1 m2} G` instead
   of `-sigma_{n1 m2} G = +sigma_{n2 m1} G`) and **Erratum 4** (`e073` coupling
   populations `p_2, p_3` both omit `pi` in `sin(phi + 1/4)` and `sin(phi - 3/4)` —
   destroying the claimed zero-stimulus cancellation since `sin(phi+1/4) + sin(phi-3/4)
   = 2 cos(1/2) sin(phi-1/4) != 0` — and invert the input-term signs relative to
   `e055`/`e056` and `e072`).
4. Coupled-oscillator phase locking from Eq. `(3)` and Eq. `(12)` (`e071`): strict
   positivity of the `1:1` and `1:2` harmonic-averaging coefficients `c_1(d_0, q) > 0`
   and `c_2(d_0, q) > 0`, large-amplitude saturation decay `c_1(d_0, q) <= 3 / (d_0 q)^(1/4)`
   (explaining the Fig. 3C low-frequency / low-amplitude stability boundary), bistable
   second-harmonic Adler Arnold tongues (`|Delta omega| < K_2`), and the exact
   stimulus-induced bifurcation (`K_1 = 2 K_2`) collapsing bistability into unique
   in-phase (`pi/4`) or anti-phase (`5 pi/4`) global attraction (Figs. 3B, 4B-C).
5. Multi-item `M`-harmonic phase-coding capacity (S8 Fig: exact `M` stable + `M`
   unstable alternating equilibria spaced by `2 pi / M`, plus S8D orthogonal-phase
   saturation harmonic cancellation of `2 phi` and strict positivity of `4 phi`) and
   continuous hippocampal phase precession (S9 Fig `e081`: exact reduction to
   `-R(s) sin(delta - delta_*(s))` with strictly increasing unique attractor
   `delta_*(s)` on `[0, 1]`), together with verbatim audit of **Erratum 5**
   (S9 Fig `e080` swaps `n^(1) <-> n^(2)` on `p_2`, yielding a counter-rotating
   `-sin(theta + phi)` term instead of `+cos(theta - phi)` and breaking translation
   invariance).
-/

namespace BioProblems.WorkingMemoryRNNLimitCycles

/-- Standard error function `erf(u) = (2 / sqrt(pi)) * int_0^u exp(-x^2) dx`. -/
noncomputable def errorFunc (u : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ x in (0 : ℝ)..u, Real.exp (-(x ^ 2))

/-- Scaled error-function surrogate `erf((sqrt(pi) / 2) * x)` used in `e063`-`e064`
    to approximate `tanh(x)` with matched slope `1` at `0`. -/
noncomputable def scaledErf (x : ℝ) : ℝ :=
  errorFunc (Real.sqrt Real.pi / 2 * x)

/-- Mean-field nonlinear gain `G(Delta) = 1 / sqrt(1 + (pi / 2) * Delta)` (Eq. `(10)`). -/
noncomputable def meanFieldGain (Delta : ℝ) : ℝ :=
  1 / Real.sqrt (1 + Real.pi / 2 * Delta)

/-- Finite-dimensional Euclidean inner product on `Fin N -> R`. -/
def dot {N : ℕ} (a b : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, a j * b j

/-- Finite-dimensional `l_1` norm `|a|_1 = sum_j |a_j|` used in `e043`-`e044`. -/
def l1Norm {N : ℕ} (a : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, |a j|

/-- State vector in the 3D orthogonal basis `x = m^(1) kappa_1 + m^(2) kappa_2 + I_perp v`
    (`e030`). -/
def rank2State {N : ℕ} (m1 m2 Iperp : Fin N → ℝ) (k1 k2 v : ℝ) : Fin N → ℝ :=
  fun j => m1 j * k1 + m2 j * k2 + Iperp j * v

/-- Right-hand side `dx/dt` of the noiseless, stimulus-free rank-2 RNN
    (Eqs. `(1)-(2)`, `(4)`). -/
noncomputable def rank2RHS {N : ℕ} (tau : ℝ)
    (m1 m2 n1 n2 Iosc : Fin N → ℝ) (x : Fin N → ℝ) (u : ℝ) : Fin N → ℝ :=
  fun j =>
    (-x j +
      (1 / (N : ℝ)) *
        (m1 j * dot n1 (fun i => Real.tanh (x i)) +
         m2 j * dot n2 (fun i => Real.tanh (x i))) +
      Iosc j * u) / tau

/-- Right-hand side `d kappa_i / dt` of the latent coordinate ODE Eq. `(8)`. -/
noncomputable def kappaRHS {N : ℕ} (tau : ℝ)
    (nvec : Fin N → ℝ) (alpha : ℝ) (x : Fin N → ℝ) (k u : ℝ) : ℝ :=
  (-k + (1 / (N : ℝ)) * dot nvec (fun j => Real.tanh (x j)) + alpha * u) / tau

/-- Closed-form low-pass filtered sinusoidal input `v(t)` (`e037`) for drive `A sin(omega t)`. -/
noncomputable def filteredOsc (A tau omega c t : ℝ) : ℝ :=
  (A / Real.sqrt ((omega * tau) ^ 2 + 1)) * Real.sin (omega * t - Real.arctan (omega * tau)) +
    c * Real.exp (-t / tau)

/-- Toroidal phase-space visualization transform `e040`. -/
noncomputable def toroidalMap (rTilde k1 k2 theta : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos theta * (rTilde - k1), Real.sin theta * (rTilde - k1), k2)

/-- Non-autonomous driven linear witness vector field `F(t, kappa) = -kappa + cos(t)`
    for auditing Eq. `(9)` (`e050`). -/
noncomputable def poincareTestF (t k : ℝ) : ℝ :=
  -k + Real.cos t

/-- Exact `2 pi`-periodic limit-cycle trajectory of `poincareTestF` starting at `1/2`. -/
noncomputable def poincareTestFlow (t : ℝ) : ℝ :=
  (Real.cos t + Real.sin t) / 2

/-- Periodic `1D` variational coefficient `a(t) = -1 + cos(t) / (2 + sin(t))`
    for auditing `e052` vs `e053`. -/
noncomputable def monodromyTestA (t : ℝ) : ℝ :=
  -1 + Real.cos t / (2 + Real.sin t)

/-- Exact monodromy solution `M(t) = exp(-t) (2 + sin(t)) / 2` of `M'(t) = a(t) M(t)`
    with `M(0) = 1` and `M(2 pi) = exp(-2 pi)`. -/
noncomputable def monodromyTestM (t : ℝ) : ℝ :=
  Real.exp (-t) * (2 + Real.sin t) / 2

/-- Exact `tau`-scaled phase velocity contribution `tau * d phi^(l) / dt` of population `l`
    obtained by projecting Eq. `(10)` into polar coordinates `kappa_1 = r cos phi`,
    `kappa_2 = r sin phi` (`e055`-`e056`, `e065`-`e066`). -/
noncomputable def polarMeanFieldPop
    (s11 s12 s21 s22 sI1 sI2 r phi v Delta : ℝ) : ℝ :=
  meanFieldGain Delta *
    (s12 * (Real.cos phi) ^ 2 - s21 * (Real.sin phi) ^ 2 +
      (s22 - s11) * Real.sin phi * Real.cos phi +
      (v / r) * (sI2 * Real.cos phi - sI1 * Real.sin phi))

/-- Verbatim printed `e070` oscillator population `p_1` phase velocity `+sigma_{n1 m2} G`. -/
noncomputable def p1PhaseVelPrintedE070 (s_n1m2 Delta : ℝ) : ℝ :=
  s_n1m2 * meanFieldGain Delta

/-- Exact `tau`-scaled oscillator population `p_1` phase velocity `-sigma_{n1 m2} G`. -/
noncomputable def p1PhaseVelExact (s_n1m2 Delta : ℝ) : ℝ :=
  -s_n1m2 * meanFieldGain Delta

/-- Verbatim printed `e073` population `p_2` phase velocity (missing `pi` and flipped input sign). -/
noncomputable def p2PhaseVelPrintedE073 (gamma cRec r phi v Delta : ℝ) : ℝ :=
  (Real.sqrt 2 / r * gamma * Real.sin (phi + 1 / 4) * v + cRec * Real.cos (2 * phi)) *
    meanFieldGain Delta

/-- Verbatim printed `e073` population `p_3` phase velocity (missing `pi` and flipped input sign). -/
noncomputable def p3PhaseVelPrintedE073 (gamma cRec r phi v Delta : ℝ) : ℝ :=
  (Real.sqrt 2 / r * gamma * Real.sin (phi - 3 / 4) * v + cRec * Real.cos (2 * phi)) *
    meanFieldGain Delta

/-- Exact `tau`-scaled population `p_2` phase velocity derived from Eq. `(10)` and `e072`. -/
noncomputable def p2PhaseVelExact (gamma cRec r phi v Delta : ℝ) : ℝ :=
  (Real.sqrt 2 / r * gamma * Real.sin (phi - 3 * Real.pi / 4) * v + cRec * Real.cos (2 * phi)) *
    meanFieldGain Delta

/-- Exact `tau`-scaled population `p_3` phase velocity derived from Eq. `(10)` and `e072`. -/
noncomputable def p3PhaseVelExact (gamma cRec r phi v Delta : ℝ) : ℝ :=
  (Real.sqrt 2 / r * gamma * Real.sin (phi + Real.pi / 4) * v + cRec * Real.cos (2 * phi)) *
    meanFieldGain Delta

/-- Periodic nonlinear gain `G_osc(th) = (d_0 + q sin^2 th)^(-1/2)` in Eq. `(12)` (`e071`). -/
noncomputable def oscGain (d0 q th : ℝ) : ℝ :=
  1 / Real.sqrt (d0 + q * (Real.sin th) ^ 2)

/-- Even `2k`-th Fourier cosine coefficient of `oscGain` governing `1 : k` phase locking. -/
noncomputable def oscFourierCos (k : ℕ) (d0 q : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ th in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * (k : ℝ) * th) * oscGain d0 q th

/-- Second-harmonic sine average of `oscGain` (vanishes by evenness). -/
noncomputable def oscFourierSin2 (d0 q : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ th in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * th) * oscGain d0 q th

/-- First-harmonic stimulus averaging weight `(1 / 2 pi) int_0^{2 pi} sin^2(th) G_osc(th) dth`. -/
noncomputable def oscStimWeight (d0 q : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ th in (0 : ℝ)..(2 * Real.pi), (Real.sin th) ^ 2 * oscGain d0 q th

/-- `M`-th harmonic Adler phase-difference vector field `Delta omega + K cos(M delta)`. -/
noncomputable def adlerHarmonic (M : ℕ) (dOmega K delta : ℝ) : ℝ :=
  dOmega + K * Real.cos ((M : ℝ) * delta)

/-- Exact averaged stimulus-modulated phase-difference vector field
    `K_2 cos(2 delta) + sigma K_1 cos(delta + pi/4)` from `p_2 + p_3` (`sigma in {+1, -1}`). -/
noncomputable def stimCoupling (K2 K1 sigma delta : ℝ) : ℝ :=
  K2 * Real.cos (2 * delta) + sigma * K1 * Real.cos (delta + Real.pi / 4)

/-- Sum of two opposite-phase saturating gains (S8D Fig: saturating at `phi` and `phi + pi/2`). -/
noncomputable def orthSatSum (d0 q phi : ℝ) : ℝ :=
  1 / Real.sqrt (d0 + q * (Real.cos phi) ^ 2) + 1 / Real.sqrt (d0 + q * (Real.sin phi) ^ 2)

/-- S9 Fig continuous phase-precession gain weights `A_1(s)` and `A_2(s)` (`e081`). -/
noncomputable def precessionA1 (a b c s : ℝ) : ℝ :=
  a / Real.sqrt (b + c * (Real.sin (Real.pi / 2 * s)) ^ 2)

noncomputable def precessionA2 (a b c s : ℝ) : ℝ :=
  a / Real.sqrt (b + c * (Real.cos (Real.pi / 2 * s)) ^ 2)

/-- Verbatim S9 Fig continuous phase-precession coupling function `g(theta, phi)` (`e081`). -/
noncomputable def precessionCouplingE081 (a b c s th phi : ℝ) : ℝ :=
  Real.sin (th - phi) * precessionA1 a b c s + Real.cos (th - phi) * precessionA2 a b c s

/-- Unique stable locked phase difference `delta_*(s) = arctan(A_2(s) / A_1(s))` of `e081`. -/
noncomputable def precessionLockedPhase (b c s : ℝ) : ℝ :=
  Real.arctan (Real.sqrt ((b + c * (Real.sin (Real.pi / 2 * s)) ^ 2) /
    (b + c * (Real.cos (Real.pi / 2 * s)) ^ 2)))

/-- Exact polar input contribution for a population receiving two orthogonal sinusoidal
    reference channels `sin(theta)` (via `I^(osc_a)`) and `cos(theta)` (via `I^(osc_b)`)
    as in S9 Fig (`e080`). -/
noncomputable def polarTwoOscInput (sIa1 sIa2 sIb1 sIb2 r th phi : ℝ) : ℝ :=
  (1 / r) *
    ((sIa2 * Real.sin th + sIb2 * Real.cos th) * Real.cos phi -
     (sIa1 * Real.sin th + sIb1 * Real.cos th) * Real.sin phi)

/-- Statement 1: Rank-2 RNN orthogonal subspace reduction (Eqs. `(1)-(2)`, `(4)`, `(7)-(8)`,
    `e029`-`e038`), exact low-pass filtered oscillation (`e037`) and LFP RMS normalization
    (`e021`), global trapping barrier (`e043`), toroidal coordinate injectivity (`e040`),
    and verbatim audit of **Erratum 1** (`e042` vs `e044`). -/
def StatementLowRankReductionFilteredOscillationAndToroidAudit : Prop :=
  (∀ (N : ℕ) (tau alpha1 alpha2 : ℝ)
    (m1 m2 Iperp n1 n2 : Fin N → ℝ) (k1 k2 v u : ℝ → ℝ) (t : ℝ),
    0 < N → 0 < tau →
    dot m1 m2 = 0 → dot m1 Iperp = 0 → dot m2 Iperp = 0 →
    dot m1 m1 ≠ 0 → dot m2 m2 ≠ 0 → dot Iperp Iperp ≠ 0 →
    let Iosc : Fin N → ℝ := fun j => Iperp j + m1 j * alpha1 + m2 j * alpha2
    let x : ℝ → Fin N → ℝ := fun s => rank2State m1 m2 Iperp (k1 s) (k2 s) (v s)
    HasDerivAt k1 (kappaRHS tau n1 alpha1 (x t) (k1 t) (u t)) t →
    HasDerivAt k2 (kappaRHS tau n2 alpha2 (x t) (k2 t) (u t)) t →
    HasDerivAt v ((-v t + u t) / tau) t →
    (dot m1 (x t) / dot m1 m1 = k1 t ∧
     dot m2 (x t) / dot m2 m2 = k2 t ∧
     dot Iperp (x t) / dot Iperp Iperp = v t ∧
     ∀ j : Fin N, HasDerivAt (fun s => x s j) (rank2RHS tau m1 m2 n1 n2 Iosc (x t) (u t) j) t)) ∧
  (∀ A tau omega c : ℝ, 0 < tau →
    (∀ t : ℝ, HasDerivAt (filteredOsc A tau omega c)
      ((-filteredOsc A tau omega c t + A * Real.sin (omega * t)) / tau) t) ∧
    (0 < omega → 0 < Real.arctan (omega * tau) ∧ Real.arctan (omega * tau) < Real.pi / 2) ∧
    (∀ omega1 omega2 : ℝ, 0 ≤ omega1 → omega1 < omega2 →
      1 / Real.sqrt ((omega2 * tau) ^ 2 + 1) < 1 / Real.sqrt ((omega1 * tau) ^ 2 + 1)) ∧
    Filter.Tendsto (fun t : ℝ => c * Real.exp (-t / tau)) Filter.atTop (nhds 0)) ∧
  (Real.sqrt ((1 / (2 * Real.pi)) * ∫ th in (0 : ℝ)..(2 * Real.pi), (Real.sin th) ^ 2) =
    1 / Real.sqrt 2) ∧
  (∀ (N : ℕ) (tau alpha1 A rTilde : ℝ) (n1 : Fin N → ℝ)
    (x : ℝ → Fin N → ℝ) (k1 u : ℝ → ℝ),
    0 < N → 0 < tau → 0 ≤ A →
    let B1 : ℝ := (1 / (N : ℝ)) * l1Norm n1 + |alpha1| * A
    (∀ t : ℝ, 0 ≤ t → |u t| ≤ A) →
    (∀ t : ℝ, 0 ≤ t → HasDerivAt k1 (kappaRHS tau n1 alpha1 (x t) (k1 t) (u t)) t) →
    (∀ t : ℝ, 0 ≤ t → B1 < k1 t → kappaRHS tau n1 alpha1 (x t) (k1 t) (u t) < 0) ∧
    (∀ t : ℝ, 0 ≤ t → k1 t < -B1 → 0 < kappaRHS tau n1 alpha1 (x t) (k1 t) (u t)) ∧
    (k1 0 < rTilde → B1 < rTilde → ∀ t : ℝ, 0 ≤ t → k1 t < rTilde)) ∧
  (∀ rTilde k1 k2 theta k1' k2' theta' : ℝ,
    k1 < rTilde → k1' < rTilde →
    0 ≤ theta → theta < 2 * Real.pi →
    0 ≤ theta' → theta' < 2 * Real.pi →
    toroidalMap rTilde k1 k2 theta = toroidalMap rTilde k1' k2' theta' →
    k1 = k1' ∧ k2 = k2' ∧ theta = theta') ∧
  (∀ rTilde delta : ℝ,
    toroidalMap rTilde rTilde 0 0 = toroidalMap rTilde rTilde 0 Real.pi ∧
    toroidalMap rTilde (rTilde - delta) 0 0 = toroidalMap rTilde (rTilde + delta) 0 Real.pi) ∧
  (∀ rTilde k1_0 B1 : ℝ, rTilde > k1_0 → k1_0 ≥ B1 → ¬(rTilde < k1_0))

/-- Statement 2: Poincaré return map, Floquet multiplier decay (`e046`-`e049`), 2x2
    variational monodromy integral and Liouville determinant formula (`e052`-`e053`),
    exact 2D Schur-Cohn / Jury Floquet stability criterion, and verbatim audit of
    **Erratum 2** (Eq. `(9)` `e050` and `e052` frozen time `t = 0` error). -/
def StatementPoincareMapFloquetStabilityAndEq9Audit : Prop :=
  (∀ (T : ℝ) (A M : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
    0 ≤ T →
    (∀ i j : Fin 2, ContinuousOn (fun t => A t i j) (Set.Icc 0 T)) →
    M 0 = 1 →
    (∀ t : ℝ, t ∈ Set.Icc 0 T →
      ∀ i j : Fin 2, HasDerivAt (fun s => M s i j) ((A t * M t) i j) t) →
    (∀ i j : Fin 2, M T i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j +
      ∫ t in (0 : ℝ)..T, (A t * M t) i j) ∧
    (M T).det = Real.exp (∫ t in (0 : ℝ)..T, (A t).trace)) ∧
  (∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (e1 e2 : Fin 2 → ℝ) (lam1 lam2 v1 v2 : ℝ),
    M.mulVec e1 = lam1 • e1 →
    M.mulVec e2 = lam2 • e2 →
    let eta0 : Fin 2 → ℝ := v1 • e1 + v2 • e2
    (∀ c : ℕ, (M ^ c).mulVec eta0 = (v1 * lam1 ^ c) • e1 + (v2 * lam2 ^ c) • e2) ∧
    (|lam1| < 1 → |lam2| < 1 →
      ∀ i : Fin 2, Filter.Tendsto (fun c : ℕ => (M ^ c).mulVec eta0 i) Filter.atTop (nhds 0))) ∧
  (∀ T D : ℝ,
    (∀ z : ℂ, z ^ 2 - (T : ℂ) * z + (D : ℂ) = 0 → ‖z‖ < 1) ↔
      (|T| < 1 + D ∧ D < 1)) ∧
  (poincareTestFlow 0 = 1 / 2 ∧
   poincareTestFlow (2 * Real.pi) = 1 / 2 ∧
   (∀ t : ℝ, HasDerivAt poincareTestFlow (poincareTestF t (poincareTestFlow t)) t) ∧
   poincareTestFlow 0 + ∫ t in (0 : ℝ)..(2 * Real.pi), poincareTestF t (poincareTestFlow t) =
     poincareTestFlow (2 * Real.pi) ∧
   poincareTestFlow 0 + ∫ t in (0 : ℝ)..(2 * Real.pi), poincareTestF 0 (poincareTestFlow t) =
     poincareTestFlow (2 * Real.pi) + 2 * Real.pi ∧
   poincareTestFlow 0 + ∫ t in (0 : ℝ)..(2 * Real.pi), poincareTestF 0 (poincareTestFlow t) ≠
     poincareTestFlow (2 * Real.pi)) ∧
  (monodromyTestM 0 = 1 ∧
   monodromyTestM (2 * Real.pi) = Real.exp (-(2 * Real.pi)) ∧
   (∀ t : ℝ, HasDerivAt monodromyTestM (monodromyTestA t * monodromyTestM t) t) ∧
   1 + ∫ t in (0 : ℝ)..(2 * Real.pi), monodromyTestA t * monodromyTestM t =
     monodromyTestM (2 * Real.pi) ∧
   1 + ∫ t in (0 : ℝ)..(2 * Real.pi), monodromyTestA 0 * monodromyTestM t =
     3 / 8 + (5 / 8) * Real.exp (-(2 * Real.pi)) ∧
   monodromyTestM (2 * Real.pi) <
     1 + ∫ t in (0 : ℝ)..(2 * Real.pi), monodromyTestA 0 * monodromyTestM t)

/-- Statement 3: Gaussian-mixture mean-field reduction (`e058`-`e066`, Eqs. `(10)-(11)`),
    exact scaled-`erf` derivative, Stein's lemma, and Gaussian gain integral `e064`,
    exact polar projection (`e056`), and verbatim audits of **Erratum 3** (`e070`
    oscillator `p_1` sign flip) and **Erratum 4** (`e073` coupling `p_2, p_3` omitted
    `pi` breaking zero-stimulus cancellation and inverted input signs). -/
def StatementMeanFieldGaussianGainAndPolarSubpopulationsAudit : Prop :=
  (scaledErf 0 = 0 ∧
   (∀ x : ℝ, HasDerivAt scaledErf (Real.exp (-(Real.pi / 4) * x ^ 2)) x) ∧
   (∀ u : ℝ, HasDerivAt errorFunc ((2 / Real.sqrt Real.pi) * Real.exp (-(u ^ 2))) u) ∧
   (∀ Delta : ℝ, 0 ≤ Delta →
     (1 / Real.sqrt (2 * Real.pi)) *
       ∫ z : ℝ, Real.exp (-(Real.pi * Delta / 4) * z ^ 2) * Real.exp (-(z ^ 2) / 2) =
       meanFieldGain Delta ∧
     0 < meanFieldGain Delta ∧ meanFieldGain Delta ≤ 1) ∧
   (∀ Delta1 Delta2 : ℝ, 0 ≤ Delta1 → Delta1 < Delta2 →
     meanFieldGain Delta2 < meanFieldGain Delta1) ∧
   Filter.Tendsto meanFieldGain Filter.atTop (nhds 0) ∧
   (∀ sig : ℝ, 0 < sig →
     (1 / Real.sqrt (2 * Real.pi)) *
       ∫ z : ℝ, z * scaledErf (sig * z) * Real.exp (-(z ^ 2) / 2) =
       sig * meanFieldGain (sig ^ 2))) ∧
  (∀ (N : ℕ) (tau alpha1 alpha2 r phi u : ℝ) (n1 n2 x : Fin N → ℝ),
    0 < tau → 0 < r →
    let k1 := r * Real.cos phi
    let k2 := r * Real.sin phi
    (k1 * (tau * kappaRHS tau n2 alpha2 x k2 u) -
     k2 * (tau * kappaRHS tau n1 alpha1 x k1 u)) / r ^ 2 =
    (1 / r ^ 2) *
      ((1 / (N : ℝ)) *
        dot (fun j => k1 * n2 j - k2 * n1 j) (fun j => Real.tanh (x j)) +
        (k1 * alpha2 - k2 * alpha1) * u)) ∧
  (∀ s11 s12 s21 s22 sI1 sI2 r phi v Delta : ℝ, 0 < r →
    let k1 := r * Real.cos phi
    let k2 := r * Real.sin phi
    let G := meanFieldGain Delta
    let dk1 := -k1 + (k1 * s11 + k2 * s21 + v * sI1) * G
    let dk2 := -k2 + (k1 * s12 + k2 * s22 + v * sI2) * G
    (k1 * dk2 - k2 * dk1) / r ^ 2 =
      polarMeanFieldPop s11 s12 s21 s22 sI1 sI2 r phi v Delta) ∧
  (∀ sDiag s_n1m2 r phi v Delta : ℝ, 0 < r → 0 ≤ Delta →
    polarMeanFieldPop sDiag (-s_n1m2) s_n1m2 sDiag 0 0 r phi v Delta =
      p1PhaseVelExact s_n1m2 Delta ∧
    p1PhaseVelPrintedE070 s_n1m2 Delta = -p1PhaseVelExact s_n1m2 Delta ∧
    (s_n1m2 ≠ 0 → p1PhaseVelPrintedE070 s_n1m2 Delta ≠ p1PhaseVelExact s_n1m2 Delta)) ∧
  (∀ sDiag cRec gamma r phi v Delta : ℝ, 0 < r → 0 ≤ Delta →
    polarMeanFieldPop sDiag cRec cRec sDiag gamma (-gamma) r phi v Delta =
      p2PhaseVelExact gamma cRec r phi v Delta ∧
    polarMeanFieldPop sDiag cRec cRec sDiag (-gamma) gamma r phi v Delta =
      p3PhaseVelExact gamma cRec r phi v Delta ∧
    p2PhaseVelExact gamma cRec r phi v Delta + p3PhaseVelExact gamma cRec r phi v Delta =
      2 * cRec * Real.cos (2 * phi) * meanFieldGain Delta ∧
    p2PhaseVelPrintedE073 gamma cRec r phi v Delta +
      p3PhaseVelPrintedE073 gamma cRec r phi v Delta =
      (2 * Real.sqrt 2 / r * gamma * Real.cos (1 / 2) * Real.sin (phi - 1 / 4) * v +
       2 * cRec * Real.cos (2 * phi)) * meanFieldGain Delta ∧
    (3 / 2 : ℝ) < Real.sin (Real.pi / 2 + 1 / 4) + Real.sin (Real.pi / 2 - 3 / 4) ∧
    (gamma ≠ 0 → v ≠ 0 →
      p2PhaseVelPrintedE073 gamma cRec r (Real.pi / 2) v Delta +
        p3PhaseVelPrintedE073 gamma cRec r (Real.pi / 2) v Delta ≠
      2 * cRec * Real.cos (2 * (Real.pi / 2)) * meanFieldGain Delta) ∧
    ((Real.sqrt 2 / r * gamma * Real.sin (phi + Real.pi / 4) * v +
        cRec * Real.cos (2 * phi)) * meanFieldGain Delta -
      p2PhaseVelExact gamma cRec r phi v Delta =
      (2 * Real.sqrt 2 / r) * gamma * Real.sin (phi + Real.pi / 4) * v * meanFieldGain Delta))

/-- Statement 4: Coupled-oscillator phase locking from Eq. `(3)` and Eq. `(12)` (`e071`):
    exact harmonic-averaging positivity for `1:1` (`c_1 > 0`) and `1:2` (`c_2 > 0`)
    cross-frequency locking, large-amplitude saturation bound `c_1(d_0, q) <= 3 / (d_0 q)^(1/4)`
    (Fig. 3C low-frequency / low-amplitude stability window), bistable second-harmonic Adler
    Arnold tongues, and the exact stimulus-induced bifurcation (`K_1 = 2 K_2`) collapsing
    bistability into unique global in-phase (`pi/4`) or anti-phase (`5 pi/4`) attraction. -/
def StatementCoupledOscillatorBistabilityStimulusBifurcationAndArnoldTongues : Prop :=
  (∀ d0 q : ℝ, 0 < d0 → 0 < q →
    oscFourierSin2 d0 q = 0 ∧
    oscFourierCos 1 d0 0 = 0 ∧
    0 < oscFourierCos 1 d0 q ∧
    oscFourierCos 1 d0 q ≤ 3 / Real.sqrt (Real.sqrt (d0 * q)) ∧
    0 < oscFourierCos 2 d0 q ∧
    0 < oscStimWeight d0 q ∧
    ∀ delta : ℝ,
      (1 / (2 * Real.pi)) *
        ∫ th in (0 : ℝ)..(2 * Real.pi),
          Real.cos (2 * (th + delta)) * oscGain d0 q th =
        oscFourierCos 1 d0 q * Real.cos (2 * delta) ∧
      (1 / (2 * Real.pi)) *
        ∫ th in (0 : ℝ)..(2 * Real.pi),
          Real.cos (2 * (2 * th + delta)) * oscGain d0 q th =
        oscFourierCos 2 d0 q * Real.cos (2 * delta) ∧
      (1 / (2 * Real.pi)) *
        ∫ th in (0 : ℝ)..(2 * Real.pi),
          Real.sin (th + delta + Real.pi / 4) * Real.sin th * oscGain d0 q th =
        oscStimWeight d0 q * Real.cos (delta + Real.pi / 4)) ∧
  (∀ dOmega K2 : ℝ, 0 < K2 →
    (|dOmega| < K2 →
      ∃ d1 d2 u1 u2 : ℝ,
        0 < d1 ∧ d1 < Real.pi / 2 ∧ d2 = d1 + Real.pi ∧
        u2 = u1 + Real.pi ∧
        adlerHarmonic 2 dOmega K2 d1 = 0 ∧
        adlerHarmonic 2 dOmega K2 d2 = 0 ∧
        adlerHarmonic 2 dOmega K2 u1 = 0 ∧
        adlerHarmonic 2 dOmega K2 u2 = 0 ∧
        HasDerivAt (adlerHarmonic 2 dOmega K2) (-2 * Real.sqrt (K2 ^ 2 - dOmega ^ 2)) d1 ∧
        HasDerivAt (adlerHarmonic 2 dOmega K2) (-2 * Real.sqrt (K2 ^ 2 - dOmega ^ 2)) d2 ∧
        HasDerivAt (adlerHarmonic 2 dOmega K2) (2 * Real.sqrt (K2 ^ 2 - dOmega ^ 2)) u1 ∧
        HasDerivAt (adlerHarmonic 2 dOmega K2) (2 * Real.sqrt (K2 ^ 2 - dOmega ^ 2)) u2) ∧
    (K2 < |dOmega| → ∀ delta : ℝ, adlerHarmonic 2 dOmega K2 delta ≠ 0)) ∧
  (∀ K2 K1 sigma u : ℝ,
    stimCoupling K2 K1 sigma (u - Real.pi / 4) =
      Real.cos u * (2 * K2 * Real.sin u + sigma * K1)) ∧
  (∀ K2 K1 : ℝ, 0 < K2 → 0 ≤ K1 →
    (∀ sigma : ℝ,
      stimCoupling K2 K1 sigma (Real.pi / 4) = 0 ∧
      stimCoupling K2 K1 sigma (5 * Real.pi / 4) = 0 ∧
      HasDerivAt (stimCoupling K2 K1 sigma) (-(2 * K2 + sigma * K1)) (Real.pi / 4) ∧
      HasDerivAt (stimCoupling K2 K1 sigma) (-(2 * K2 - sigma * K1)) (5 * Real.pi / 4)) ∧
    (K1 < 2 * K2 →
      -(2 * K2 + K1) < 0 ∧ -(2 * K2 - K1) < 0 ∧
      ∃ u1 u2 : ℝ, -Real.pi ≤ u1 ∧ u1 < -Real.pi / 2 ∧ -Real.pi / 2 < u2 ∧ u2 ≤ 0 ∧
        stimCoupling K2 K1 1 (u1 - Real.pi / 4) = 0 ∧
        stimCoupling K2 K1 1 (u2 - Real.pi / 4) = 0) ∧
    (2 * K2 < K1 →
      -(2 * K2 + K1) < 0 ∧ 0 < -(2 * K2 - K1) ∧
      (∀ delta : ℝ, -3 * Real.pi / 4 < delta → delta < Real.pi / 4 →
        0 < stimCoupling K2 K1 1 delta) ∧
      (∀ delta : ℝ, Real.pi / 4 < delta → delta < 5 * Real.pi / 4 →
        stimCoupling K2 K1 1 delta < 0) ∧
      (∀ delta : ℝ, Real.pi / 4 < delta → delta < 5 * Real.pi / 4 →
        0 < stimCoupling K2 K1 (-1) delta) ∧
      (∀ delta : ℝ, 5 * Real.pi / 4 < delta → delta < 9 * Real.pi / 4 →
        stimCoupling K2 K1 (-1) delta < 0)))

/-- Statement 5: Multi-item `M`-harmonic phase-coding capacity (S8 Fig: exact `M` stable +
    `M` unstable alternating phase-locked equilibria spaced by `2 pi / M`, plus S8D
    orthogonal-phase saturation cancellation of `2 phi` and positivity of `4 phi`),
    continuous hippocampal phase precession (S9 Fig `e081`), and verbatim audit of
    **Erratum 5** (`e080` index swap on `p_2` producing counter-rotating `-sin(theta + phi)`
    instead of `+cos(theta - phi)`). -/
def StatementMultiItemPhaseCapacityAndPhasePrecessionS9Audit : Prop :=
  (∀ (M : ℕ) (dOmega KM : ℝ), 0 < M → 0 < KM → |dOmega| < KM →
    let alpha := Real.arccos (-dOmega / KM)
    let st : Fin M → ℝ := fun j => (alpha + 2 * Real.pi * (j : ℝ)) / (M : ℝ)
    let un : Fin M → ℝ := fun j => (2 * Real.pi - alpha + 2 * Real.pi * (j : ℝ)) / (M : ℝ)
    (∀ j : Fin M,
      0 < st j ∧ st j < un j ∧ un j < 2 * Real.pi ∧
      adlerHarmonic M dOmega KM (st j) = 0 ∧
      adlerHarmonic M dOmega KM (un j) = 0 ∧
      HasDerivAt (adlerHarmonic M dOmega KM)
        (-(M : ℝ) * Real.sqrt (KM ^ 2 - dOmega ^ 2)) (st j) ∧
      HasDerivAt (adlerHarmonic M dOmega KM)
        ((M : ℝ) * Real.sqrt (KM ^ 2 - dOmega ^ 2)) (un j)) ∧
    Function.Injective st ∧ Function.Injective un ∧
    (∀ delta : ℝ, 0 ≤ delta → delta < 2 * Real.pi →
      adlerHarmonic M dOmega KM delta = 0 →
      ∃ j : Fin M, delta = st j ∨ delta = un j)) ∧
  (∀ d0 q : ℝ, 0 < d0 → 0 < q →
    (∀ phi : ℝ, orthSatSum d0 q (phi + Real.pi / 2) = orthSatSum d0 q phi) ∧
    (∫ phi in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * phi) * orthSatSum d0 q phi = 0) ∧
    (∫ phi in (0 : ℝ)..(2 * Real.pi), Real.cos (4 * phi) * orthSatSum d0 q phi =
      4 * Real.pi * oscFourierCos 2 d0 q) ∧
    0 < ∫ phi in (0 : ℝ)..(2 * Real.pi), Real.cos (4 * phi) * orthSatSum d0 q phi) ∧
  (∀ a b c : ℝ, 0 < a → 0 < b → 0 < c →
    (∀ s th delta : ℝ,
      let R := Real.sqrt (precessionA1 a b c s ^ 2 + precessionA2 a b c s ^ 2)
      let dStar := precessionLockedPhase b c s
      0 < R ∧ 0 < dStar ∧ dStar < Real.pi / 2 ∧
      precessionCouplingE081 a b c s th (th + delta) = -R * Real.sin (delta - dStar) ∧
      precessionCouplingE081 a b c s th (th + dStar) = 0 ∧
      precessionCouplingE081 a b c s th (th + (dStar + Real.pi)) = 0 ∧
      HasDerivAt (fun d => precessionCouplingE081 a b c s th (th + d)) (-R) dStar ∧
      HasDerivAt (fun d => precessionCouplingE081 a b c s th (th + d)) R (dStar + Real.pi)) ∧
    precessionLockedPhase b c (1 / 2) = Real.pi / 4 ∧
    (∀ s1 s2 : ℝ, 0 ≤ s1 → s1 < s2 → s2 ≤ 1 →
      precessionLockedPhase b c s1 < precessionLockedPhase b c s2) ∧
    precessionLockedPhase b c 1 - precessionLockedPhase b c 0 =
      Real.pi / 2 - 2 * Real.arctan (Real.sqrt (b / (b + c)))) ∧
  (∀ gamma r th phi : ℝ, 0 < r →
    polarTwoOscInput 0 gamma gamma 0 r th phi = (gamma / r) * Real.sin (th - phi) ∧
    polarTwoOscInput 0 (-gamma) gamma 0 r th phi = -(gamma / r) * Real.sin (th + phi) ∧
    polarTwoOscInput (-gamma) 0 0 gamma r th phi = (gamma / r) * Real.cos (th - phi) ∧
    (gamma ≠ 0 →
      polarTwoOscInput 0 (-gamma) gamma 0 r 0 0 = 0 ∧
      polarTwoOscInput (-gamma) 0 0 gamma r 0 0 = gamma / r ∧
      polarTwoOscInput 0 (-gamma) gamma 0 r (Real.pi / 4) (Real.pi / 4) = -(gamma / r) ∧
      polarTwoOscInput (-gamma) 0 0 gamma r (Real.pi / 4) (Real.pi / 4) = gamma / r))

/-- Explicit positive biological parameter witness confirming non-vacuity of the model. -/
theorem nonvacuous :
    ∃ (tau omega r d0 q K2 K1 a b c : ℝ),
      0 < tau ∧ 0 < omega ∧ 0 < r ∧ 0 < d0 ∧ 0 < q ∧
      0 < K2 ∧ 2 * K2 < K1 ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      meanFieldGain 0 = 1 ∧
      precessionLockedPhase b c (1 / 2) = Real.pi / 4 ∧
      stimCoupling K2 K1 1 (Real.pi / 4) = 0 ∧
      polarTwoOscInput 0 (-1) 1 0 r 0 0 = 0 ∧
      polarTwoOscInput (-1) 0 0 1 r 0 0 = 1 / r := by
  refine ⟨20, 2 * Real.pi * (8 / 1000), 1, 2, 3, 1 / 2, 3 / 2, 1, 1, 10,
    by norm_num, by positivity, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold meanFieldGain; norm_num
  · unfold precessionLockedPhase
    have hpi : Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 := by ring
    rw [hpi, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hdiv : (1 + 10 * (Real.sqrt 2 / 2) ^ 2) / (1 + 10 * (Real.sqrt 2 / 2) ^ 2) = 1 := by
      have hpos : (0 : ℝ) < 1 + 10 * (Real.sqrt 2 / 2) ^ 2 := by positivity
      exact div_self (ne_of_gt hpos)
    rw [hdiv, Real.sqrt_one, Real.arctan_one]
  · unfold stimCoupling
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
        show Real.pi / 4 + Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring
  · unfold polarTwoOscInput; simp
  · unfold polarTwoOscInput; simp

end BioProblems.WorkingMemoryRNNLimitCycles
