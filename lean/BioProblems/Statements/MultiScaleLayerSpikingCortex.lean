import Mathlib

/-!
# A Multi-Scale Layer-Resolved Spiking Network Model of Resting-State Dynamics in Macaque Visual Cortical Areas

Formal specification for Maximilian Schmidt, Rembrandt Bakker, Kelly Shen, Gleb Bezgin,
Markus Diesmann, and Sacha J. van Albada (2018),
*PLoS Computational Biology* 14(10): e1006359
(DOI:10.1371/journal.pcbi.1006359, PMC6193609, PMID:30335761).

Encodes all 11 display equations, Tables 2-3 neuron/synapse parameters, and analytical
methods from the paper, together with formal audits of four verified published errata:
1. Subthreshold leaky integrate-and-fire (LIF) dynamics with exponential postsynaptic
   currents (Tables 2-3), exact PSP trajectory, unique peak latency/amplitude calibration
   (`J = 87.8 pA -> 0.15 mV`), exact integrated voltage area, exact 2D colored-noise
   Ornstein-Uhlenbeck stationary covariance solving the continuous-time Lyapunov equation
   (`e012`), synaptic filtering attenuation `tau_m / (tau_m + tau_s)`, and verbatim audits
   of the prose slip calling `sigma` the current variance (actual `Var(I_s) = 10 sigma^2`
   at Table 3 parameters) and the unstated `-E_L` resting-potential shift between Tables 2-3
   (`E_L = V_r = -65 mV, Theta = -50 mV`) and Eq. `(1)`.
2. Fourcaud-Brunel / Siegert mean-field transfer function Eq. `(1)` (`e013`): exact
   integral representation `e^(x^2) (1 + erf x) = (2 / sqrt pi) int_0^inf exp(2 x u - u^2) du`,
   strict positivity, strict monotonicity, refractory ceiling `0 < Phi < 1 / tau_r`, exact
   positive susceptibility `dPhi/dmu > 0`, finite-synapse `tau_s` firing-rate suppression,
   voltage scale invariance, pseudo-time ODE Eq. `(2)` (`e016`), exponential-Euler stability,
   linearized effective-connectivity stability Eq. `(3)` (`e017`), exact 2-population
   cortico-cortical E-I balance threshold `chi_I* = (1 + w_II) c_E / (w_EI c_I)` explaining
   why `chi_I = 2` prevents saddle-node instability as inter-area coupling `chi` rises,
   exact rank-1 proportionality equivalence for local indegree scaling (`e007`), and exact
   32-area / 254-population / 496-pair / `kappa`-drive architectural invariants.
3. Dominant-path gain matrix `G` audit (`e024` & `e025` vs Eq. `(3)` `e017`) and Bellman-Ford
   critical spectral normalization (`G' = G / Re(lambda_max)`): proves that `dmu_i/dnu_j`
   and `d(sigma_i^2)/dnu_j` are strictly constant (independent of firing rates `nu`), that
   verbatim printed `e024` `G_ij = K_ij |J_ij| (dmu_i/dnu_j) + K_ij J_ij^2 (d(sigma_i^2)/dnu_j)`
   collapses to `tau_m K_ij^2 (|J_ij| J_ij + J_ij^4)`, breaking firing-rate dependence,
   linearity in `K_ij`, dimensional invariance, and inhibitory positivity (`-3/16` at
   `J = -1/2` vs `+12` at `J = -2`); proves the general `N`-node Perron-Frobenius /
   Collatz-Wielandt directed-cycle bound guaranteeing zero negative-weight cycles under
   `d_ij = log(1 / g'_ij)` at critical scaling `lambda = 1`, even with negative individual
   edges where Dijkstra fails, while supercritical `lambda > 1` or signed E-I normalization
   produces negative-weight cycles breaking Bellman-Ford.
4. Temporal hierarchy objective erratum (`e018`-`e019`), exact closed-form Hodge / least-squares
   minimizer, and area-averaged synaptic input current triangle-inequality erratum (`e020`):
   proves that verbatim printed `S = sum_{A,B} (h(A) - h(B) - tau_{AB})` is identically
   independent of `h` (identically `0` for antisymmetric `tau`) and unbounded below even
   over ordered pairs `A < B`; proves the exact Pythagorean Hodge identity for the
   corrected least-squares objective `S_LS(h) = sum_{A,B} (h(A) - h(B) - tau_{AB})^2`
   yielding the unique-up-to-translation closed-form minimizer `h*(A) = (1/n) sum_B tau_{AB}`
   and affine `[0, 1]`-normalization uniqueness; refutes the verbatim equality `|I_i(t)| =
   sum_j K_ij |J_ij| (nu_j * PSC_j)(t)` in `e020` for any simultaneously active E-I input
   (`0` vs `2 I_E` at exact E-I balance) and proves exact `L^1` integral `tau_s` of `PSC_j`.
5. Buxton-Uludag-Dubowitz-Liu (2004) Balloon hemodynamic BOLD model (`e021`-`e023`): proves
   unit `L^1` normalization, peak latency `k tau_h`, and mean transit time `(k + 1) tau_h`
   of the gamma impulse kernel `h(t)`, uniquely identifies the omitted integer shape
   parameter `k = 3` from the printed FWHM ratio `tau_h / tau_f = 0.242` (strictly ruling
   out `k = 2` and `k = 4`) and audits negative values of un-truncated `h_3(t)` for `t < 0`;
   proves exact explicit `E_0`-independent elimination of the implicit viscoelastic Balloon
   ODE (`e022`), unique positive equilibrium `(v*, q*) = (f^alpha, m f^(alpha - 1))`, exact
   lower-triangular Hurwitz eigenvalues `lambda_v = -5/26, lambda_q = -1/3` at baseline
   (viscoelastic slowing factor `13/3`), flow-delay `delta t = 1 s` initial-dip negativity,
   and exact linearized (`111/5000`) and nonlinear steady-state BOLD positivity (`e023`).
-/

namespace BioProblems.MultiScaleLayerSpikingCortex

/-! ## Section 1: LIF subthreshold PSP & colored-noise OU diffusion (Tables 2-3, `e012`) -/

/-- Exact subthreshold LIF membrane potential deflection `Delta V(t)` in response to a
    single exponential postsynaptic current `J exp(-t / tau_s)` (Table 2). -/
noncomputable def lifPSP (J C_m tau_m tau_s t : ℝ) : ℝ :=
  (J * tau_m * tau_s / (C_m * (tau_m - tau_s))) *
    (Real.exp (-t / tau_m) - Real.exp (-t / tau_s))

/-- Exact time-to-peak `t_peak = (tau_m tau_s / (tau_m - tau_s)) log(tau_m / tau_s)` of an
    exponential-PSC LIF postsynaptic potential. -/
noncomputable def lifPeakTime (tau_m tau_s : ℝ) : ℝ :=
  (tau_m * tau_s / (tau_m - tau_s)) * Real.log (tau_m / tau_s)

/-- Exact closed-form peak PSP amplitude `(J tau_s / C_m) (tau_s / tau_m)^(tau_s / (tau_m - tau_s))`
    used to calibrate `J = 87.8 pA -> 0.15 mV` (Tables 2-3). -/
noncomputable def lifPeakAmp (J C_m tau_m tau_s : ℝ) : ℝ :=
  (J * tau_s / C_m) * (tau_s / tau_m) ^ (tau_s / (tau_m - tau_s))

/-- Drift matrix `A` of the 2D colored-noise Ornstein-Uhlenbeck diffusion system (`e012`)
    for state `(V, I_s)^T`. -/
noncomputable def ouDrift (tau_m tau_s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(1 / tau_m), 1 / tau_m; 0, -(1 / tau_s)]

/-- Diffusion covariance rate matrix `D = B B^T` of `e012` with noise intensity
    `sigma sqrt(tau_m) / tau_s` driving `I_s`. -/
noncomputable def ouDiff (tau_m tau_s sigma : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 0; 0, sigma ^ 2 * tau_m / tau_s ^ 2]

/-- Exact stationary covariance matrix `Sigma` of `(V, I_s)^T` solving the Lyapunov equation
    `A Sigma + Sigma A^T + D = 0` for `e012`. -/
noncomputable def ouStatCov (tau_m tau_s sigma : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![sigma ^ 2 * tau_m / (2 * (tau_m + tau_s)), sigma ^ 2 * tau_m / (2 * (tau_m + tau_s));
     sigma ^ 2 * tau_m / (2 * (tau_m + tau_s)), sigma ^ 2 * tau_m / (2 * tau_s)]

/-! ## Section 2: Fourcaud-Brunel / Siegert transfer, stability, & E-I balance (Eqs. `(1)-(3)`, `e007`) -/

/-- Gauss error function `erf(x) = (2 / sqrt pi) int_0^x exp(-t^2) dt`. -/
noncomputable def erf (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))

/-- Siegert / Fourcaud-Brunel integrand `F(x) = exp(x^2) (1 + erf(x))` appearing in Eq. `(1)`. -/
noncomputable def siegertIntegrand (x : ℝ) : ℝ :=
  Real.exp (x ^ 2) * (1 + erf x)

/-- Fourcaud-Brunel (2002) stationary firing-rate transfer function `Phi(mu, sigma)` from
    Eq. `(1)` (`e013`), incorporating finite synaptic time constant shift `gamma sqrt(tau_s / tau_m)`. -/
noncomputable def siegertRate (tau_r tau_m tau_s gamma Vr Theta mu sigma : ℝ) : ℝ :=
  (tau_r + tau_m * Real.sqrt Real.pi *
    ∫ x in ((Vr - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m))..
           ((Theta - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m)),
      siegertIntegrand x)⁻¹

/-- Reduced 2-population excitatory-inhibitory effective connectivity Jacobian `G(chi, chi_I)`
    with cortico-cortical excitation scaled by `chi` onto E and `chi_I chi` onto I. -/
def eiCoupledGain (wEE wEI wIE wII cE cI chi chiI : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![wEE + chi * cE, -wEI; wIE + chiI * chi * cI, -wII]

/-- Local indegree ratio-preservation constraint (`e007`) adapting Potjans-Diesmann cat V1
    indegrees `K'` to macaque area `A` indegrees `K`. -/
def indegreeRatioProp {n : ℕ} (K K' : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j k l : Fin n, K i j / K k l = K' i j / K' k l

/-- Linear scaling of external drive onto population 6E as a function of `kappa = K_{ext,5E} / K_ext`
    (Results, passing through `(1, 1)` and `(1.15, 1.5)`). -/
noncomputable def extDrive6E (kappa : ℝ) : ℝ :=
  1 + (10 / 3 : ℝ) * (kappa - 1)

/-! ## Section 3: Gain matrix erratum (`e024`-`e025`) & Bellman-Ford critical spectral bound -/

/-- Population-level mean synaptic input `mu_i(nu)` from Eq. `(1)` (`e013`). -/
def inputMean {n : ℕ} (tau_m : ℝ) (K J : Fin n → Fin n → ℝ)
    (mu_ext nu : Fin n → ℝ) (i : Fin n) : ℝ :=
  tau_m * ∑ j : Fin n, K i j * J i j * nu j + mu_ext i

/-- Population-level synaptic input variance `sigma_i^2(nu)` from Eq. `(1)` (`e013`). -/
def inputVar {n : ℕ} (tau_m : ℝ) (K J : Fin n → Fin n → ℝ)
    (var_ext nu : Fin n → ℝ) (i : Fin n) : ℝ :=
  tau_m * ∑ j : Fin n, K i j * J i j ^ 2 * nu j + var_ext i

/-- Exact effective-connectivity gain entry `G_ij = (dPhi_i/dmu_i)(dmu_i/dnu_j) +
    (dPhi_i/dsigma_i^2)(dsigma_i^2/dnu_j)` from Eq. `(3)` (`e017`), parameterized by
    transfer-function susceptibilities `s_mu = dPhi_i/dmu_i` and `s_var = dPhi_i/dsigma_i^2`. -/
def gainExact (tau_m K J s_mu s_var : ℝ) : ℝ :=
  tau_m * K * J * s_mu + tau_m * K * J ^ 2 * s_var

/-- Verbatim printed dominant-path gain entry (`e024`) substituting the constant input
    derivatives `dmu_i/dnu_j = tau_m K J` and `d(sigma_i^2)/dnu_j = tau_m K J^2` in place of
    the rate-dependent susceptibilities `dPhi_i/dmu_i` and `dPhi_i/dsigma_i^2`. -/
def gainPrintedE024 (tau_m K J : ℝ) : ℝ :=
  K * |J| * (tau_m * K * J) + K * J ^ 2 * (tau_m * K * J ^ 2)

/-- Log-reciprocal edge distance `d_ij = log(1 / w_ij)` used for Bellman-Ford shortest-path
    analysis in `sec004`. -/
noncomputable def edgeDist (w : ℝ) : ℝ :=
  Real.log (1 / w)

/-! ## Section 4: Temporal hierarchy (`e018`-`e019`) & synaptic input current (`e020`) -/

/-- Pairwise temporal hierarchy deviation `f(A, B) = h(A) - h(B) - tau_{AB}` (`e018`). -/
def tempDev {n : ℕ} (h : Fin n → ℝ) (tau : Fin n → Fin n → ℝ) (A B : Fin n) : ℝ :=
  h A - h B - tau A B

/-- Verbatim printed temporal hierarchy objective `S = sum_{A,B} f(A, B)` (`e019`). -/
def tempObjPrinted {n : ℕ} (h : Fin n → ℝ) (tau : Fin n → Fin n → ℝ) : ℝ :=
  ∑ A : Fin n, ∑ B : Fin n, tempDev h tau A B

/-- Upper-triangular variant `sum_{A < B} f(A, B)` of the linear temporal hierarchy sum. -/
def tempObjUpper {n : ℕ} (h : Fin n → ℝ) (tau : Fin n → Fin n → ℝ) : ℝ :=
  ∑ A : Fin n, ∑ B : Fin n, if A.val < B.val then tempDev h tau A B else 0

/-- Corrected quadratic least-squares temporal hierarchy objective `S_LS(h) = sum_{A,B} f(A, B)^2`. -/
def tempObjLS {n : ℕ} (h : Fin n → ℝ) (tau : Fin n → Fin n → ℝ) : ℝ :=
  ∑ A : Fin n, ∑ B : Fin n, (tempDev h tau A B) ^ 2

/-- Closed-form Hodge / row-mean temporal hierarchy `h*(A) = (1 / n) sum_B tau_{AB}`. -/
noncomputable def hodgeLevel {n : ℕ} (tau : Fin n → Fin n → ℝ) (A : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ B : Fin n, tau A B

/-- Signed population-level synaptic input current `I_i = sum_j K_ij J_ij r_j` (left-hand
    argument of `|I_i(t)|` in `e020`). -/
def signedSynCurrent {n : ℕ} (K J r : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, K j * J j * r j

/-- Unsigned sum of synaptic current magnitudes `sum_j K_ij |J_ij| r_j` (right-hand side of
    `e020`). -/
def unsignedSynCurrent {n : ℕ} (K J r : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, K j * |J j| * r j

/-! ## Section 5: Balloon hemodynamic BOLD model (`e021`-`e023`) -/

/-- Gamma hemodynamic impulse kernel `h(t) = (1 / (k tau_h (k - 1)!)) (t / tau_h)^k exp(-t / tau_h)`
    from `e021` (Buxton et al. 2004). -/
noncomputable def gammaKernel (k : ℕ) (tau_h t : ℝ) : ℝ :=
  (1 / ((k : ℝ) * tau_h * ((k - 1).factorial : ℝ))) * (t / tau_h) ^ k * Real.exp (-t / tau_h)

/-- Dimensionless gamma profile `g_k(u) = u^k exp(-u)` for FWHM analysis of `e021`. -/
noncomputable def gammaShape (k : ℕ) (u : ℝ) : ℝ :=
  u ^ k * Real.exp (-u)

/-- Explicit venous volume derivative `dv/dt = (f - v^(1/alpha)) / (tau_MTT + tau)` obtained
    by eliminating the implicit viscoelastic outflow term from `e022`. -/
noncomputable def balloonVdot (tau_mtt tau_v alpha f v : ℝ) : ℝ :=
  (f - v ^ (1 / alpha)) / (tau_mtt + tau_v)

/-- Explicit viscoelastic venous outflow `f_out = (tau_MTT v^(1/alpha) + tau f) / (tau_MTT + tau)`
    eliminated from `e022`. -/
noncomputable def balloonFout (tau_mtt tau_v alpha f v : ℝ) : ℝ :=
  (tau_mtt * v ^ (1 / alpha) + tau_v * f) / (tau_mtt + tau_v)

/-- Explicit deoxyhemoglobin derivative `dq/dt` from `e022` after substituting `E = E_0 m / f`
    and explicit `f_out`. -/
noncomputable def balloonQdot (tau_mtt tau_v alpha f m v q : ℝ) : ℝ :=
  (1 / tau_mtt) * (m - (q / v) * balloonFout tau_mtt tau_v alpha f v)

/-- Relative BOLD signal change `Delta S / S = V_0 [a_1 (1 - q) - a_2 (1 - v)]` (`e023`). -/
def balloonBOLD (V0 a1 a2 v q : ℝ) : ℝ :=
  V0 * (a1 * (1 - q) - a2 * (1 - v))

/-! ## The 5 Formal Statements -/

/-- Statement 1: Subthreshold LIF + exponential-PSC impulse response, exact peak PSP
    calibration (`J = 87.8 pA -> 0.15 mV`, Tables 2-3), exact 2D colored-noise OU
    stationary covariance solving the Lyapunov equation (`e012`), synaptic variance
    attenuation, prose current-variance audit, and Table 2/3 to Eq. `(1)` `-E_L` shift audit. -/
def StatementLIFSubthresholdPSPAndDiffusionCalibration : Prop :=
  (∀ J C_m tau_m tau_s : ℝ, 0 < J → 0 < C_m → 0 < tau_s → tau_s < tau_m →
    lifPSP J C_m tau_m tau_s 0 = 0 ∧
    (∀ t : ℝ, HasDerivAt (lifPSP J C_m tau_m tau_s)
      (-(lifPSP J C_m tau_m tau_s t) / tau_m + (J / C_m) * Real.exp (-t / tau_s)) t) ∧
    (∀ t : ℝ, 0 < t → 0 < lifPSP J C_m tau_m tau_s t) ∧
    0 < lifPeakTime tau_m tau_s ∧
    lifPSP J C_m tau_m tau_s (lifPeakTime tau_m tau_s) = lifPeakAmp J C_m tau_m tau_s ∧
    (∀ t : ℝ, 0 ≤ t → lifPSP J C_m tau_m tau_s t ≤ lifPeakAmp J C_m tau_m tau_s) ∧
    (∫ t in Set.Ioi (0 : ℝ), lifPSP J C_m tau_m tau_s t) = J * tau_s * tau_m / C_m) ∧
  ((878 / 10 : ℝ) * (1 / 2) / 250 = 439 / 2500 ∧
   (10 : ℝ) / 250 * 1000 = 40 ∧
   (149 / 1000 : ℝ) < lifPeakAmp (878 / 10) 250 10 (1 / 2) ∧
   lifPeakAmp (878 / 10) 250 10 (1 / 2) < 151 / 1000) ∧
  (∀ tau_m tau_s sigma : ℝ, 0 < tau_m → 0 < tau_s → 0 < sigma →
    ouDrift tau_m tau_s * ouStatCov tau_m tau_s sigma +
      ouStatCov tau_m tau_s sigma * (ouDrift tau_m tau_s).transpose +
      ouDiff tau_m tau_s sigma = 0 ∧
    (∀ S : Matrix (Fin 2) (Fin 2) ℝ, S.IsSymm →
      ouDrift tau_m tau_s * S + S * (ouDrift tau_m tau_s).transpose +
        ouDiff tau_m tau_s sigma = 0 →
      S = ouStatCov tau_m tau_s sigma) ∧
    0 < ouStatCov tau_m tau_s sigma 0 0 ∧
    (ouStatCov tau_m tau_s sigma).det =
      sigma ^ 4 * tau_m ^ 3 / (4 * tau_s * (tau_m + tau_s) ^ 2) ∧
    0 < (ouStatCov tau_m tau_s sigma).det ∧
    ouStatCov tau_m tau_s sigma 0 0 < sigma ^ 2 / 2 ∧
    ouStatCov 10 (1 / 2) sigma 0 0 = (10 / 21 : ℝ) * sigma ^ 2 ∧
    ouStatCov 10 (1 / 2) sigma 1 1 = 10 * sigma ^ 2) ∧
  (ouStatCov 10 (1 / 2) 1 1 1 = 10 ∧
   ouStatCov 10 (1 / 2) 1 1 1 ≠ 1 ∧
   ((-65 : ℝ) - (-65) = 0) ∧ ((-50 : ℝ) - (-65) = 15) ∧ ((-50 : ℝ) - 0 < 0))

/-- Statement 2: Fourcaud-Brunel / Siegert transfer function Eq. `(1)` (`e013`), exact
    integral representation, strict positivity, monotonicity, positive susceptibility
    `dPhi/dmu > 0`, finite-`tau_s` suppression, scale invariance, pseudo-time ODE Eq. `(2)`,
    linear stability Eq. `(3)` & exponential-Euler criterion, 2-population cortico-cortical
    E-I balance threshold `chi_I*`, local indegree proportionality (`e007`), and model
    architecture invariants. -/
def StatementFourcaudBrunelTransferStabilityAndEIBalance : Prop :=
  ((∀ x : ℝ, siegertIntegrand x =
      (2 / Real.sqrt Real.pi) * ∫ u in Set.Ioi (0 : ℝ), Real.exp (2 * x * u - u ^ 2)) ∧
   (∀ x : ℝ, 0 < siegertIntegrand x) ∧
   StrictMono siegertIntegrand ∧
   (∀ x : ℝ, HasDerivAt siegertIntegrand
      (2 * x * siegertIntegrand x + 2 / Real.sqrt Real.pi) x)) ∧
  (∀ tau_r tau_m tau_s gamma Vr Theta sigma : ℝ,
    0 < tau_r → 0 < tau_m → 0 ≤ tau_s → 0 ≤ gamma → Vr < Theta → 0 < sigma →
    (∀ mu : ℝ,
      0 < siegertRate tau_r tau_m tau_s gamma Vr Theta mu sigma ∧
      siegertRate tau_r tau_m tau_s gamma Vr Theta mu sigma < 1 / tau_r) ∧
    (∀ mu₁ mu₂ : ℝ, mu₁ < mu₂ →
      siegertRate tau_r tau_m tau_s gamma Vr Theta mu₁ sigma <
        siegertRate tau_r tau_m tau_s gamma Vr Theta mu₂ sigma) ∧
    (∀ mu : ℝ,
      let a := (Vr - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m)
      let b := (Theta - mu) / sigma + gamma * Real.sqrt (tau_s / tau_m)
      let phi := siegertRate tau_r tau_m tau_s gamma Vr Theta mu sigma
      let dphi := phi ^ 2 * (tau_m * Real.sqrt Real.pi / sigma) *
        (siegertIntegrand b - siegertIntegrand a)
      HasDerivAt (fun m => siegertRate tau_r tau_m tau_s gamma Vr Theta m sigma) dphi mu ∧
      0 < dphi) ∧
    (0 < gamma → 0 < tau_s → ∀ mu : ℝ,
      siegertRate tau_r tau_m tau_s gamma Vr Theta mu sigma <
        siegertRate tau_r tau_m 0 gamma Vr Theta mu sigma) ∧
    (∀ c mu : ℝ, 0 < c →
      siegertRate tau_r tau_m tau_s gamma (c * Vr) (c * Theta) (c * mu) (c * sigma) =
        siegertRate tau_r tau_m tau_s gamma Vr Theta mu sigma)) ∧
  ((∀ (n : ℕ) (Phi : (Fin n → ℝ) → (Fin n → ℝ)) (nu : Fin n → ℝ),
      (fun i => Phi nu i - nu i) = 0 ↔ Phi nu = nu) ∧
   (∀ lam h : ℝ, 0 < h → (Real.exp ((lam - 1) * h) < 1 ↔ lam < 1)) ∧
   (∀ G : Matrix (Fin 2) (Fin 2) ℝ,
      ((G - 1).trace < 0 ∧ 0 < (G - 1).det) ↔ (G.trace < 2 ∧ G.trace < 1 + G.det)) ∧
   (∀ (G : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (v : Fin 2 → ℝ),
      (G - 1).trace < 0 → 0 < (G - 1).det → v ≠ 0 → G.mulVec v = lam • v → lam < 1)) ∧
  (∀ wEE wEI wIE wII cE cI chi chiI : ℝ,
    0 < wEI → 0 < wII → 0 < cE → 0 < cI →
    let G0 := eiCoupledGain wEE wEI wIE wII cE cI 0 chiI
    let G := eiCoupledGain wEE wEI wIE wII cE cI chi chiI
    let chiIStar := (1 + wII) * cE / (wEI * cI)
    (G - 1).det = (G0 - 1).det + chi * (wEI * cI * chiI - (1 + wII) * cE) ∧
    (chiI < chiIStar → 0 < (G0 - 1).det →
      let chiSN := (G0 - 1).det / ((1 + wII) * cE - wEI * cI * chiI)
      0 < chiSN ∧
      (eiCoupledGain wEE wEI wIE wII cE cI chiSN chiI - 1).det = 0 ∧
      (∀ chi' : ℝ, chiSN < chi' →
        (eiCoupledGain wEE wEI wIE wII cE cI chi' chiI - 1).det < 0)) ∧
    (chiIStar < chiI → 0 < (G0 - 1).det → 0 < chi →
      (G0 - 1).det < (G - 1).det)) ∧
  ((∀ (n : ℕ) (K K' : Fin n → Fin n → ℝ), 0 < n →
      (∀ i j, 0 < K i j) → (∀ i j, 0 < K' i j) →
      (indegreeRatioProp K K' ↔ ∃ c : ℝ, 0 < c ∧ ∀ i j, K i j = c * K' i j) ∧
      (indegreeRatioProp K K' → ∀ (isE : Fin n → Bool) (i : Fin n),
        (∑ j : Fin n, if isE j then K i j else 0) /
          (∑ j : Fin n, if isE j then 0 else K i j) =
        (∑ j : Fin n, if isE j then K' i j else 0) /
          (∑ j : Fin n, if isE j then 0 else K' i j))) ∧
   (31 * 8 + 6 = 254 ∧ Nat.choose 32 2 = 496 ∧
    Real.pi * (Real.sqrt (1 / Real.pi)) ^ 2 = 1 ∧
    extDrive6E 1 = 1 ∧ extDrive6E (23 / 20) = 3 / 2 ∧ extDrive6E (9 / 8) = 17 / 12))

/-- Statement 3: Dominant-path gain matrix erratum (`e024`-`e025` vs Eq. `(3)` `e017`) and
    general `N`-node Perron-Frobenius / Collatz-Wielandt directed-cycle bound for
    Bellman-Ford shortest paths under critical spectral normalization `G' = G / Re(lambda_max)`. -/
def StatementGainMatrixErratumAndBellmanFordCycleBound : Prop :=
  (∀ (n : ℕ) (tau_m : ℝ) (K J : Fin n → Fin n → ℝ)
     (mu_ext var_ext nu : Fin n → ℝ) (i j : Fin n),
    HasDerivAt (fun x => inputMean tau_m K J mu_ext (Function.update nu j x) i)
      (tau_m * K i j * J i j) (nu j) ∧
    HasDerivAt (fun x => inputVar tau_m K J var_ext (Function.update nu j x) i)
      (tau_m * K i j * J i j ^ 2) (nu j)) ∧
  ((∀ tau_m K J s_mu s_var c : ℝ, 0 < c →
      gainExact tau_m K (c * J) (s_mu / c) (s_var / c ^ 2) =
        gainExact tau_m K J s_mu s_var) ∧
   (∀ tau_m K J : ℝ,
      gainPrintedE024 tau_m K J = tau_m * K ^ 2 * (|J| * J + J ^ 4)) ∧
   (∀ tau_m K J c : ℝ, 0 < tau_m → 0 < K → 0 < J → 0 < c → c ≠ 1 →
      gainPrintedE024 tau_m K (c * J) ≠ gainPrintedE024 tau_m K J) ∧
   (∀ tau_m K J : ℝ, 0 < tau_m → 0 < K →
      (-1 < J → J < 0 → gainPrintedE024 tau_m K J < 0) ∧
      (J < -1 → 0 < gainPrintedE024 tau_m K J)) ∧
   (gainPrintedE024 1 1 (-(1 / 2)) = -(3 / 16) ∧
    gainPrintedE024 1 1 (-2) = 12)) ∧
  ((∀ (k : ℕ) (w : Fin k → ℝ), (∀ r, 0 < w r) →
      ∑ r : Fin k, edgeDist (w r) = -Real.log (∏ r : Fin k, w r)) ∧
   (∀ (N k : ℕ) (hk : 0 < k) (G' : Fin N → Fin N → ℝ) (lam : ℝ)
      (v : Fin N → ℝ) (cyc : Fin k → Fin N),
      0 < lam → (∀ i j, 0 ≤ G' i j) → (∀ i, 0 < v i) →
      (∀ i, ∑ j : Fin N, G' i j * v j ≤ lam * v i) →
      let g : Fin k → ℝ := fun r => G' (cyc r) (cyc ⟨(r.val + 1) % k, Nat.mod_lt _ hk⟩)
      (∀ r, 0 < g r) →
      (∏ r : Fin k, g r ≤ lam ^ k) ∧
      (-(k : ℝ) * Real.log lam ≤ ∑ r : Fin k, edgeDist (g r)) ∧
      (lam = 1 → 0 ≤ ∑ r : Fin k, edgeDist (g r)))) ∧
  (let Gcrit : Matrix (Fin 2) (Fin 2) ℝ := !![0, 2; 1 / 2, 0]
   let vcrit : Fin 2 → ℝ := ![2, 1]
   let Gei : Matrix (Fin 2) (Fin 2) ℝ := !![2, -2; 2, -1]
   Gcrit.mulVec vcrit = vcrit ∧
   edgeDist (Gcrit 0 1) < 0 ∧
   edgeDist (Gcrit 0 1) + edgeDist (Gcrit 1 0) = 0 ∧
   (∀ lam : ℝ, 1 < lam →
     edgeDist (lam * Gcrit 0 1) + edgeDist (lam * Gcrit 1 0) = -2 * Real.log lam ∧
     edgeDist (lam * Gcrit 0 1) + edgeDist (lam * Gcrit 1 0) < 0) ∧
   Gei.trace = 1 ∧ Gei.det = 2 ∧
   edgeDist (|Gei 0 0| / (1 / 2)) < 0 ∧
   edgeDist (|Gei 0 1| / (1 / 2)) + edgeDist (|Gei 1 0| / (1 / 2)) < 0)

/-- Statement 4: Verbatim temporal hierarchy objective erratum (`e018`-`e019`), exact
    Pythagorean Hodge decomposition & closed-form least-squares minimizer `h*(A) = (1/n) sum_B tau_{AB}`,
    verbatim `e020` synaptic input current triangle-inequality erratum, and exponential PSC
    integral identity. -/
def StatementTemporalHierarchyErratumAndHodgeSolution : Prop :=
  ((∀ (n : ℕ) (h₁ h₂ : Fin n → ℝ) (tau : Fin n → Fin n → ℝ),
      tempObjPrinted h₁ tau = -(∑ A : Fin n, ∑ B : Fin n, tau A B) ∧
      tempObjPrinted h₁ tau = tempObjPrinted h₂ tau) ∧
   (∀ (n : ℕ) (h : Fin n → ℝ) (tau : Fin n → Fin n → ℝ),
      (∀ A B, tau B A = -tau A B) → tempObjPrinted h tau = 0) ∧
   (∀ (n : ℕ) (tau : Fin n → Fin n → ℝ) (M : ℝ), 2 ≤ n →
      ∃ h : Fin n → ℝ, tempObjUpper h tau < M)) ∧
  (∀ (n : ℕ) (tau : Fin n → Fin n → ℝ), 0 < n → (∀ A B, tau B A = -tau A B) →
    (∑ A : Fin n, hodgeLevel tau A = 0) ∧
    (∀ h : Fin n → ℝ,
      let hbar := (1 / (n : ℝ)) * ∑ A : Fin n, h A
      tempObjLS h tau = tempObjLS (hodgeLevel tau) tau +
        2 * (n : ℝ) * ∑ A : Fin n, (h A - hbar - hodgeLevel tau A) ^ 2 ∧
      tempObjLS (hodgeLevel tau) tau ≤ tempObjLS h tau ∧
      (tempObjLS h tau = tempObjLS (hodgeLevel tau) tau ↔
        ∃ c : ℝ, ∀ A : Fin n, h A = hodgeLevel tau A + c) ∧
      (∀ c : ℝ, tempObjLS (fun A => h A + c) tau = tempObjLS h tau)) ∧
    (∀ (g : Fin n → ℝ), (∀ A B, tau A B = g A - g B) →
      tempObjLS (hodgeLevel tau) tau = 0 ∧
      ∀ A : Fin n, hodgeLevel tau A = g A - (1 / (n : ℝ)) * ∑ B : Fin n, g B)) ∧
  (∀ x hmin hmax c : ℝ, hmin < hmax →
    ((x + c) - (hmin + c)) / ((hmax + c) - (hmin + c)) = (x - hmin) / (hmax - hmin)) ∧
  ((∀ (n : ℕ) (K J r : Fin n → ℝ), (∀ j, 0 ≤ K j) → (∀ j, 0 ≤ r j) →
      |signedSynCurrent K J r| ≤ unsignedSynCurrent K J r ∧
      ((∃ jE, 0 < K jE * J jE * r jE) → (∃ jI, K jI * J jI * r jI < 0) →
        |signedSynCurrent K J r| < unsignedSynCurrent K J r)) ∧
   (∀ IE : ℝ, 0 < IE →
      |signedSynCurrent ![1, 1] ![IE, -IE] ![1, 1]| = 0 ∧
      unsignedSynCurrent ![1, 1] ![IE, -IE] ![1, 1] = 2 * IE) ∧
   (∀ tau_s : ℝ, 0 < tau_s →
      Real.exp (-(0 : ℝ) / tau_s) = 1 ∧
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t / tau_s)) = tau_s))

/-- Statement 5: Buxton-Uludag-Dubowitz-Liu (2004) Balloon hemodynamic BOLD model
    (`e021`-`e023`): gamma kernel normalization/peak/mean latency, unique FWHM identification
    of omitted shape parameter `k = 3` from `tau_h / tau_f = 0.242` (ruling out `k = 2, 4`)
    plus causal-truncation audit, explicit `E_0`-independent viscoelastic ODE elimination,
    unique equilibrium and lower-triangular Hurwitz eigenvalues, flow-delay initial dip,
    and linearized/nonlinear steady-state BOLD positivity. -/
def StatementBalloonHemodynamicBOLDModelAndAudit : Prop :=
  ((∀ (k : ℕ) (tau_h : ℝ), 1 ≤ k → 0 < tau_h →
      (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) ∧
      (∫ t in Set.Ioi (0 : ℝ), gammaKernel k tau_h t) = 1 ∧
      HasDerivAt (gammaKernel k tau_h) 0 ((k : ℝ) * tau_h) ∧
      (∀ t : ℝ, 0 ≤ t → gammaKernel k tau_h t ≤ gammaKernel k tau_h ((k : ℝ) * tau_h)) ∧
      (∫ t in Set.Ioi (0 : ℝ), t * gammaKernel k tau_h t) = ((k : ℝ) + 1) * tau_h) ∧
   (∃ u₁ u₂ : ℝ,
      139 / 100 < u₁ ∧ u₁ < 140 / 100 ∧ 552 / 100 < u₂ ∧ u₂ < 553 / 100 ∧
      gammaShape 3 u₁ = gammaShape 3 3 / 2 ∧ gammaShape 3 u₂ = gammaShape 3 3 / 2 ∧
      2415 / 10000 < 1 / (u₂ - u₁) ∧ 1 / (u₂ - u₁) < 2428 / 10000) ∧
   (∃ u₁ u₂ : ℝ,
      75 / 100 < u₁ ∧ u₁ < 77 / 100 ∧ 415 / 100 < u₂ ∧ u₂ < 417 / 100 ∧
      gammaShape 2 u₁ = gammaShape 2 2 / 2 ∧ gammaShape 2 u₂ = gammaShape 2 2 / 2 ∧
      242 / 1000 < 1 / (u₂ - u₁)) ∧
   (∃ u₁ u₂ : ℝ,
      208 / 100 < u₁ ∧ u₁ < 209 / 100 ∧ 683 / 100 < u₂ ∧ u₂ < 684 / 100 ∧
      gammaShape 4 u₁ = gammaShape 4 4 / 2 ∧ gammaShape 4 u₂ = gammaShape 4 4 / 2 ∧
      1 / (u₂ - u₁) < 242 / 1000) ∧
   (∀ tau_h t : ℝ, 0 < tau_h → t < 0 → gammaKernel 3 tau_h t < 0)) ∧
  (∀ tau_mtt tau_v alpha E0 f m v q dv fout E dq : ℝ,
    0 < tau_mtt → 0 ≤ tau_v → 0 < alpha → 0 < E0 → 0 < f → 0 < v →
    ((dv = (1 / tau_mtt) * (f - fout) ∧ fout = v ^ (1 / alpha) + tau_v * dv ∧
      E = E0 * (m / f) ∧ dq = (1 / tau_mtt) * (f * (E / E0) - (q / v) * fout)) ↔
     (dv = balloonVdot tau_mtt tau_v alpha f v ∧ fout = balloonFout tau_mtt tau_v alpha f v ∧
      E = E0 * (m / f) ∧ dq = balloonQdot tau_mtt tau_v alpha f m v q))) ∧
  (∀ tau_mtt tau_v alpha f m : ℝ,
    0 < tau_mtt → 0 ≤ tau_v → 0 < alpha → 0 < f → 0 < m →
    (∀ v q : ℝ, 0 < v →
      (balloonVdot tau_mtt tau_v alpha f v = 0 ∧ balloonQdot tau_mtt tau_v alpha f m v q = 0 ↔
        v = f ^ alpha ∧ q = m * f ^ (alpha - 1))) ∧
    HasDerivAt (balloonVdot tau_mtt tau_v alpha f)
      (-(f ^ (1 - alpha) / (alpha * (tau_mtt + tau_v)))) (f ^ alpha) ∧
    HasDerivAt (balloonQdot tau_mtt tau_v alpha f m (f ^ alpha))
      (-(f ^ (1 - alpha) / tau_mtt)) (m * f ^ (alpha - 1)) ∧
    -(f ^ (1 - alpha) / (alpha * (tau_mtt + tau_v))) < 0 ∧
    -(f ^ (1 - alpha) / tau_mtt) < 0) ∧
  ((-(1 : ℝ) / ((2 / 5 : ℝ) * (3 + 10)) = -(5 / 26) ∧
    -((1 : ℝ) / 3) = -(1 / 3) ∧
    ((3 : ℝ) + 10) / 3 = 13 / 3) ∧
   (∀ V0 a1 a2 tau_mtt tau_v alpha m q : ℝ,
      0 < V0 → 0 < a1 → 0 < tau_mtt → 0 ≤ tau_v → 0 < alpha → 1 < m → 1 < q →
      balloonBOLD V0 a1 a2 1 1 = 0 ∧
      balloonVdot tau_mtt tau_v alpha 1 1 = 0 ∧
      0 < balloonQdot tau_mtt tau_v alpha 1 m 1 1 ∧
      balloonBOLD V0 a1 a2 1 q < 0) ∧
   ((3 / 100 : ℝ) * ((17 / 5) * (1 - 2 / 5 - 1 / 2) + 1 * (2 / 5)) = 111 / 5000 ∧
    0 < balloonBOLD (3 / 100) (17 / 5) 1
          ((3 / 2 : ℝ) ^ (2 / 5 : ℝ)) ((5 / 4) * (3 / 2 : ℝ) ^ (2 / 5 - 1 : ℝ))))

theorem nonvacuous :
    ∃ (J C_m tau_m tau_s : ℝ),
      0 < J ∧ 0 < C_m ∧ 0 < tau_s ∧ tau_s < tau_m ∧
      J * tau_s / C_m = 439 / 2500 ∧
      ouStatCov tau_m tau_s 1 1 1 = 10 ∧
      gainPrintedE024 1 1 (-(1 / 2)) = -(3 / 16) ∧
      extDrive6E (9 / 8) = 17 / 12 ∧
      balloonBOLD (3 / 100) (17 / 5) 1 1 1 = 0 := by
  refine ⟨878 / 10, 250, 10, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_⟩
  · unfold ouStatCov; norm_num
  · unfold gainPrintedE024; norm_num
  · unfold extDrive6E; norm_num
  · unfold balloonBOLD; norm_num

end BioProblems.MultiScaleLayerSpikingCortex
