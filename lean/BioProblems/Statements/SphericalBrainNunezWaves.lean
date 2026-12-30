import Mathlib

/-!
# Standing and Travelling Waves in a Spherical Brain Model: The Nunez Model Revisited

Formal specification for Sid Visser, Rachel Nicks, Olivier Faugeras, and Stephen Coombes (2017),
*Physica D: Nonlinear Phenomena* 349: 27–45
(DOI:10.1016/j.physd.2017.02.017, PMC5421190, PMID:28626276).

Encodes the core mathematical framework, theorems, bifurcation analysis, and centre-manifold
normal form derivations of the spherical Nunez integro-differential neural field model for
EEG generation, together with formal audits of verified published errata:

1. **Functional-analytic setting, sigmoid firing rate, spherical kernels, and Lemmas 2–4 audit
   (Section 2, Eqs. `(1)–(7)`, `(10)`, `(15)–(17)`)**:
   exact derivatives, bounds, and global Lipschitz constant of the sigmoidal firing rate
   `f(u) = alpha / (1 + exp(-beta (u - delta)))`; sharp `C^{0,1/2}` Hölder regularity of `arccos`
   with optimal constant `pi / sqrt 2` attained at `{-1, 1}`; formal refutation of Lemmas 3 & 4
   as stated (neither `w(s)` nor `tau(s)` is `C^{0,alpha}([-1, 1])` for any `1/2 < alpha <= 1`,
   nor is `arccos` bounded by `pi / 2` or Lipschitz); direct repair showing that the composed
   spherical kernels `w(r . r')` and `tau(r . r')` are genuinely `C^{0,1}` (hence `C^{0,alpha}`)
   on `S^2 x S^2` via the great-circle triangle inequality; and formal refutation of Lemma 2's
   global Lipschitz claim for `F : X -> V` and its flawed intermediate seminorm inequality.

2. **Appendix B Legendre-exponential integrals `H_n(a)` and `I_n(a)` and Theorem 4 errata audit
   (Appendix B, Eqs. `(B.1)–(B.9)`)**:
   exact integral definitions `H_n(a) = int_0^pi e^{a t} P_n(cos t) dt` and
   `I_n(a) = int_0^pi e^{a t} sin t P_n(cos t) dt` for all `n : N` and `a : C` with `Re a != 0`;
   exact Legendre derivative identity `P'_{n+1} - P'_{n-1} = (2 n + 1) P_n`; non-circular proof
   of Theorem 4's product identity `(B.1)`, shifted recurrence `(B.8)`, bridge `(B.9)`, and
   two-term recurrence `I_{n+2}(a) = I_n(a) (a^2 + n^2) / (a^2 + (n + 3)^2)`; and verbatim
   audits of the two published errata in the proof: Eq. `(B.3)` printing `a^n + (n + 1)^2`
   instead of `a^2 + (n + 1)^2`, and Eq. `(B.6)` printing `((2 n + 1) / 2) H_n(a + i)` instead
   of `(2 n + 1) H_n(a + i)` (off by an exact factor of `2`).

3. **Linear Turing stability analysis, spherical-harmonic resolvent, zero-delay no-Hopf theorem,
   balanced-kernel equilibria, Hopf curves, and spectrum erratum audit
   (Section 3, Eqs. `(18)–(24)`, Theorem 3)**:
   exact balanced-kernel integral `w_0 = G_0(0)` and unique equilibrium `uhat = 0` with
   `Q_0(0) = 0`; contraction uniqueness for `|w_0| alpha beta / 4 < 1`; diagonal spherical-harmonic
   resolvent `q_n^m = y_n^m / E_n(mu)` (Theorem 3); proof that Hopf bifurcations are impossible
   when `tau = 0`; small-coupling right-half-plane stability region; exact fold/transcritical
   line `(23)` and Cramer parametric Hopf curve `(24)`; and verbatim audit of the Section 3.1
   spectrum typo `sigma := sigma_p cap sigma_ess` instead of `sigma_p cup sigma_ess`.

4. **Spherical harmonics, exact Gaunt integrals, all 5 critical normal form coefficients, and
   verbatim audit of the Eq. `(C.14b)` `g_{(3,2)}` erratum
   (Section 6.1, Appendices A & C, Eqs. `(A.1)–(A.4)`, `(36)–(38)`, `(C.9)`, `(C.14a)–(C.14b)`)**:
   explicit `n in {0, 1, 2}` spherical harmonics `Y_n^m`, conjugation symmetry `(A.3)`, exact
   pointwise quadratic product decompositions, exact `S^2` orthonormality `(A.4)` and quartic
   Gaunt integrals; first-principles derivation of `g_{21}`, `gamma_0`, `g_{(3,1)}`, `gamma_1`,
   and exact `g_{(3,2)}` by two independent routes (including standing-wave subspace consistency
   `g_{(3,1)} + g_{(3,2)} = g_SW`); formal audit of the major published erratum in Eq. `(C.14b)`
   printing `5 Q_0(0)` instead of `5 Q_0(2 i omega_1)` (which vanishes identically on every
   balanced kernel and flips the sign of `Re g_{(3,2)}` — reversing standing vs travelling wave
   stability — for nonzero quadratic feedback), plus the Appendix C.3 homological sign flips
   and Wigner-3j `m_2` vs `m_3` index typo.

5. **Equivariant double-Hopf (`n_c = {0, 1}`) reduction `(39) -> (42)`, complete 6-equilibrium
   stability classification, Table 3 audit, and universal Gaunt no-go theorem for the Section 7
   open question on stable quasi-periodic waves (Sections 6.2 & 7, Eqs. `(39)–(42)`, Table 3)**:
   exact coordinate reduction `(x_1, x_2, x_3) = (|w|^2, |z_0^2 - 2 z_{-1} z_1|, |z|^2)` from
   `(39a)–(39b)` to `(42a)–(42c)` and Cauchy-Schwarz cone `0 <= x_2 <= x_3`; verbatim audit of
   Table 3 column 7 printing `|z_0^2 - 2 z_{-1} z_1|^2` instead of `|z_0^2 - 2 z_{-1} z_1|`;
   exact boundary factorization `x_3' - x_2' = 2 (x_3 - x_2) (...)` proving positive invariance
   of `{x_1 >= 0, 0 <= x_2 <= x_3}`; complete classification and exact Jacobian stability of all
   6 equilibria `(i)–(vi)` including the exact standing-vs-travelling selection dichotomy governed
   by `sgn(Re b_2)`; and a universal parameter-independent Gaunt no-go theorem proving that at
   any symmetric firing-rate inflection point `f''(uhat) = 0`, `a_2 = 2 a_1`, `b_2 = (1/2) b_1`,
   `b_3 = (5/3) b_1`, forcing `Delta_TW = -(7/3) Re(a_1) Re(b_1) < 0` and
   `Delta_SW = -(11/6) Re(a_1) Re(b_1) < 0`, ruling out stable quasi-periodic mixed-mode waves
   `(iv)` and `(vi)` and proving universal bulk/travelling-wave bistability in the simple regime.
-/

namespace BioProblems.SphericalBrainNunezWaves

/-! ## Section 1: Sigmoid firing rate, spherical kernels, delays, and Hölder regularity -/

/-- Logistic sigmoid helper `s(u) = 1 / (1 + exp(-beta (u - delta)))`. -/
noncomputable def sigmoidBase (β δ u : ℝ) : ℝ :=
  1 / (1 + Real.exp (-β * (u - δ)))

/-- Sigmoidal firing rate function `f(u) = alpha / (1 + exp(-beta (u - delta)))` (Eq. `(15)`). -/
noncomputable def sigmoidRate (α β δ u : ℝ) : ℝ :=
  α / (1 + Real.exp (-β * (u - δ)))

/-- First derivative `f'(u) = alpha beta s (1 - s)` of Eq. `(15)`. -/
noncomputable def sigmoidDeriv1 (α β δ u : ℝ) : ℝ :=
  let s := sigmoidBase β δ u
  α * β * s * (1 - s)

/-- Second derivative `f''(u) = alpha beta^2 s (1 - s) (1 - 2 s)` of Eq. `(15)`. -/
noncomputable def sigmoidDeriv2 (α β δ u : ℝ) : ℝ :=
  let s := sigmoidBase β δ u
  α * β ^ 2 * s * (1 - s) * (1 - 2 * s)

/-- Third derivative `f'''(u) = alpha beta^3 s (1 - s) (1 - 6 s + 6 s^2)` of Eq. `(15)`. -/
noncomputable def sigmoidDeriv3 (α β δ u : ℝ) : ℝ :=
  let s := sigmoidBase β δ u
  α * β ^ 3 * s * (1 - s) * (1 - 6 * s + 6 * s ^ 2)

/-- Wizard-hat / inverted wizard-hat connectivity profile
    `w(s) = J_1 exp(-arccos(s) / sigma_1) + J_2 exp(-arccos(s) / sigma_2)` on `[-1, 1]` (Eq. `(16)`). -/
noncomputable def wizardHatKernel (J₁ J₂ σ₁ σ₂ s : ℝ) : ℝ :=
  J₁ * Real.exp (-Real.arccos s / σ₁) + J₂ * Real.exp (-Real.arccos s / σ₂)

/-- Distance-parameterized wizard-hat connectivity `J_1 exp(-d / sigma_1) + J_2 exp(-d / sigma_2)`
    for great-circle distance `d = arccos(r . r') >= 0` on `S^2 x S^2`. -/
noncomputable def wizardHatDist (J₁ J₂ σ₁ σ₂ d : ℝ) : ℝ :=
  J₁ * Real.exp (-d / σ₁) + J₂ * Real.exp (-d / σ₂)

/-- Axonal transmission delay profile `tau(s) = tau_0 + arccos(s) / c` on `[-1, 1]` (Eq. `(17)`). -/
noncomputable def delayProfile (τ₀ c s : ℝ) : ℝ :=
  τ₀ + Real.arccos s / c

/-- Distance-parameterized axonal delay `tau_0 + d / c` for great-circle distance `d >= 0`. -/
noncomputable def delayDist (τ₀ c d : ℝ) : ℝ :=
  τ₀ + d / c

/-- `C^{0,alpha}([-1, 1])` Hölder continuity predicate with exponent `alpha`. -/
def IsHolderOnIcc (g : ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ s s' : ℝ, -1 ≤ s → s ≤ 1 → -1 ≤ s' → s' ≤ 1 →
      |g s - g s'| ≤ C * |s - s'| ^ α

/-- Nonlinear integral difference `4 pi (f(-M r + eps) - f(-M r))` for the Lemma 2 global-Lipschitz
    counterexample (`w = 1`, `tau(r, r') = d(r, r_0)`, `Psi_M(t) = M t`, `Psi'_M(t) = M t + eps`). -/
noncomputable def lemma2DiffOp (M ε r : ℝ) : ℝ :=
  4 * Real.pi * (sigmoidRate 1 1 0 (-M * r + ε) - sigmoidRate 1 1 0 (-M * r))

/-! ## Section 2: Legendre polynomials and Appendix B complex integrals `H_n(a)`, `I_n(a)` -/

/-- Legendre polynomials `P_n(x)` defined by Bonnet's three-term recurrence:
    `P_0 = 1`, `P_1 = X`, `(n + 2) P_{n+2} = (2 n + 3) X P_{n+1} - (n + 1) P_n`. -/
noncomputable def legendrePoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 =>
      ((2 * (n : ℝ) + 3) / ((n : ℝ) + 2)) • (Polynomial.X * legendrePoly (n + 1)) -
      (((n : ℝ) + 1) / ((n : ℝ) + 2)) • legendrePoly n

/-- Auxiliary Appendix B integral `H_n(a) = int_0^pi e^{a t} P_n(cos t) dt` (Eq. `(B.2)`). -/
noncomputable def H_int (n : ℕ) (a : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..Real.pi,
    Complex.exp (a * (t : ℂ)) * (((legendrePoly n).eval (Real.cos t) : ℝ) : ℂ)

/-- Basis-coefficient integral `I_n(a) = int_0^pi e^{a t} sin(t) P_n(cos t) dt`
    (Theorem 4, `s = cos t` substitution of `int_{-1}^1 exp(a arccos s) P_n(s) ds`). -/
noncomputable def I_int (n : ℕ) (a : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..Real.pi,
    Complex.exp (a * (t : ℂ)) * (Real.sin t : ℂ) * (((legendrePoly n).eval (Real.cos t) : ℝ) : ℂ)

/-- Exact Appendix B Eq. `(B.3)` right-hand side `(1 - e^{2 a pi}) / (a^2 + (n + 1)^2)`. -/
noncomputable def B3ExactRHS (n : ℕ) (a : ℂ) : ℂ :=
  (1 - Complex.exp (2 * a * (Real.pi : ℂ))) / (a ^ 2 + ((n : ℂ) + 1) ^ 2)

/-- Verbatim printed Appendix B Eq. `(B.3)` right-hand side `(1 - e^{2 a pi}) / (a^n + (n + 1)^2)`,
    misprinting exponent `n` instead of `2`. -/
noncomputable def B3PrintedRHS (n : ℕ) (a : ℂ) : ℂ :=
  (1 - Complex.exp (2 * a * (Real.pi : ℂ))) / (a ^ n + ((n : ℂ) + 1) ^ 2)

/-- Exact Appendix B Eq. `(B.1)` product right-hand side
    `a^2 (1 - e^{2 a pi}) / ((a^2 + n^2)(a^2 + (n + 1)^2)(a^2 + (n + 2)^2))`. -/
noncomputable def B1RHS (n : ℕ) (a : ℂ) : ℂ :=
  a ^ 2 * (1 - Complex.exp (2 * a * (Real.pi : ℂ))) /
    ((a ^ 2 + (n : ℂ) ^ 2) * (a ^ 2 + ((n : ℂ) + 1) ^ 2) * (a ^ 2 + ((n : ℂ) + 2) ^ 2))

/-! ## Section 3: Linear Turing spectrum, resolvent, balanced kernel, and Hopf curves -/

/-- Exponential-kernel basis function `h_n(lam; sigma) = 2 pi e^{-lam tau_0} I_n(-(1/sigma + lam/c))`
    (Section 3.3 & Appendix B). -/
noncomputable def modeKernelH (n : ℕ) (σ τ₀ c : ℝ) (lam : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) * Complex.exp (-lam * (τ₀ : ℂ)) *
    I_int n (-(1 / (σ : ℂ) + lam / (c : ℂ)))

/-- Combined wizard-hat spectral coefficient `G_n(lam) = J_1 h_n(lam; sigma_1) + J_2 h_n(lam; sigma_2)`
    (Section 3.3). -/
noncomputable def modeKernelG (n : ℕ) (J₁ J₂ σ₁ σ₂ τ₀ c : ℝ) (lam : ℂ) : ℂ :=
  (J₁ : ℂ) * modeKernelH n σ₁ τ₀ c lam + (J₂ : ℂ) * modeKernelH n σ₂ τ₀ c lam

/-- Characteristic dispersion function `E_n(lam) = lam + 1 - kappa G_n(lam)` (Eq. `(21)`). -/
noncomputable def charEqE (κ : ℂ) (Gn : ℂ → ℂ) (lam : ℂ) : ℂ :=
  lam + 1 - κ * Gn lam

/-- Normal-form resolvent ratio `Q_n(mu) = G_n(mu) / (mu + 1 - kappa G_n(mu))` (Eq. `(38)`). -/
noncomputable def resolventQ (κ : ℂ) (Gn : ℂ → ℂ) (μ : ℂ) : ℂ :=
  Gn μ / (μ + 1 - κ * Gn μ)

/-- Zero-mode spatial integral `w_0 = 2 pi (J_1 (1 + e^{-pi/sigma_1}) / (sigma_1^{-2} + 1) +
    J_2 (1 + e^{-pi/sigma_2}) / (sigma_2^{-2} + 1))` (Section 2.4 & Section 3.3). -/
noncomputable def kernelBalanceW0 (J₁ J₂ σ₁ σ₂ : ℝ) : ℝ :=
  2 * Real.pi *
    (J₁ * ((1 + Real.exp (-Real.pi / σ₁)) / ((1 / σ₁) ^ 2 + 1)) +
     J₂ * ((1 + Real.exp (-Real.pi / σ₂)) / ((1 / σ₂) ^ 2 + 1)))

/-- Determinant `det M_n(omega) = Re(h_1) Im(h_2) - Re(h_2) Im(h_1)` of the `2 x 2` Hopf-curve
    matrix in Eq. `(24)`. -/
def hopfMatrixDet (h₁ h₂ : ℂ) : ℝ :=
  h₁.re * h₂.im - h₂.re * h₁.im

/-- Parametric Hopf curve coordinate `kappa J_1(omega)` from Eq. `(24)`. -/
noncomputable def hopfCurveKJ1 (h₁ h₂ : ℂ) (ω : ℝ) : ℝ :=
  (h₂.im - ω * h₂.re) / hopfMatrixDet h₁ h₂

/-- Parametric Hopf curve coordinate `kappa J_2(omega)` from Eq. `(24)`. -/
noncomputable def hopfCurveKJ2 (h₁ h₂ : ℂ) (ω : ℝ) : ℝ :=
  (ω * h₁.re - h₁.im) / hopfMatrixDet h₁ h₂

/-! ## Section 4: Explicit spherical harmonics (`n <= 2`), Gaunt integrals, and normal form coefficients -/

/-- Surface integral `int_0^pi (int_0^{2 pi} f(theta, phi) dphi) sin(theta) dtheta` on `S^2`. -/
noncomputable def sphereInt (f : ℝ → ℝ → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi,
    (∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ) * (Real.sin θ : ℂ)

/-- Complex spherical harmonic `Y_0^0(theta, phi) = 1 / sqrt(4 pi)` (Eq. `(A.1)`). -/
noncomputable def Y00 (_θ _φ : ℝ) : ℂ :=
  ((1 / Real.sqrt (4 * Real.pi) : ℝ) : ℂ)

/-- Complex spherical harmonic `Y_1^0(theta, phi) = sqrt(3 / (4 pi)) cos(theta)` (Eq. `(A.1)`). -/
noncomputable def Y10 (θ _φ : ℝ) : ℂ :=
  ((Real.sqrt (3 / (4 * Real.pi)) * Real.cos θ : ℝ) : ℂ)

/-- Complex spherical harmonic `Y_1^1(theta, phi) = -sqrt(3 / (8 pi)) sin(theta) e^{i phi}` (Eq. `(A.1)`). -/
noncomputable def Y1p1 (θ φ : ℝ) : ℂ :=
  ((-(Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))

/-- Complex spherical harmonic `Y_1^{-1}(theta, phi) = sqrt(3 / (8 pi)) sin(theta) e^{-i phi}` (Eq. `(A.1)`). -/
noncomputable def Y1m1 (θ φ : ℝ) : ℂ :=
  ((Real.sqrt (3 / (8 * Real.pi)) * Real.sin θ : ℝ) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ))

/-- Complex spherical harmonic `Y_2^0(theta, phi) = sqrt(5 / (16 pi)) (3 cos^2(theta) - 1)` (Eq. `(A.1)`). -/
noncomputable def Y20 (θ _φ : ℝ) : ℂ :=
  ((Real.sqrt (5 / (16 * Real.pi)) * (3 * (Real.cos θ) ^ 2 - 1) : ℝ) : ℂ)

/-- Complex spherical harmonic `Y_2^1(theta, phi) = -sqrt(15 / (8 pi)) sin(theta) cos(theta) e^{i phi}` (Eq. `(A.1)`). -/
noncomputable def Y2p1 (θ φ : ℝ) : ℂ :=
  ((-(Real.sqrt (15 / (8 * Real.pi)) * Real.sin θ * Real.cos θ) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (φ : ℂ))

/-- Complex spherical harmonic `Y_2^{-1}(theta, phi) = sqrt(15 / (8 pi)) sin(theta) cos(theta) e^{-i phi}` (Eq. `(A.1)`). -/
noncomputable def Y2m1 (θ φ : ℝ) : ℂ :=
  ((Real.sqrt (15 / (8 * Real.pi)) * Real.sin θ * Real.cos θ : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (φ : ℂ))

/-- Complex spherical harmonic `Y_2^2(theta, phi) = sqrt(15 / (32 pi)) sin^2(theta) e^{2 i phi}` (Eq. `(A.1)`). -/
noncomputable def Y2p2 (θ φ : ℝ) : ℂ :=
  ((Real.sqrt (15 / (32 * Real.pi)) * (Real.sin θ) ^ 2 : ℝ) : ℂ) *
    Complex.exp (2 * Complex.I * (φ : ℂ))

/-- Complex spherical harmonic `Y_2^{-2}(theta, phi) = sqrt(15 / (32 pi)) sin^2(theta) e^{-2 i phi}` (Eq. `(A.1)`). -/
noncomputable def Y2m2 (θ φ : ℝ) : ℂ :=
  ((Real.sqrt (15 / (32 * Real.pi)) * (Real.sin θ) ^ 2 : ℝ) : ℂ) *
    Complex.exp (-2 * Complex.I * (φ : ℂ))

/-- Common centre-manifold Fredholm prefactor `(1 + i omega) / (kappa (1 - kappa G'_n(i omega)))`
    appearing in Eqs. `(37)`, `(C.9)`, `(C.14a)–(C.14b)`, and Appendix C.4. -/
noncomputable def nfPrefactor (ω κ Gp : ℂ) : ℂ :=
  (1 + Complex.I * ω) / (κ * (1 - κ * Gp))

/-- Critical Hopf coefficient `g_{21}` (`= a_1`) for mode `n_c = 0` (Eqs. `(37)`, `(C.9)`). -/
noncomputable def nfG21 (ω₀ κ G₀p f₂ f₃ Q₀_0 Q₀_2i0 : ℂ) : ℂ :=
  nfPrefactor ω₀ κ G₀p / (8 * (Real.pi : ℂ)) *
    (f₃ + f₂ ^ 2 * (Q₀_2i0 + 2 * Q₀_0))

/-- Double-Hopf cross-coupling coefficient `gamma_0` (`= a_2`) for mode `n_c = 0` (Appendix C.4). -/
noncomputable def nfGamma0 (ω₀ κ G₀p f₂ f₃ Q₀_0 Q₁_p Q₁_m : ℂ) : ℂ :=
  nfPrefactor ω₀ κ G₀p / (4 * (Real.pi : ℂ)) *
    (f₃ + f₂ ^ 2 * (Q₀_0 + Q₁_p + Q₁_m))

/-- First critical Hopf coefficient `g_{(3,1)}` (`= b_1`) for mode `n_c = 1` (Eq. `(C.14a)`). -/
noncomputable def nfG31 (ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 : ℂ) : ℂ :=
  nfPrefactor ω₁ κ G₁p / (20 * (Real.pi : ℂ)) *
    (3 * f₃ + f₂ ^ 2 * (5 * Q₀_0 + Q₂_0 + 3 * Q₂_2i1))

/-- Corrected second critical Hopf coefficient `g_{(3,2)}^{exact}` (`= b_2`) for mode `n_c = 1`:
    replaces printed `5 Q_0(0)` with the true frequency-`2 i omega_1` term `5 Q_0(2 i omega_1)`. -/
noncomputable def nfG32Exact (ω₁ κ G₁p f₂ f₃ Q₀_2i1 Q₂_0 Q₂_2i1 : ℂ) : ℂ :=
  nfPrefactor ω₁ κ G₁p / (40 * (Real.pi : ℂ)) *
    (3 * f₃ + f₂ ^ 2 * (5 * Q₀_2i1 + 6 * Q₂_0 - 2 * Q₂_2i1))

/-- Verbatim printed Eq. `(C.14b)` formula for `g_{(3,2)}`, containing the `5 Q_0(0)` erratum. -/
noncomputable def nfG32Printed (ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 : ℂ) : ℂ :=
  nfPrefactor ω₁ κ G₁p / (40 * (Real.pi : ℂ)) *
    (3 * f₃ + f₂ ^ 2 * (5 * Q₀_0 + 6 * Q₂_0 - 2 * Q₂_2i1))

/-- Direct standing-wave (`z = (0, z_0, 0)`) cubic normal-form coefficient `g_SW = g_{(3,1)} + g_{(3,2)}`
    computed directly from the `z_0^2 bar(z_0)` homological equation. -/
noncomputable def nfStandingWaveCoeff (ω₁ κ G₁p f₂ f₃ Q₀_0 Q₀_2i1 Q₂_0 Q₂_2i1 : ℂ) : ℂ :=
  nfPrefactor ω₁ κ G₁p / (40 * (Real.pi : ℂ)) *
    (9 * f₃ + f₂ ^ 2 * (10 * Q₀_0 + 5 * Q₀_2i1 + 8 * Q₂_0 + 4 * Q₂_2i1))

/-- Double-Hopf cross-coupling coefficient `gamma_1` (`= b_3`) for mode `n_c = 1` (Appendix C.4). -/
noncomputable def nfGamma1 (ω₁ κ G₁p f₂ f₃ Q₀_0 Q₁_p Q₁_m2 : ℂ) : ℂ :=
  nfPrefactor ω₁ κ G₁p / (4 * (Real.pi : ℂ)) *
    (f₃ + f₂ ^ 2 * (Q₀_0 + Q₁_p + Q₁_m2))

/-! ## Section 5: Double-Hopf (`n_c = {0, 1}`) normal form `(39)` and reduced 3D ODE `(42)` -/

/-- Quadratic `SO(3)` invariant `Q(z) = z_0^2 - 2 z_{-1} z_1` appearing in Eq. `(39b)` and `(42)`. -/
def quadInvQ (zm1 z0 zp1 : ℂ) : ℂ :=
  z0 ^ 2 - 2 * zm1 * zp1

/-- Squared `n = 1` mode norm `|z|^2 = |z_{-1}|^2 + |z_0|^2 + |z_1|^2` (Eq. `(40)`). -/
def modeNormSq (zm1 z0 zp1 : ℂ) : ℝ :=
  Complex.normSq zm1 + Complex.normSq z0 + Complex.normSq zp1

/-- Complex normal form vector field `wdot` (Eq. `(39a)`). -/
def dhWDot (ρ₀ ω₀ : ℝ) (a₁ a₂ w zm1 z0 zp1 : ℂ) : ℂ :=
  ((ρ₀ : ℂ) + Complex.I * (ω₀ : ℂ)) * w +
    a₁ * w * (Complex.normSq w : ℂ) + a₂ * w * (modeNormSq zm1 z0 zp1 : ℂ)

/-- Complex normal form vector field `zdot_{-1}` (Eq. `(39b)`, `m = -1`). -/
def dhZm1Dot (ρ₁ ω₁ : ℝ) (b₁ b₂ b₃ w zm1 z0 zp1 : ℂ) : ℂ :=
  ((ρ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) * zm1 +
    b₁ * zm1 * (modeNormSq zm1 z0 zp1 : ℂ) +
    b₂ * (-star zp1) * quadInvQ zm1 z0 zp1 +
    b₃ * zm1 * (Complex.normSq w : ℂ)

/-- Complex normal form vector field `zdot_0` (Eq. `(39b)`, `m = 0`). -/
def dhZ0Dot (ρ₁ ω₁ : ℝ) (b₁ b₂ b₃ w zm1 z0 zp1 : ℂ) : ℂ :=
  ((ρ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) * z0 +
    b₁ * z0 * (modeNormSq zm1 z0 zp1 : ℂ) +
    b₂ * (star z0) * quadInvQ zm1 z0 zp1 +
    b₃ * z0 * (Complex.normSq w : ℂ)

/-- Complex normal form vector field `zdot_1` (Eq. `(39b)`, `m = 1`). -/
def dhZp1Dot (ρ₁ ω₁ : ℝ) (b₁ b₂ b₃ w zm1 z0 zp1 : ℂ) : ℂ :=
  ((ρ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) * zp1 +
    b₁ * zp1 * (modeNormSq zm1 z0 zp1 : ℂ) +
    b₂ * (-star zm1) * quadInvQ zm1 z0 zp1 +
    b₃ * zp1 * (Complex.normSq w : ℂ)

/-- Reduced real amplitude ODE component `x_1'` (Eq. `(42a)`). -/
def redX1Dot (ρ₀ a₁t a₂t x₁ x₃ : ℝ) : ℝ :=
  2 * x₁ * (ρ₀ + a₁t * x₁ + a₂t * x₃)

/-- Reduced real amplitude ODE component `x_2'` (Eq. `(42b)`). -/
def redX2Dot (ρ₁ b₁t b₂t b₃t x₁ x₂ x₃ : ℝ) : ℝ :=
  2 * x₂ * (ρ₁ + (b₁t + b₂t) * x₃ + b₃t * x₁)

/-- Reduced real amplitude ODE component `x_3'` (Eq. `(42c)`). -/
def redX3Dot (ρ₁ b₁t b₂t b₃t x₁ x₂ x₃ : ℝ) : ℝ :=
  2 * x₃ * (ρ₁ + b₁t * x₃ + b₃t * x₁) + 2 * b₂t * x₂ ^ 2

/-- Lotka-Volterra coexistence determinant `Delta_TW = a_1~ b_1~ - a_2~ b_3~` for mixed
    bulk + travelling-wave quasi-periodic equilibrium `(iv)`. -/
def deltaTW (a₁t a₂t b₁t b₃t : ℝ) : ℝ :=
  a₁t * b₁t - a₂t * b₃t

/-- Lotka-Volterra coexistence determinant `Delta_SW = a_1~ (b_1~ + b_2~) - a_2~ b_3~` for mixed
    bulk + standing-wave quasi-periodic equilibrium `(vi)`. -/
def deltaSW (a₁t a₂t b₁t b₂t b₃t : ℝ) : ℝ :=
  a₁t * (b₁t + b₂t) - a₂t * b₃t

/-- Exact `3 x 3` Jacobian matrix of the reduced double-Hopf ODE `(42a)–(42c)` at `(x_1, x_2, x_3)`. -/
def redJacobian (ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t x₁ x₂ x₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * (ρ₀ + 2 * a₁t * x₁ + a₂t * x₃), 0, 2 * a₂t * x₁;
     2 * b₃t * x₂, 2 * (ρ₁ + (b₁t + b₂t) * x₃ + b₃t * x₁), 2 * (b₁t + b₂t) * x₂;
     2 * b₃t * x₃, 4 * b₂t * x₂, 2 * (ρ₁ + 2 * b₁t * x₃ + b₃t * x₁)]

/-! ## The 5 Formal Statements -/

/-- Statement 1: Sigmoid firing-rate calculus (Eq. `(15)`), sharp `C^{0,1/2}` regularity of `arccos`,
    refutation of Lemmas 3 & 4 for all `alpha > 1/2` (and the `arccos <= pi/2` proof slip),
    direct spherical-metric `C^{0,1}`/`C^{0,alpha}` repair on `S^2 x S^2`, and refutation of
    Lemma 2's global-Lipschitz claim and flawed intermediate seminorm step. -/
def StatementSphericalKernelRegularityAndLemma234Audit : Prop :=
  (∀ α β δ u : ℝ, 0 < α → 0 < β →
    HasDerivAt (sigmoidRate α β δ) (sigmoidDeriv1 α β δ u) u ∧
    HasDerivAt (sigmoidDeriv1 α β δ) (sigmoidDeriv2 α β δ u) u ∧
    HasDerivAt (sigmoidDeriv2 α β δ) (sigmoidDeriv3 α β δ u) u ∧
    0 < sigmoidRate α β δ u ∧ sigmoidRate α β δ u < α ∧
    0 < sigmoidDeriv1 α β δ u ∧ sigmoidDeriv1 α β δ u ≤ α * β / 4 ∧
    sigmoidRate α β δ δ = α / 2 ∧
    sigmoidDeriv1 α β δ δ = α * β / 4 ∧
    (sigmoidDeriv2 α β δ u = 0 ↔ u = δ) ∧
    sigmoidDeriv3 α β δ δ = -(α * β ^ 3 / 8)) ∧
  (∀ α β δ u v : ℝ, 0 < α → 0 < β →
    |sigmoidRate α β δ u - sigmoidRate α β δ v| ≤ (α * β / 4) * |u - v|) ∧
  ((Real.arccos (-1) = Real.pi ∧ Real.pi / 2 < Real.arccos (-1)) ∧
   (∀ s s' : ℝ, -1 ≤ s → s ≤ 1 → -1 ≤ s' → s' ≤ 1 →
      |Real.arccos s - Real.arccos s'| ≤ (Real.pi / Real.sqrt 2) * Real.sqrt |s - s'|) ∧
   (|Real.arccos (-1) - Real.arccos 1| = (Real.pi / Real.sqrt 2) * Real.sqrt |(-1 : ℝ) - 1|)) ∧
  ((∀ α : ℝ, (1 / 2 : ℝ) < α → ¬ IsHolderOnIcc Real.arccos α) ∧
   (∀ τ₀ c α : ℝ, 0 < c → (1 / 2 : ℝ) < α → ¬ IsHolderOnIcc (delayProfile τ₀ c) α) ∧
   (∀ J₁ J₂ σ₁ σ₂ α : ℝ, 0 < σ₂ → σ₂ < σ₁ → J₁ * J₂ < 0 → (1 / 2 : ℝ) < α →
      ¬ IsHolderOnIcc (wizardHatKernel J₁ J₂ σ₁ σ₂) α)) ∧
  (∀ J₁ J₂ σ₁ σ₂ τ₀ c d₁ d₂ : ℝ,
    0 < σ₁ → 0 < σ₂ → 0 < c → 0 ≤ d₁ → 0 ≤ d₂ →
    |wizardHatDist J₁ J₂ σ₁ σ₂ d₁ - wizardHatDist J₁ J₂ σ₁ σ₂ d₂| ≤
      (|J₁| / σ₁ + |J₂| / σ₂) * |d₁ - d₂| ∧
    |delayDist τ₀ c d₁ - delayDist τ₀ c d₂| = (1 / c) * |d₁ - d₂| ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 → d₁ ≤ Real.pi → d₂ ≤ Real.pi →
      |wizardHatDist J₁ J₂ σ₁ σ₂ d₁ - wizardHatDist J₁ J₂ σ₁ σ₂ d₂| ≤
        (|J₁| / σ₁ + |J₂| / σ₂) * Real.pi ^ (1 - α) * |d₁ - d₂| ^ α ∧
      |delayDist τ₀ c d₁ - delayDist τ₀ c d₂| ≤
        (1 / c) * Real.pi ^ (1 - α) * |d₁ - d₂| ^ α) ∧
  ((∀ M : ℝ, 0 < M →
      lemma2DiffOp M 1 0 - lemma2DiffOp M 1 (2 / M) =
        2 * Real.pi * (Real.exp 1 - 1) ^ 3 / ((Real.exp 1 + 1) * (Real.exp 1 ^ 2 + 1))) ∧
   (∀ α L : ℝ, 0 < α →
      ∃ M : ℝ, 1 ≤ M ∧
        L < |lemma2DiffOp M 1 0 - lemma2DiffOp M 1 (2 / M)| / (2 / M) ^ α))

/-- Statement 2: Complete non-circular proof of Appendix B Theorem 4 for all `n : N` and all
    `a : C` with `a.re != 0` — Legendre derivative identity, exact `(B.4)–(B.5)`, corrected
    `(B.6)` and `(B.3)`, shifted recurrence `(B.8)`, bridge `(B.9)`, product identity `(B.1)`,
    and two-term recurrence `I_{n+2}(a) = I_n(a) (a^2 + n^2) / (a^2 + (n + 3)^2)` — together
    with verbatim audits of the published errata in `(B.3)` (`a^n` vs `a^2`) and `(B.6)` (factor `2`). -/
def StatementAppendixBLegendreExponentialIntegralsAndErrata : Prop :=
  (∀ n : ℕ,
    (legendrePoly n).eval 1 = 1 ∧
    (legendrePoly n).eval (-1) = (-1 : ℝ) ^ n ∧
    (1 ≤ n →
      Polynomial.derivative (legendrePoly (n + 1)) - Polynomial.derivative (legendrePoly (n - 1)) =
        ((2 * (n : ℝ) + 1) • legendrePoly n))) ∧
  (∀ a : ℂ, a.re ≠ 0 →
    (∀ k : ℕ, a ^ 2 + (k : ℂ) ^ 2 ≠ 0) ∧
    Complex.exp (2 * a * (Real.pi : ℂ)) ≠ 1 ∧
    H_int 0 a = (Complex.exp (a * (Real.pi : ℂ)) - 1) / a ∧
    H_int 1 a = -a * (Complex.exp (a * (Real.pi : ℂ)) + 1) / (a ^ 2 + 1) ∧
    I_int 0 a = (1 + Complex.exp (a * (Real.pi : ℂ))) / (a ^ 2 + 1) ∧
    I_int 1 a = (1 - Complex.exp (a * (Real.pi : ℂ))) / (a ^ 2 + 4)) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ a : ℂ,
    ((n : ℂ) + 1) * H_int (n + 1) a + (n : ℂ) * H_int (n - 1) a =
      ((2 * (n : ℂ) + 1) / 2) * (H_int n (a + Complex.I) + H_int n (a - Complex.I)) ∧
    a * (H_int (n + 1) a - H_int (n - 1) a) =
      ((2 * (n : ℂ) + 1) / (2 * Complex.I)) * (H_int n (a + Complex.I) - H_int n (a - Complex.I)) ∧
    (((n : ℂ) + 1 + Complex.I * a) * H_int (n + 1) a + ((n : ℂ) - Complex.I * a) * H_int (n - 1) a =
      (2 * (n : ℂ) + 1) * H_int n (a + Complex.I))) ∧
  (∀ n : ℕ, ∀ a : ℂ, a.re ≠ 0 →
    H_int (n + 1) a * H_int n a = B3ExactRHS n a ∧
    H_int (n + 1) a = ((a - Complex.I * (n : ℂ)) / (a - Complex.I * ((n : ℂ) + 1))) *
      H_int n (a + Complex.I) ∧
    I_int n a = (-a / (a ^ 2 + (n : ℂ) ^ 2)) * H_int (n + 1) a ∧
    I_int n a * I_int (n + 1) a = B1RHS n a ∧
    I_int (n + 2) a = I_int n a * ((a ^ 2 + (n : ℂ) ^ 2) / (a ^ 2 + ((n : ℂ) + 3) ^ 2))) ∧
  (B3PrintedRHS 0 (2 : ℂ) ≠ B3ExactRHS 0 (2 : ℂ) ∧
   B3PrintedRHS 1 (2 : ℂ) ≠ B3ExactRHS 1 (2 : ℂ) ∧
   ∀ n : ℕ, 1 ≤ n → ∀ a : ℂ, a.re ≠ 0 →
     ((n : ℂ) + 1 + Complex.I * a) * H_int (n + 1) a + ((n : ℂ) - Complex.I * a) * H_int (n - 1) a ≠
       ((2 * (n : ℂ) + 1) / 2) * H_int n (a + Complex.I))

/-- Statement 3: Linear Turing stability analysis (Section 3, Eqs. `(18)–(24)`, Theorem 3):
    balanced-kernel integral `w_0 = G_0(0)` and unique equilibrium `uhat = 0` with `Q_0(0) = 0`,
    contraction uniqueness for `|w_0| alpha beta / 4 < 1`, spherical-harmonic diagonal resolvent,
    impossibility of Hopf bifurcations without delays (`tau = 0`), small-coupling asymptotic
    stability region, exact fold line `(23)` and Cramer parametric Hopf curve `(24)`, and
    verbatim audit of the Section 3.1 spectrum intersection typo `sigma_p cap {-1}`. -/
def StatementTuringSpectrumBalancedKernelAndHopfCurves : Prop :=
  (∀ J₁ J₂ σ₁ σ₂ τ₀ c : ℝ, 0 < σ₁ → 0 < σ₂ →
    modeKernelG 0 J₁ J₂ σ₁ σ₂ τ₀ c 0 = (kernelBalanceW0 J₁ J₂ σ₁ σ₂ : ℂ) ∧
    (kernelBalanceW0 J₁ J₂ σ₁ σ₂ = 0 ↔
      J₂ = -J₁ * (((1 + Real.exp (-Real.pi / σ₁)) / ((1 / σ₁) ^ 2 + 1)) /
        ((1 + Real.exp (-Real.pi / σ₂)) / ((1 / σ₂) ^ 2 + 1)))) ∧
    (kernelBalanceW0 J₁ J₂ σ₁ σ₂ = 0 → J₁ ≠ 0 → J₁ * J₂ < 0)) ∧
  (∀ α β δ w₀ : ℝ, 0 < α → 0 < β →
    (w₀ = 0 → ∀ u : ℝ, (u = w₀ * sigmoidRate α β δ u ↔ u = 0)) ∧
    (|w₀| * (α * β / 4) < 1 →
      ∀ u₁ u₂ : ℝ, u₁ = w₀ * sigmoidRate α β δ u₁ → u₂ = w₀ * sigmoidRate α β δ u₂ → u₁ = u₂)) ∧
  (∀ (κ : ℂ) (Gn : ℂ → ℂ) (μ y : ℂ),
    charEqE κ Gn μ ≠ 0 →
    (∀ q : ℂ, charEqE κ Gn μ * q = y ↔ q = y / charEqE κ Gn μ) ∧
    (Gn 0 = 0 → resolventQ κ Gn 0 = 0)) ∧
  (∀ κ wn : ℝ, ∀ lam : ℂ,
    charEqE (κ : ℂ) (fun _ => (wn : ℂ)) lam = 0 →
    lam = ((-1 + κ * wn : ℝ) : ℂ) ∧ lam.im = 0 ∧
    ∀ ω : ℝ, ω ≠ 0 → charEqE (κ : ℂ) (fun _ => (wn : ℂ)) (Complex.I * (ω : ℂ)) ≠ 0) ∧
  (∀ (κ : ℂ) (Gn : ℂ → ℂ) (lam : ℂ),
    0 ≤ lam.re → ‖κ * Gn lam‖ < 1 → charEqE κ Gn lam ≠ 0) ∧
  (∀ (κ J₁ J₂ ω : ℝ) (h₁ h₂ : ℂ),
    (h₁.im = 0 → h₂.im = 0 →
      (charEqE (κ : ℂ) (fun _ => (J₁ : ℂ) * h₁ + (J₂ : ℂ) * h₂) 0 = 0 ↔
        κ * J₁ * h₁.re + κ * J₂ * h₂.re = 1)) ∧
    (hopfMatrixDet h₁ h₂ ≠ 0 →
      (charEqE (κ : ℂ) (fun _ => (J₁ : ℂ) * h₁ + (J₂ : ℂ) * h₂) (Complex.I * (ω : ℂ)) = 0 ↔
        κ * J₁ = hopfCurveKJ1 h₁ h₂ ω ∧ κ * J₂ = hopfCurveKJ2 h₁ h₂ ω))) ∧
  (∀ (σp : Set ℂ) (ω : ℝ), ω ≠ 0 → Complex.I * (ω : ℂ) ∈ σp →
    Complex.I * (ω : ℂ) ∉ σp ∩ {(-1 : ℂ)} ∧
    Complex.I * (ω : ℂ) ∈ σp ∪ {(-1 : ℂ)} ∧
    ((0 : ℂ) ∈ σp → (0 : ℂ) ∉ σp ∩ {(-1 : ℂ)}))

/-- Statement 4: Explicit spherical harmonics (`n in {0, 1, 2}`), exact conjugation symmetry `(A.3)`,
    pointwise quadratic product decompositions, exact `S^2` orthonormality `(A.4)` and quartic
    Gaunt integrals, first-principles derivation of all 5 normal-form coefficients (`g_{21}`,
    `gamma_0`, `g_{(3,1)}`, `g_{(3,2)}^{exact}`, `gamma_1`), and verbatim audit of the major
    Eq. `(C.14b)` erratum (`5 Q_0(0)` vs `5 Q_0(2 i omega_1)`) with balanced-kernel sign-flip
    counterexample, standing-wave consistency failure, and Appendix C.3 sign/index audits. -/
def StatementNormalFormCoefficientsGauntIntegralsAndC14bErratum : Prop :=
  (∀ θ φ : ℝ,
    Y1m1 θ φ = -star (Y1p1 θ φ) ∧
    Y2m1 θ φ = -star (Y2p1 θ φ) ∧
    Y2m2 θ φ = star (Y2p2 θ φ) ∧
    Y00 θ φ * Y00 θ φ = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ ∧
    Y1m1 θ φ * Y1m1 θ φ = ((Real.sqrt (3 / (10 * Real.pi)) : ℝ) : ℂ) * Y2m2 θ φ ∧
    Y1m1 θ φ * star (Y1m1 θ φ) =
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ -
      ((1 / (2 * Real.sqrt (5 * Real.pi)) : ℝ) : ℂ) * Y20 θ φ ∧
    Y10 θ φ * Y10 θ φ =
      ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * Y00 θ φ +
      ((1 / Real.sqrt (5 * Real.pi) : ℝ) : ℂ) * Y20 θ φ ∧
    Y10 θ φ * star (Y1p1 θ φ) =
      ((-(Real.sqrt (3 / (20 * Real.pi))) : ℝ) : ℂ) * Y2m1 θ φ ∧
    Y1p1 θ φ * Y1m1 θ φ =
      ((-(1 / (2 * Real.sqrt Real.pi)) : ℝ) : ℂ) * Y00 θ φ +
      ((1 / (2 * Real.sqrt (5 * Real.pi)) : ℝ) : ℂ) * Y20 θ φ) ∧
  (sphereInt (fun θ φ => Y00 θ φ * star (Y00 θ φ)) = 1 ∧
   sphereInt (fun θ φ => Y10 θ φ * star (Y10 θ φ)) = 1 ∧
   sphereInt (fun θ φ => Y1m1 θ φ * star (Y1m1 θ φ)) = 1 ∧
   sphereInt (fun θ φ => Y20 θ φ * star (Y20 θ φ)) = 1 ∧
   sphereInt (fun θ φ => Y2m1 θ φ * star (Y2m1 θ φ)) = 1 ∧
   sphereInt (fun θ φ => Y2m2 θ φ * star (Y2m2 θ φ)) = 1 ∧
   sphereInt (fun θ φ => Y10 θ φ * star (Y1p1 θ φ) * star (Y00 θ φ)) = 0 ∧
   sphereInt (fun θ φ => Y00 θ φ * Y00 θ φ * star (Y00 θ φ) * star (Y00 θ φ)) =
     1 / (4 * (Real.pi : ℂ)) ∧
   sphereInt (fun θ φ => Y00 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y00 θ φ)) =
     1 / (4 * (Real.pi : ℂ)) ∧
   sphereInt (fun θ φ => Y1m1 θ φ * Y1m1 θ φ * star (Y1m1 θ φ) * star (Y1m1 θ φ)) =
     3 / (10 * (Real.pi : ℂ)) ∧
   sphereInt (fun θ φ => Y10 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y10 θ φ)) =
     9 / (20 * (Real.pi : ℂ)) ∧
   sphereInt (fun θ φ => Y10 θ φ * Y10 θ φ * star (Y1p1 θ φ) * star (Y1m1 θ φ)) =
     -(3 / (20 * (Real.pi : ℂ)))) ∧
  (∀ ω₀ ω₁ κ G₀p G₁p f₂ f₃ Q₀_0 Q₀_2i0 Q₀_2i1 Q₂_0 Q₂_2i1 Q₁_p Q₁_m Q₁_m2 : ℂ,
    let P₀ := nfPrefactor ω₀ κ G₀p
    let P₁ := nfPrefactor ω₁ κ G₁p
    P₀ * ((1 / 2 : ℂ) * f₃ * sphereInt (fun θ φ => Y00 θ φ * Y00 θ φ * star (Y00 θ φ) * star (Y00 θ φ)) +
      (1 / 2 : ℂ) * f₂ ^ 2 * (1 / (4 * (Real.pi : ℂ))) * Q₀_2i0 +
      f₂ ^ 2 * (1 / (4 * (Real.pi : ℂ))) * Q₀_0) =
        nfG21 ω₀ κ G₀p f₂ f₃ Q₀_0 Q₀_2i0 ∧
    P₀ * (f₃ * sphereInt (fun θ φ => Y00 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y00 θ φ)) +
      f₂ ^ 2 * (1 / (4 * (Real.pi : ℂ))) * (Q₀_0 + Q₁_p + Q₁_m)) =
        nfGamma0 ω₀ κ G₀p f₂ f₃ Q₀_0 Q₁_p Q₁_m ∧
    P₁ * (f₃ * sphereInt (fun θ φ => Y00 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y00 θ φ)) +
      f₂ ^ 2 * (1 / (4 * (Real.pi : ℂ))) * (Q₀_0 + Q₁_p + Q₁_m2)) =
        nfGamma1 ω₁ κ G₁p f₂ f₃ Q₀_0 Q₁_p Q₁_m2 ∧
    (1 / 2 : ℂ) * P₁ *
      (f₃ * sphereInt (fun θ φ => Y1m1 θ φ * Y1m1 θ φ * star (Y1m1 θ φ) * star (Y1m1 θ φ)) +
       f₂ ^ 2 * ((3 / (10 * (Real.pi : ℂ))) * Q₂_2i1 +
         2 * (1 / (4 * (Real.pi : ℂ))) * Q₀_0 + 2 * (1 / (20 * (Real.pi : ℂ))) * Q₂_0)) =
        nfG31 ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 ∧
    -(1 / 2 : ℂ) * P₁ *
      (f₃ * sphereInt (fun θ φ => Y10 θ φ * Y10 θ φ * star (Y1p1 θ φ) * star (Y1m1 θ φ)) +
       f₂ ^ 2 * (-(1 / (4 * (Real.pi : ℂ))) * Q₀_2i1 + (1 / (10 * (Real.pi : ℂ))) * Q₂_2i1 +
         2 * (-(3 / (20 * (Real.pi : ℂ)))) * Q₂_0)) =
        nfG32Exact ω₁ κ G₁p f₂ f₃ Q₀_2i1 Q₂_0 Q₂_2i1 ∧
    (1 / 2 : ℂ) * P₁ *
      (f₃ * sphereInt (fun θ φ => Y10 θ φ * Y10 θ φ * star (Y10 θ φ) * star (Y10 θ φ)) +
       f₂ ^ 2 * ((1 / (4 * (Real.pi : ℂ))) * Q₀_2i1 + (1 / (5 * (Real.pi : ℂ))) * Q₂_2i1 +
         2 * (1 / (4 * (Real.pi : ℂ))) * Q₀_0 + 2 * (1 / (5 * (Real.pi : ℂ))) * Q₂_0)) =
        nfStandingWaveCoeff ω₁ κ G₁p f₂ f₃ Q₀_0 Q₀_2i1 Q₂_0 Q₂_2i1 ∧
    nfG31 ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 + nfG32Exact ω₁ κ G₁p f₂ f₃ Q₀_2i1 Q₂_0 Q₂_2i1 =
      nfStandingWaveCoeff ω₁ κ G₁p f₂ f₃ Q₀_0 Q₀_2i1 Q₂_0 Q₂_2i1) ∧
  (∀ ω₁ κ G₁p f₂ f₃ Q₀_0 Q₀_2i1 Q₂_0 Q₂_2i1 : ℂ,
    nfG32Printed ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 - nfG32Exact ω₁ κ G₁p f₂ f₃ Q₀_2i1 Q₂_0 Q₂_2i1 =
      nfPrefactor ω₁ κ G₁p / (8 * (Real.pi : ℂ)) * f₂ ^ 2 * (Q₀_0 - Q₀_2i1) ∧
    (nfPrefactor ω₁ κ G₁p ≠ 0 →
      (nfG32Printed ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 = nfG32Exact ω₁ κ G₁p f₂ f₃ Q₀_2i1 Q₂_0 Q₂_2i1 ↔
        f₂ = 0 ∨ Q₀_0 = Q₀_2i1) ∧
      (f₂ ≠ 0 → Q₀_0 ≠ Q₀_2i1 →
        nfG31 ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 + nfG32Printed ω₁ κ G₁p f₂ f₃ Q₀_0 Q₂_0 Q₂_2i1 ≠
          nfStandingWaveCoeff ω₁ κ G₁p f₂ f₃ Q₀_0 Q₀_2i1 Q₂_0 Q₂_2i1))) ∧
  ((nfG32Exact 0 1 0 1 (1 / 3) (-1) 0 0).re < 0 ∧
   0 < (nfG32Printed 0 1 0 1 (1 / 3) 0 0 0).re ∧
   ((0 : ℤ) + 1 + (-1) = 0 ∧ (0 : ℤ) + 1 + 1 ≠ 0))

/-- Statement 5: Equivariant double-Hopf (`n_c = {0, 1}`) coordinate reduction `(39) -> (42)`,
    Cauchy-Schwarz cone `0 <= x_2 <= x_3`, Table 3 header erratum audit, boundary factorization
    and positive invariance, complete classification & exact Jacobian stability of all 6 equilibria
    `(i)–(vi)`, and the universal Gaunt no-go theorem at `f''(uhat) = 0` directly constraining
    the Section 7 open question on stable quasi-periodic mixed-mode waves. -/
def StatementDoubleHopfReductionEquilibriaStabilityAndQuasiPeriodicNoGo : Prop :=
  (∀ zm1 z0 zp1 : ℂ,
    0 ≤ ‖quadInvQ zm1 z0 zp1‖ ∧
    ‖quadInvQ zm1 z0 zp1‖ ≤ modeNormSq zm1 z0 zp1 ∧
    ‖quadInvQ zm1 0 0‖ = 0 ∧
    ‖quadInvQ 0 z0 0‖ = modeNormSq 0 z0 0) ∧
  (∀ (ρ₀ ρ₁ ω₀ ω₁ : ℝ) (a₁ a₂ b₁ b₂ b₃ w zm1 z0 zp1 : ℂ),
    let dw := dhWDot ρ₀ ω₀ a₁ a₂ w zm1 z0 zp1
    let dzm1 := dhZm1Dot ρ₁ ω₁ b₁ b₂ b₃ w zm1 z0 zp1
    let dz0 := dhZ0Dot ρ₁ ω₁ b₁ b₂ b₃ w zm1 z0 zp1
    let dzp1 := dhZp1Dot ρ₁ ω₁ b₁ b₂ b₃ w zm1 z0 zp1
    let Q := quadInvQ zm1 z0 zp1
    let dQ := 2 * z0 * dz0 - 2 * dzm1 * zp1 - 2 * zm1 * dzp1
    let x₁ := Complex.normSq w
    let x₂ := ‖Q‖
    let x₃ := modeNormSq zm1 z0 zp1
    2 * (star w * dw).re = redX1Dot ρ₀ a₁.re a₂.re x₁ x₃ ∧
    dQ = 2 * (((ρ₁ : ℂ) + Complex.I * (ω₁ : ℂ)) + (b₁ + b₂) * (x₃ : ℂ) + b₃ * (x₁ : ℂ)) * Q ∧
    2 * (star Q * dQ).re = 2 * x₂ * redX2Dot ρ₁ b₁.re b₂.re b₃.re x₁ x₂ x₃ ∧
    2 * (star zm1 * dzm1 + star z0 * dz0 + star zp1 * dzp1).re =
      redX3Dot ρ₁ b₁.re b₂.re b₃.re x₁ x₂ x₃) ∧
  (∀ (ρ₁ b₁t b₂t b₃t x₁ x₂ x₃ : ℝ),
    redX3Dot ρ₁ b₁t b₂t b₃t x₁ x₂ x₃ - redX2Dot ρ₁ b₁t b₂t b₃t x₁ x₂ x₃ =
      2 * (x₃ - x₂) * (ρ₁ + b₁t * x₃ - b₂t * x₂ + b₃t * x₁) ∧
    (0 < x₂ → 0 ≤ x₃ → b₂t ≠ 0 →
      redX2Dot ρ₁ b₁t b₂t b₃t x₁ x₂ x₃ = 0 →
      redX3Dot ρ₁ b₁t b₂t b₃t x₁ x₂ x₃ = 0 → x₂ = x₃)) ∧
  (∀ (ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t : ℝ),
    0 < ρ₀ → 0 < ρ₁ → a₁t < 0 → b₁t < 0 → b₁t + b₂t < 0 →
    (let x₁b := -ρ₀ / a₁t
     redX1Dot ρ₀ a₁t a₂t x₁b 0 = 0 ∧
     redX2Dot ρ₁ b₁t b₂t b₃t x₁b 0 0 = 0 ∧
     redX3Dot ρ₁ b₁t b₂t b₃t x₁b 0 0 = 0 ∧
     redJacobian ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t x₁b 0 0 0 0 = -2 * ρ₀ ∧
     redJacobian ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t x₁b 0 0 1 1 = 2 * (ρ₁ + b₃t * x₁b) ∧
     redJacobian ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t x₁b 0 0 2 2 = 2 * (ρ₁ + b₃t * x₁b)) ∧
    (let x₃t := -ρ₁ / b₁t
     redX1Dot ρ₀ a₁t a₂t 0 x₃t = 0 ∧
     redX2Dot ρ₁ b₁t b₂t b₃t 0 0 x₃t = 0 ∧
     redX3Dot ρ₁ b₁t b₂t b₃t 0 0 x₃t = 0 ∧
     redJacobian ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t 0 0 x₃t 0 0 = 2 * (ρ₀ + a₂t * x₃t) ∧
     redJacobian ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t 0 0 x₃t 1 1 = -2 * ρ₁ * b₂t / b₁t ∧
     redJacobian ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t 0 0 x₃t 2 2 = -2 * ρ₁ ∧
     (-2 * ρ₁ * b₂t / b₁t < 0 ↔ b₂t < 0)) ∧
    (let x₃s := -ρ₁ / (b₁t + b₂t)
     let Jsw := redJacobian ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t 0 x₃s x₃s
     redX1Dot ρ₀ a₁t a₂t 0 x₃s = 0 ∧
     redX2Dot ρ₁ b₁t b₂t b₃t 0 x₃s x₃s = 0 ∧
     redX3Dot ρ₁ b₁t b₂t b₃t 0 x₃s x₃s = 0 ∧
     Jsw.transpose.mulVec ![1, 0, 0] = (2 * (ρ₀ + a₂t * x₃s)) • ![1, 0, 0] ∧
     Jsw.mulVec ![0, 1, 1] = (-2 * ρ₁) • ![0, 1, 1] ∧
     Jsw.transpose.mulVec ![0, -1, 1] = (4 * ρ₁ * b₂t / (b₁t + b₂t)) • ![0, -1, 1] ∧
     (∀ lam : ℝ, (Jsw - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
       (2 * (ρ₀ + a₂t * x₃s) - lam) * (-2 * ρ₁ - lam) * (4 * ρ₁ * b₂t / (b₁t + b₂t) - lam)) ∧
     (4 * ρ₁ * b₂t / (b₁t + b₂t) < 0 ↔ 0 < b₂t)) ∧
    (∀ x₁q x₃q : ℝ, 0 < x₁q → 0 < x₃q →
      ρ₀ + a₁t * x₁q + a₂t * x₃q = 0 → ρ₁ + b₃t * x₁q + b₁t * x₃q = 0 →
      let Jtw := redJacobian ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t x₁q 0 x₃q
      Jtw 0 0 + Jtw 2 2 = 2 * (a₁t * x₁q + b₁t * x₃q) ∧
      Jtw 0 0 * Jtw 2 2 - Jtw 0 2 * Jtw 2 0 = 4 * x₁q * x₃q * deltaTW a₁t a₂t b₁t b₃t ∧
      Jtw 1 1 = 2 * b₂t * x₃q ∧
      (∀ lam : ℝ, (Jtw - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
        (2 * b₂t * x₃q - lam) *
          (lam ^ 2 - 2 * (a₁t * x₁q + b₁t * x₃q) * lam +
            4 * x₁q * x₃q * deltaTW a₁t a₂t b₁t b₃t))) ∧
    (∀ x₁m x₃m : ℝ, 0 < x₁m → 0 < x₃m →
      ρ₀ + a₁t * x₁m + a₂t * x₃m = 0 → ρ₁ + b₃t * x₁m + (b₁t + b₂t) * x₃m = 0 →
      let Jm := redJacobian ρ₀ ρ₁ a₁t a₂t b₁t b₂t b₃t x₁m x₃m x₃m
      Jm.transpose.mulVec ![0, -1, 1] = (-4 * b₂t * x₃m) • ![0, -1, 1] ∧
      (∀ lam : ℝ, (Jm - lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
        (-4 * b₂t * x₃m - lam) *
          (lam ^ 2 - 2 * (a₁t * x₁m + (b₁t + b₂t) * x₃m) * lam +
            4 * x₁m * x₃m * deltaSW a₁t a₂t b₁t b₂t b₃t)))) ∧
  (∀ ω₀ ω₁ κ G₀p G₁p f₃ Q₀_0 Q₀_2i0 Q₀_2i1 Q₂_0 Q₂_2i1 Q₁_p Q₁_m Q₁_m2 : ℂ,
    let a₁ := nfG21 ω₀ κ G₀p 0 f₃ Q₀_0 Q₀_2i0
    let a₂ := nfGamma0 ω₀ κ G₀p 0 f₃ Q₀_0 Q₁_p Q₁_m
    let b₁ := nfG31 ω₁ κ G₁p 0 f₃ Q₀_0 Q₂_0 Q₂_2i1
    let b₂ := nfG32Exact ω₁ κ G₁p 0 f₃ Q₀_2i1 Q₂_0 Q₂_2i1
    let b₃ := nfGamma1 ω₁ κ G₁p 0 f₃ Q₀_0 Q₁_p Q₁_m2
    a₂ = 2 * a₁ ∧ b₂ = (1 / 2 : ℂ) * b₁ ∧ b₃ = (5 / 3 : ℂ) * b₁ ∧
    (a₁.re < 0 → b₁.re < 0 →
      b₂.re < 0 ∧
      deltaTW a₁.re a₂.re b₁.re b₃.re = -(7 / 3 : ℝ) * a₁.re * b₁.re ∧
      deltaTW a₁.re a₂.re b₁.re b₃.re < 0 ∧
      deltaSW a₁.re a₂.re b₁.re b₂.re b₃.re = -(11 / 6 : ℝ) * a₁.re * b₁.re ∧
      deltaSW a₁.re a₂.re b₁.re b₂.re b₃.re < 0 ∧
      ∀ ρ₀ ρ₁ : ℝ, 0 < ρ₀ → 0 < ρ₁ →
        (1 / 2 : ℝ) * (b₁.re / a₁.re) * ρ₀ < ρ₁ →
        ρ₁ < (5 / 3 : ℝ) * (b₁.re / a₁.re) * ρ₀ →
        2 * (ρ₁ + b₃.re * (-ρ₀ / a₁.re)) < 0 ∧
        2 * (ρ₀ + a₂.re * (-ρ₁ / b₁.re)) < 0 ∧
        -2 * ρ₁ * b₂.re / b₁.re < 0))

theorem nonvacuous :
    ∃ (α β δ J₁ J₂ σ₁ σ₂ : ℝ),
      0 < α ∧ 0 < β ∧ 0 < σ₂ ∧ σ₂ < σ₁ ∧ J₁ * J₂ < 0 ∧
      sigmoidRate α β δ δ = α / 2 ∧
      sigmoidDeriv1 α β δ δ = α * β / 4 ∧
      sigmoidDeriv3 α β δ δ = -(α * β ^ 3 / 8) ∧
      deltaTW (-1) (-2) (-1) (-(5 / 3 : ℝ)) = -(7 / 3 : ℝ) ∧
      deltaSW (-1) (-2) (-1) (-(1 / 2 : ℝ)) (-(5 / 3 : ℝ)) = -(11 / 6 : ℝ) := by
  refine ⟨1, 4, 0, 1, -2, 1, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold sigmoidRate; norm_num
  · unfold sigmoidDeriv1 sigmoidBase; norm_num
  · unfold sigmoidDeriv3 sigmoidBase; norm_num
  · unfold deltaTW; norm_num
  · unfold deltaSW; norm_num

end BioProblems.SphericalBrainNunezWaves
