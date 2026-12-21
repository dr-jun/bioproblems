import Mathlib

/-!
# State-Dependent Delay Differential Equation for Hematopoietic Stem Cell Maturation: Transcritical Bifurcation, Stability Boundary Monotonicity & Singularity Audit

Source: Getto P, Gyllenberg M, Nakata Y, Scarabel F (2019),
*Stability analysis of a state-dependent delay differential equation for cell maturation:
analytical and numerical methods*,
*Journal of Mathematical Biology* **79**, 281–328,
`DOI:10.1007/s00285-019-01357-0` (`PMC6598990`, `PMID:31004216`).

We formalize three core analytical theorem groups from Sections 4–5 of Getto et al. (2019),
plus a formal sign-erratum audit of a published right-limit formula in Section 5.2:

1. **Transcritical Bifurcation & Regulated-Division Reduction (Lemma 4.1, Cor. 4.2, Lemma 4.5(e),
   Eq. 4.10)** (`TargetTranscriticalAndScaledCharacteristic`):
   - Trivial equilibrium characteristic equation `(z - q₀)(z + μ) = 0` has roots `{q₀, -μ}`,
     giving local asymptotic stability iff `q₀ < 0` (`μ > 0`);
   - Under regulated division `d_w(v) = p / (1 + k_p v)` and `q(v) = (2a - 1) d_w(v) - μ_w`
     (`a > 1/2, p, k_p, μ_w > 0`), a unique positive equilibrium `v* > 0` exists iff
     `p > μ_w / (2a - 1)` (Eq. 4.10), with exact logarithmic derivative reduction
     `-(d_w'(v*) / d_w(v*)) · v* = 1 - μ_w / ((2a - 1) p) = r(p) ∈ (0, 1)` yielding Eq. (4.9).
2. **Imaginary-Axis Hopf Parametrization & Determinant Identity (Lemmas 5.1, 5.2, 5.3, Eqs. 5.2–5.3)**
   (`TargetImaginaryAxisHopfParametrizationAndDet`):
   For `r m (λ + η) e^{-λ} + λ² + m λ = 0` at `λ = i ω`, with `f_η(ω) = η sin ω - ω cos ω` and
   `g_η(ω) = ω sin ω + η cos ω`:
   - Exact Pythagorean identity `f_η(ω)² + g_η(ω)² = η² + ω²` and exact derivative relations
     `f_η'(ω) = g_η(ω) - cos ω`, `g_η'(ω) = -f_η(ω) + sin ω`;
   - Unique solution `(m, r) = (ω f_η(ω) / g_η(ω), ω / f_η(ω))` of `H₁(m, r, ω) = H₂(m, r, ω) = 0`
     whenever `ω > 0, m ≠ 0, f_η(ω) ≠ 0, g_η(ω) ≠ 0`;
   - Exact Lemma 5.3 crossing determinant `det(∂(H₁, H₂)/∂(m, r)) = -ω m g_η(ω) < 0` in the
     positive-quadrant branch (`ω > 0, m > 0, g_η(ω) > 0`).
3. **Stability Boundary Monotonicity (Lemma 5.4), `η = π²/4` Turning Threshold (Lemma 5.5) &
   Published Right-Limit Sign Audit (Sec. 5.2)** (`TargetStabilityBoundaryMonotonicityAndAudit`):
   - Exact derivatives `m'(ω) = (ω (ω² + η² - η) + f_η(ω) g_η(ω)) / g_η(ω)²` and
     `r'(ω) = ((η - ω²) sin ω - η ω cos ω) / f_η(ω)²`;
   - Complete proof of Lemma 5.4: for ALL `η > 0` and ALL `ω ∈ (0, π)` with `f_η(ω) > 0` and
     `g_η(ω) > 0`, `m'(ω) > 0` strictly;
   - Exact Lemma 5.5 midpoint threshold at `ω = π/2`: `r'(π/2) = (η - π²/4) / η²`, changing sign
     precisely at `η = π²/4`;
   - Exact sign audit of Section 5.2's printed `(m, r)(ω₂⁺) = (+∞, r(ω₂))` for `0 < η < 1`: for any
     `ω ∈ (π/2, π)` with `f_η(ω) > 0` and `g_η(ω) < 0` (immediately to the right of the zero `ω₂`
     of `g_η`), `m(ω) < 0`, proving `m(ω₂⁺) = -∞` rather than `+∞`.
-/

noncomputable section

namespace BioProblems.Statements.StateDependentCellMaturationDDE

/-- Auxiliary trigonometric functions `f_η(ω)` and `g_η(ω)` from Lemma 5.2. -/
def fEta (eta w : ℝ) : ℝ :=
  eta * Real.sin w - w * Real.cos w

def gEta (eta w : ℝ) : ℝ :=
  w * Real.sin w + eta * Real.cos w

/-- Stability boundary curve `(m(ω), r(ω))` from Eqs. (5.2)–(5.3). -/
def mCurve (eta w : ℝ) : ℝ :=
  w * fEta eta w / gEta eta w

def rCurve (eta w : ℝ) : ℝ :=
  w / fEta eta w

/-- Exact derivative formulas for `m(ω)` and `r(ω)`. -/
def mCurveDeriv (eta w : ℝ) : ℝ :=
  (w * (w ^ 2 + eta ^ 2 - eta) + fEta eta w * gEta eta w) / gEta eta w ^ 2

def rCurveDeriv (eta w : ℝ) : ℝ :=
  ((eta - w ^ 2) * Real.sin w - eta * w * Real.cos w) / fEta eta w ^ 2

/-- Real and imaginary parts of Eq. (5.1) on the imaginary axis `λ = i ω` (`ν = 0`). -/
def H1Imag (eta m r w : ℝ) : ℝ :=
  -(w ^ 2) + m * r * gEta eta w

def H2Imag (eta m r w : ℝ) : ℝ :=
  m * w - m * r * fEta eta w

/-- Crossing Jacobian determinant `det (∂(H₁, H₂)/∂(m, r))` at `ν = 0` (Lemma 5.3). -/
def hopfDet (eta m r w : ℝ) : ℝ :=
  let dH1_dm := r * gEta eta w
  let dH1_dr := m * gEta eta w
  let dH2_dm := w - r * fEta eta w
  let dH2_dr := -(m * fEta eta w)
  dH1_dm * dH2_dr - dH1_dr * dH2_dm

/-- Regulated stem-cell division rate `d_w(v)` and net growth rate `q(v)` (Table 1 & Lemma 4.5(e)). -/
def divRate (p kp v : ℝ) : ℝ :=
  p / (1 + kp * v)

def divRateDeriv (p kp v : ℝ) : ℝ :=
  -(p * kp) / (1 + kp * v) ^ 2

def netGrowth (a p kp muw v : ℝ) : ℝ :=
  (2 * a - 1) * divRate p kp v - muw

/-- Target 1: Transcritical bifurcation (Cor. 4.2, Eq. 4.10) & Lemma 4.5(d)→(e) scaling reduction. -/
def TargetTranscriticalAndScaledCharacteristic : Prop :=
  (∀ q0 mu : ℝ, 0 < mu →
    (∀ z : ℝ, (z - q0) * (z + mu) = 0 ↔ z = q0 ∨ z = -mu) ∧
    ((∀ z : ℝ, (z - q0) * (z + mu) = 0 → z < 0) ↔ q0 < 0)) ∧
  (∀ a p kp muw : ℝ, 1 / 2 < a → 0 < p → 0 < kp → 0 < muw →
    (0 < netGrowth a p kp muw 0 ↔ muw / (2 * a - 1) < p) ∧
    (muw / (2 * a - 1) < p →
      let vStar := ((2 * a - 1) * p / muw - 1) / kp
      let rParam := 1 - muw / ((2 * a - 1) * p)
      0 < vStar ∧
      netGrowth a p kp muw vStar = 0 ∧
      (∀ v : ℝ, 0 < v → netGrowth a p kp muw v = 0 → v = vStar) ∧
      0 < rParam ∧ rParam < 1 ∧
      -(divRateDeriv p kp vStar / divRate p kp vStar) * vStar = rParam))

/-- Target 2: Pythagorean/derivative identities, Eqs. (5.2)–(5.3) uniqueness & Lemma 5.3 determinant. -/
def TargetImaginaryAxisHopfParametrizationAndDet : Prop :=
  (∀ eta w : ℝ,
    fEta eta w ^ 2 + gEta eta w ^ 2 = eta ^ 2 + w ^ 2 ∧
    HasDerivAt (fEta eta) (gEta eta w - Real.cos w) w ∧
    HasDerivAt (gEta eta) (-(fEta eta w) + Real.sin w) w) ∧
  (∀ eta m r w : ℝ, 0 < w → m ≠ 0 → fEta eta w ≠ 0 → gEta eta w ≠ 0 →
    ((H1Imag eta m r w = 0 ∧ H2Imag eta m r w = 0) ↔
      (m = mCurve eta w ∧ r = rCurve eta w))) ∧
  (∀ eta m r w : ℝ,
    hopfDet eta m r w = -(w * m * gEta eta w)) ∧
  (∀ eta m r w : ℝ, 0 < w → 0 < m → 0 < gEta eta w →
    hopfDet eta m r w < 0)

/-- Target 3: Lemma 5.4 strict monotonicity `m'(ω) > 0`, Lemma 5.5 `π²/4` threshold & Sec. 5.2 sign audit. -/
def TargetStabilityBoundaryMonotonicityAndAudit : Prop :=
  -- Exact derivatives of m(ω) and r(ω)
  (∀ eta w : ℝ, gEta eta w ≠ 0 → HasDerivAt (mCurve eta) (mCurveDeriv eta w) w) ∧
  (∀ eta w : ℝ, fEta eta w ≠ 0 → HasDerivAt (rCurve eta) (rCurveDeriv eta w) w) ∧
  -- Lemma 5.4: m'(ω) > 0 for ALL η > 0 and ω ∈ (0, π) with f_η(ω) > 0 and g_η(ω) > 0
  (∀ eta w : ℝ, 0 < eta → 0 < w → w < Real.pi → 0 < fEta eta w → 0 < gEta eta w →
    0 < mCurveDeriv eta w) ∧
  -- Lemma 5.5 exact threshold at ω = π/2: r'(π/2) = (η - π²/4) / η²
  (∀ eta : ℝ, 0 < eta →
    fEta eta (Real.pi / 2) = eta ∧
    rCurve eta (Real.pi / 2) = Real.pi / (2 * eta) ∧
    rCurveDeriv eta (Real.pi / 2) = (eta - Real.pi ^ 2 / 4) / eta ^ 2 ∧
    (rCurveDeriv eta (Real.pi / 2) < 0 ↔ eta < Real.pi ^ 2 / 4) ∧
    (rCurveDeriv eta (Real.pi / 2) = 0 ↔ eta = Real.pi ^ 2 / 4) ∧
    (0 < rCurveDeriv eta (Real.pi / 2) ↔ Real.pi ^ 2 / 4 < eta)) ∧
  -- Sec. 5.2 published right-limit sign audit: right of ω₂ (where g_η < 0, f_η > 0), m(ω) < 0 (so m(ω₂⁺) = -∞, not +∞)
  (∀ eta w : ℝ, 0 < w → 0 < fEta eta w → gEta eta w < 0 → mCurve eta w < 0)

/-- Non-vacuity witness using the paper's benchmark parameters `a = 0.9, μ_w = 1, p = 2 > 1.25, η = 1/2`. -/
theorem nonvacuous :
    ∃ a p kp muw eta w : ℝ,
      1 / 2 < a ∧ 0 < p ∧ 0 < kp ∧ 0 < muw ∧ muw / (2 * a - 1) < p ∧
      0 < eta ∧ eta < 1 ∧ 0 < w ∧ w < Real.pi ∧
      0 < fEta eta w ∧ 0 < gEta eta w := by
  refine ⟨9 / 10, 2, 1, 1, 1 / 2, Real.pi / 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try norm_num
  · linarith [Real.pi_pos]
  · linarith [Real.pi_pos]
  · unfold fEta
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · unfold gEta
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
    linarith [Real.pi_pos]

/- (2.1)–(2.8), Sections 3–5, 4.10, Lemma 5.5, Discussion, original H3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC6598990.1/PMC6598990.1.xml -/

noncomputable def crossingReal (t : ℝ) := (1+2*t)/((1-t)^2+(2+t)^2)

end BioProblems.Statements.StateDependentCellMaturationDDE
