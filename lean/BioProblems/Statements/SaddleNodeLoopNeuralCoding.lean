import Mathlib

/-!
# Qualitative Changes in Spike-Based Neural Coding and Synchronization at the Saddle-Node Loop Bifurcation

Formal specification for Janina Hesse, Jan-Hendrik Schleimer, and Susanne Schreiber (2016/2017),
Phys. Rev. E 95:052203 (DOI:10.1103/PhysRevE.95.052203), arXiv:1606.07398 (q-bio.NC).
Encodes the SNIC parabolic normal form dx/dt = s + x^2 and time-reversal symmetry (L1142-L1161),
the exact adjoint PRC solution Z_SNIC(t) = c * cos^2(sqrt(s)*t) with reflection symmetry and
peak at t = 0 (L1156-L1176), weakly coupled phase-oscillator odd interaction Q_odd and locking
bounds (L758-L771), noise-induced reliability Lyapunov exponent non-positivity (L720-L731),
and Wang-Buzsaki gating invariance and m_infinity algebraic equivalence (L1094-L1116).
-/

namespace BioProblems.SaddleNodeLoopNeuralCoding

/-- SNIC parabolic normal-form trajectory x(t) = sqrt(s) * tan(sqrt(s) * t) (L1142). -/
noncomputable def snicOrbit (s t : ℝ) : ℝ :=
  Real.sqrt s * Real.tan (Real.sqrt s * t)

/-- SNIC adjoint phase response curve Z_SNIC(t) = c * cos^2(sqrt(s) * t) (L1156-L1163). -/
noncomputable def snicPRC (s c t : ℝ) : ℝ :=
  c * (Real.cos (Real.sqrt s * t)) ^ 2

/-- Odd interaction function Q_odd(psi) = Q(psi) - Q(-psi) of coupled oscillators (L769). -/
def oddInteraction (Q : ℝ → ℝ) (psi : ℝ) : ℝ :=
  Q psi - Q (-psi)

/-- Discrete reliability Lyapunov exponent lambda = -eps^2 * sum_k w_k * (z'_k)^2 (L729). -/
def discreteLyapunov (eps : ℝ) {N : ℕ} (w zp : Fin N → ℝ) : ℝ :=
  -(eps ^ 2) * ∑ k : Fin N, w k * (zp k) ^ 2

/-- Wang-Buzsaki gating dynamics rhs 5 * (alpha * (1 - g) - beta * g) (L1095-L1096). -/
def wbGatingRhs (alpha beta g : ℝ) : ℝ :=
  5 * (alpha * (1 - g) - beta * g)

/-- Verbatim printed m_infinity form in L1111-L1112: u / (u - beta_raw) where u < 0, beta_raw > 0. -/
noncomputable def wbMInfPrinted (u betaRaw : ℝ) : ℝ :=
  u / (u - betaRaw)

/-- Standard positive-rate form (-0.1 * u) / (-0.1 * u + 0.1 * beta_raw). -/
noncomputable def wbMInfStandard (u betaRaw : ℝ) : ℝ :=
  (-(1 / 10 : ℝ) * u) / (-(1 / 10 : ℝ) * u + (1 / 10 : ℝ) * betaRaw)

/-- Statement 1: SNIC normal form dx/dt = s + x^2 exact solution, point symmetry x(-t) = -x(t),
    antisymmetric Jacobian J(x) = 2x, and exact Type-I firing frequency f(s) = sqrt(s)/pi (L1142-L1161). -/
def StatementSNICNormalForm : Prop :=
  ∀ s t : ℝ, 0 < s → Real.cos (Real.sqrt s * t) ≠ 0 →
    deriv (snicOrbit s) t = s + (snicOrbit s t) ^ 2 ∧
    snicOrbit s (-t) = -snicOrbit s t ∧
    (2 * (-snicOrbit s t) = -(2 * snicOrbit s t)) ∧
    (Real.pi / Real.sqrt s) * (Real.sqrt s / Real.pi) = 1

/-- Statement 2: Adjoint equation dZ/dt = -2*x(t)*Z solved by Z_SNIC(t) = c*cos^2(sqrt(s)*t),
    positivity (Type-I), reflection symmetry Z(-t) = Z(t), and global maximum at t = 0 (L1156-L1176). -/
def StatementSNICAdjointPRC : Prop :=
  ∀ s c t : ℝ, 0 < s → 0 < c → Real.cos (Real.sqrt s * t) ≠ 0 →
    deriv (snicPRC s c) t = -2 * snicOrbit s t * snicPRC s c t ∧
    0 < snicPRC s c t ∧
    snicPRC s c (-t) = snicPRC s c t ∧
    snicPRC s c t ≤ snicPRC s c 0 ∧
    snicPRC s c 0 = c

/-- Statement 3: Phase-difference dynamics oddness Q_odd(-psi) = -Q_odd(psi), exact zero at synchrony,
    and frequency-detuning locking bound |Delta f| <= M (L758-L771). -/
def StatementPhaseLockingOddInteraction : Prop :=
  ∀ (Q : ℝ → ℝ) (psi df M : ℝ),
    oddInteraction Q (-psi) = -oddInteraction Q psi ∧
    oddInteraction Q 0 = 0 ∧
    ((∀ x, |oddInteraction Q x| ≤ M) → df + oddInteraction Q psi = 0 → |df| ≤ M)

/-- Statement 4: Noise-induced reliability Lyapunov exponent non-positivity, strict stability
    under nonzero noise and non-constant PRC, and quadratic noise scaling (L720-L731). -/
def StatementReliabilityLyapunov : Prop :=
  ∀ {N : ℕ} (eps c : ℝ) (w zp : Fin N → ℝ),
    (∀ k, 0 ≤ w k) →
    discreteLyapunov eps w zp ≤ 0 ∧
    ((eps ≠ 0 ∧ ∃ k, 0 < w k ∧ zp k ≠ 0) → discreteLyapunov eps w zp < 0) ∧
    discreteLyapunov (c * eps) w zp = c ^ 2 * discreteLyapunov eps w zp

/-- Statement 5: Wang-Buzsaki gating invariance on [0, 1], unique steady state in (0, 1),
    and exact algebraic equivalence of L1111-L1112 m_infinity in (0, 1) (L1094-L1116). -/
def StatementWangBuzsakiGating : Prop :=
  (∀ alpha beta g : ℝ, 0 < alpha → 0 < beta →
    let gInf := alpha / (alpha + beta)
    0 < gInf ∧ gInf < 1 ∧
    0 < wbGatingRhs alpha beta 0 ∧
    wbGatingRhs alpha beta 1 < 0 ∧
    (wbGatingRhs alpha beta g = 0 ↔ g = gInf)) ∧
  (∀ u betaRaw : ℝ, u < 0 → 0 < betaRaw →
    wbMInfPrinted u betaRaw = wbMInfStandard u betaRaw ∧
    0 < wbMInfPrinted u betaRaw ∧
    wbMInfPrinted u betaRaw < 1)

theorem nonvacuous :
    ∃ s c : ℝ, 0 < s ∧ 0 < c ∧ snicPRC s c 0 = c :=
  ⟨1, 1, one_pos, one_pos, by unfold snicPRC; simp⟩

end BioProblems.SaddleNodeLoopNeuralCoding
