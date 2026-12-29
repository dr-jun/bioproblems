import Mathlib

/-!
# Noise-Induced Stabilization in a Chemical Reaction Network Without Boundary Effects

Formal specification for Andrea Agazzi and Lucie Laurence (2025),
arXiv:2506.12163 (math.PR, q-bio.MN).
Encodes the two-species mass-action CRN (Intro.tex L20-L56):
  3 S1 + 2 S2 -> 5 S1 + S2,  2 S1 + 3 S2 -> S1 + 5 S2,
  4 S1 -> 0,  4 S2 -> 0 -> S1 + S2.
Formalizes diagonal invariance and deterministic finite-time blowup comparison above x = 4
(Remark r:det, L46-L56), off-diagonal quartic dissipation outside the parabola x2^2 <= x1,
CTMC falling-factorial propensities with zero antisymmetric mean drift and positive variance
on the diagonal (L27-L42), and existence of two positive diagonal equilibria with unstable
upper equilibrium in (3, 4).
-/

namespace BioProblems.NoiseInducedCRNStabilization

/-- Deterministic mass-action ODE drift for species S1 and S2 (Intro.tex L50-L51). -/
def drift1 (x1 x2 : ℝ) : ℝ :=
  2 * x1 ^ 3 * x2 ^ 2 - x1 ^ 2 * x2 ^ 3 - 4 * x1 ^ 4 + 1

def drift2 (x1 x2 : ℝ) : ℝ :=
  -(x1 ^ 3 * x2 ^ 2) + 2 * x1 ^ 2 * x2 ^ 3 - 4 * x2 ^ 4 + 1

/-- Diagonal restriction polynomial p(x) = x^5 - 4 * x^4 + 1 (L55). -/
def diagPoly (x : ℝ) : ℝ :=
  x ^ 5 - 4 * x ^ 4 + 1

/-- Explicit Riccati comparison blowup solution y(t) = x0 / (1 - c * x0 * t). -/
noncomputable def blowupRef (x0 c t : ℝ) : ℝ :=
  x0 / (1 - c * x0 * t)

/-- Falling factorial y^(p) = y * (y - 1) * ... * (y - p + 1) on N (L38-L42). -/
def fallFact (y : ℕ) : ℕ → ℕ
  | 0 => 1
  | p + 1 => (y - p) * fallFact y p

/-- CTMC propensity rates from Eq. (QMatrix) (L29-L33). -/
def rateQ1 (x1 x2 : ℕ) : ℕ := fallFact x1 3 * fallFact x2 2
def rateQ2 (x1 x2 : ℕ) : ℕ := fallFact x1 2 * fallFact x2 3
def rateD1 (x1 : ℕ) : ℕ := fallFact x1 4
def rateD2 (x2 : ℕ) : ℕ := fallFact x2 4

/-- Statement 1: Diagonal invariance drift1(x,x) = drift2(x,x) = diagPoly(x),
    strict positivity diagPoly(x) > 1 above x = 4, and quadratic lower bound (L48-L56). -/
def StatementDiagonalInvarianceAndSuperlinearDrift : Prop :=
  (∀ x : ℝ, drift1 x x = diagPoly x ∧ drift2 x x = diagPoly x) ∧
  (∀ x : ℝ, 4 < x →
    1 < diagPoly x ∧ (x - 4) * x ^ 4 < diagPoly x)

/-- Statement 2: Explicit finite-time blowup comparison y(t) = x0/(1 - c*x0*t) solves dy/dt = c*y^2
    and strictly underestimates diagPoly(y(t)) for all t in [0, 1/(c*x0)) (L55-L56). -/
def StatementExplicitBlowupComparison : Prop :=
  ∀ x0 t : ℝ, 4 < x0 →
    let c := (x0 - 4) * x0 ^ 2
    0 ≤ t → t < 1 / (c * x0) →
    0 < c ∧
    x0 ≤ blowupRef x0 c t ∧
    deriv (blowupRef x0 c) t = c * (blowupRef x0 c t) ^ 2 ∧
    c * (blowupRef x0 c t) ^ 2 < diagPoly (blowupRef x0 c t)

/-- Statement 3: Off-diagonal quartic sink dominates quintic growth outside the parabola x2^2 <= x1:
    for x1 >= 1 and 0 <= x2 with x2^2 <= x1, drift1(x1, x2) <= -2 * x1^4 + 1 < 0. -/
def StatementOffDiagonalQuarticDissipation : Prop :=
  ∀ x1 x2 : ℝ, 1 ≤ x1 → 0 ≤ x2 → x2 ^ 2 ≤ x1 →
    drift1 x1 x2 ≤ -2 * x1 ^ 4 + 1 ∧ drift1 x1 x2 < 0

/-- Statement 4: CTMC diagonal symmetry of jumping rates (zero expected antisymmetric drift
    E[Delta(X1 - X2)] = 0 and strictly positive antisymmetric jump variance for k >= 3) (L29-L42). -/
def StatementCTMCDiagonalSymmetryAndVariance : Prop :=
  (∀ k : ℕ, rateQ1 k k = rateQ2 k k ∧ rateD1 k = rateD2 k) ∧
  (∀ k : ℕ, 3 ≤ k → 0 < rateQ1 k k) ∧
  (∀ k : ℕ,
    let q := (rateQ1 k k : ℤ)
    let d := (rateD1 k : ℤ)
    (3 * q + (-3) * q + (-4) * d + 4 * d + 0 * (1 : ℤ)) = 0 ∧
    (9 * q + 9 * q + 16 * d + 16 * d) = 18 * q + 32 * d ∧
    (3 ≤ k → 0 < 18 * q + 32 * d))

/-- Statement 5: Existence of two positive diagonal equilibria in (0, 1) and (3, 4),
    with strictly positive slope diagPoly'(x) > 0 on (16/5, infinity) (L55). -/
def StatementDiagonalEquilibria : Prop :=
  (∃ r1 : ℝ, 0 < r1 ∧ r1 < 1 ∧ diagPoly r1 = 0) ∧
  (∃ r2 : ℝ, 3 < r2 ∧ r2 < 4 ∧ diagPoly r2 = 0) ∧
  (∀ x : ℝ, 16 / 5 < x → 0 < deriv diagPoly x)

theorem nonvacuous :
    ∃ x : ℝ, 4 < x ∧ 1 < diagPoly x := by
  refine ⟨5, by norm_num, ?_⟩
  unfold diagPoly
  norm_num

end BioProblems.NoiseInducedCRNStabilization
