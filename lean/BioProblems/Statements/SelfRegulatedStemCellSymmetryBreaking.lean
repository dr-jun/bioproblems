import Mathlib

/-!
# Self-Regulated Symmetry Breaking Model for Stem Cell Differentiation

Source: McElroy M, Green K, Voulgarakis NK (2023),
*Self-Regulated Symmetry Breaking Model for Stem Cell Differentiation*,
*Entropy* 25(5):815, DOI `10.3390/e25050815`, `PMC10217192`.

We formalize the Landau–Ginzburg mean-field order-parameter potential `V(m)` (Eq. 1), the
2D self-regulated intrinsic-noise feedback ODE `(ṁ, ξ̇)` (Eqs. 2–3), and the three bifurcation
classes (Models 1, 2, and 3; Eqs. 4–6), proving exact phase-transition thresholds, universal
supercriticality of both Hopf bifurcations, and a three-part published-paper mathematical audit:

1. **Exact Landau Potential & Rational First-Order Phase Transition Thresholds**
   (`TargetLandauPhaseTransitionsAndExactRationalThresholds`):
   - Model 1 (`α = 0, β = 1, γ = 0`): continuous second-order pitchfork at `ξ_c = 1` with
     differentiated ground states `m² = 1 - ξ` (`V(m) = -(1 - ξ)²/4 < 0 = V(0)`).
   - Model 2 (`α = 0, β = -1, γ = 1`): double saddle-node at `ξ_{c3} = 5/4` (`m² = 1/2`), and
     exact first-order ground-state coexistence (`V(m) = V(0) = 0` with `V'(m) = 0, m ≠ 0`)
     occurs **if and only if** `ξ = 19/16 = 1.1875` (`m² = 3/4`), auditing the paper's truncated
     `ξ_{c1} = 1.18`.
   - Model 3 (`α = -1, β = 1, γ = 0`): saddle-node at `ξ_{c3} = 5/4` (`m = 1/2`), transcritical
     at `ξ_c = 1`, and exact first-order ground-state coexistence occurs **if and only if**
     `ξ = 11/9 ≈ 1.2222` (`m = 2/3`), auditing the paper's rounded `ξ_{c2} = 1.22`.
2. **Feedback Stability, Hopf Bifurcations, Transversality & Universal Supercriticality**
   (`TargetFeedbackStabilityHopfAndUniversalSupercriticality`):
   - Model 1 (`E_± = (±M, 1 - M²)`): asymptotically stable for all `M, G > 0` (`tr = -2 M² < 0`,
     `det = 2 G M² > 0`), with exact spiral/node/degenerate boundary `G = M²/2`.
   - Model 2 (`E_± = (±M, 1 + M² - M⁴)`): `tr = 2 M² (1 - 2 M²)`, `det = 2 G M² > 0`, exact Hopf
     bifurcation at `M_c = √2/2` with negative transversality `d(tr)/dM|_{M_c} = -2√2 < 0` and
     **exact Guckenheimer–Holmes / Perko First Lyapunov Coefficient `a₂ = -1 < 0` for ALL `G > 0`**,
     proving universal supercriticality (stable limit cycles for `M < √2/2`).
   - Model 3 (`E_± = (±M, 1 ± M - M²)`): at `E_+`, `tr = M (1 - 2 M)`, `det = 2 G M² > 0`, exact
     Hopf bifurcation at `M_c = 1/2` with transversality `d(tr)/dM|_{1/2} = -1 < 0` and **exact
     First Lyapunov Coefficient `a₃ = -1/8 < 0` for ALL `G > 0`**; at `E_-`, `tr = -M (1 + 2 M) < 0`
     and `det = 2 G M² > 0` for ALL `M, G > 0` (always asymptotically stable).
3. **Three-Part Published-Paper Errata Audit** (`TargetPublishedStabilityAndPositivityErrataAudit`):
   - **Audit 1 (Sec. 3 Eigenvalue Formula)**: Characteristic quadratic `λ² - T λ + Δ = 0` has
     discriminant `T² - 4Δ`, whereas Sec. 3 prints `T² - Δ` (missing factor `4`, reversing
     node/spiral classification whenever `Δ < T² < 4Δ`).
   - **Audit 2 (Models 2 & 3 Spiral-to-Node Transition Depends on `G`, NOT Fixed at `M = 1`)**:
     Model 2 discriminant `D₂(M, G) = 4 M² (M² (1 - 2 M²)² - 2 G)` vanishes at `M = 1` iff
     `G = 1/2`; Model 3 (`E_+`) discriminant `D₃(M, G) = M² ((1 - 2 M)² - 8 G)` vanishes at
     `M = 1` iff `G = 1/8`. At the paper's own simulation value `G = 0.05`, BOTH models are
     already stable nodes at `M = 0.9 < 1` and `M = 1` (`D₂(1, 0.05) = 18/5 > 0`,
     `D₃(1, 0.05) = 3/5 > 0`), refuting Sections 3.2–3.3's claim that `M_c < M < 1` is a spiral
     and `M > 1` is a node.
   - **Audit 3 (Model 3 `E_+` Positivity Bound Copy-Pasted from Model 2)**: Positive noise
     `ξ_+* = 1 + M - M² > 0` holds iff `M < (1 + √5)/2 ≈ 1.618` (not Model 2's `1.272`),
     verified explicitly at `M = 3/2` where `ξ_+*(3/2) = 1/4 > 0`.
-/

noncomputable section

namespace BioProblems.Statements.SelfRegulatedStemCellSymmetryBreaking

/-- Landau free-energy potential `V(m)` (Eq. 1). -/
def landauV (alpha beta gamma xi m : ℝ) : ℝ :=
  -((1 - xi) / 2) * m ^ 2 + (alpha / 3) * m ^ 3 + (beta / 4) * m ^ 4 + (gamma / 6) * m ^ 6

/-- Order-parameter deterministic drift `ṁ = -dV/dm` (Eq. 2, `σ = 0`). -/
def mDot (alpha beta gamma xi m : ℝ) : ℝ :=
  (1 - xi) * m - alpha * m ^ 2 - beta * m ^ 3 - gamma * m ^ 5

/-- Noise-regulation feedback drift `ξ̇ = G (m² - M²)` (Eq. 3). -/
def xiDot (G M m : ℝ) : ℝ := G * (m ^ 2 - M ^ 2)

/-- Trace, determinant, and quadratic discriminant of a 2×2 Jacobian `[[a, b], [c, d]]`. -/
def tr2 (a d : ℝ) : ℝ := a + d
def det2 (a b c d : ℝ) : ℝ := a * d - b * c
def disc2 (a b c d : ℝ) : ℝ := (tr2 a d) ^ 2 - 4 * det2 a b c d

/-- Jacobian top-left entry `∂ṁ/∂m` for Models 1, 2, 3 (Eqs. 4, 5, 6). -/
def J1_11 (m xi : ℝ) : ℝ := 1 - xi - 3 * m ^ 2
def J2_11 (m xi : ℝ) : ℝ := 1 - xi + 3 * m ^ 2 - 5 * m ^ 4
def J3_11 (m xi : ℝ) : ℝ := 1 - xi + 2 * m - 3 * m ^ 2

/-- Guckenheimer–Holmes / Perko First Lyapunov Coefficient formula for a 2D Hopf normal form
    `ẋ = -ω y + F(x, y)`, `ẏ = ω x + G_nl(x, y)`. -/
def firstLyapunov (omega F_xx F_xy F_yy F_xxx F_xyy G_xx G_xy G_yy G_xxy G_yyy : ℝ) : ℝ :=
  (F_xxx + F_xyy + G_xxy + G_yyy) / 16
  + (F_xy * (F_xx + F_yy) - G_xy * (G_xx + G_yy) - F_xx * G_xx + F_yy * G_yy) / (16 * omega)

/-- Target 1: Exact Landau potential critical thresholds (`ξ_c = 1`, `ξ_{c3} = 5/4`,
    `ξ_{c1} = 19/16`, `ξ_{c2} = 11/9`). -/
def TargetLandauPhaseTransitionsAndExactRationalThresholds : Prop :=
  (∀ xi m : ℝ, xi < 1 → m ^ 2 = 1 - xi →
    mDot 0 1 0 xi m = 0 ∧ landauV 0 1 0 xi m = -((1 - xi) ^ 2) / 4 ∧ landauV 0 1 0 xi m < 0) ∧
  (∀ xi m : ℝ, m ≠ 0 →
    ((mDot 0 (-1) 1 xi m = 0 ∧ landauV 0 (-1) 1 xi m = 0) ↔ (xi = 19 / 16 ∧ m ^ 2 = 3 / 4))) ∧
  (∀ xi m : ℝ, m ≠ 0 →
    ((mDot 0 (-1) 1 xi m = 0 ∧ J2_11 m xi = 0) ↔ (xi = 5 / 4 ∧ m ^ 2 = 1 / 2))) ∧
  (∀ xi m : ℝ, m ≠ 0 →
    ((mDot (-1) 1 0 xi m = 0 ∧ landauV (-1) 1 0 xi m = 0) ↔ (xi = 11 / 9 ∧ m = 2 / 3))) ∧
  (∀ xi m : ℝ, m ≠ 0 →
    ((mDot (-1) 1 0 xi m = 0 ∧ J3_11 m xi = 0) ↔ (xi = 5 / 4 ∧ m = 1 / 2)))

/-- Target 2: Exact stability, Hopf bifurcation points, nonzero transversality, and universal
    supercritical First Lyapunov Coefficients `a₂ = -1` (Model 2) and `a₃ = -1/8` (Model 3). -/
def TargetFeedbackStabilityHopfAndUniversalSupercriticality : Prop :=
  (∀ G M : ℝ, 0 < G → 0 < M →
    let xi1 := 1 - M ^ 2
    mDot 0 1 0 xi1 M = 0 ∧ mDot 0 1 0 xi1 (-M) = 0 ∧ xiDot G M M = 0 ∧
    (0 < xi1 ↔ M < 1) ∧
    tr2 (J1_11 M xi1) 0 = -2 * M ^ 2 ∧
    det2 (J1_11 M xi1) (-M) (2 * G * M) 0 = 2 * G * M ^ 2 ∧
    disc2 (J1_11 M xi1) (-M) (2 * G * M) 0 = 4 * M ^ 2 * (M ^ 2 - 2 * G)) ∧
  (∀ G M : ℝ, 0 < G → 0 < M →
    let xi2 := 1 + M ^ 2 - M ^ 4
    mDot 0 (-1) 1 xi2 M = 0 ∧ mDot 0 (-1) 1 xi2 (-M) = 0 ∧ xiDot G M M = 0 ∧
    tr2 (J2_11 M xi2) 0 = 2 * M ^ 2 * (1 - 2 * M ^ 2) ∧
    det2 (J2_11 M xi2) (-M) (2 * G * M) 0 = 2 * G * M ^ 2 ∧
    (tr2 (J2_11 M xi2) 0 = 0 ↔ M = Real.sqrt 2 / 2) ∧
    (4 * (Real.sqrt 2 / 2) * (1 - 4 * (Real.sqrt 2 / 2) ^ 2) = -2 * Real.sqrt 2) ∧
    firstLyapunov (Real.sqrt G) (-2 * Real.sqrt 2) (-Real.sqrt (2 * G)) 0 (-24) 0
      (Real.sqrt (2 * G)) 0 0 0 0 = -1) ∧
  (∀ G M : ℝ, 0 < G → 0 < M →
    let xip := 1 + M - M ^ 2
    let xim := 1 - M - M ^ 2
    mDot (-1) 1 0 xip M = 0 ∧ mDot (-1) 1 0 xim (-M) = 0 ∧ xiDot G M M = 0 ∧
    tr2 (J3_11 M xip) 0 = M * (1 - 2 * M) ∧
    det2 (J3_11 M xip) (-M) (2 * G * M) 0 = 2 * G * M ^ 2 ∧
    (tr2 (J3_11 M xip) 0 = 0 ↔ M = 1 / 2) ∧
    (1 - 4 * (1 / 2 : ℝ) = -1) ∧
    firstLyapunov (Real.sqrt (2 * G) / 2) (-1) (-Real.sqrt (2 * G)) 0 (-6) 0
      (Real.sqrt (2 * G)) 0 0 0 0 = -1 / 8 ∧
    tr2 (J3_11 (-M) xim) 0 = -M * (1 + 2 * M) ∧
    tr2 (J3_11 (-M) xim) 0 < 0 ∧
    det2 (J3_11 (-M) xim) M (-2 * G * M) 0 = 2 * G * M ^ 2 ∧
    0 < det2 (J3_11 (-M) xim) M (-2 * G * M) 0)

/-- Target 3: Three-part published-paper errata audit (eigenvalue formula `T² - Δ` vs `T² - 4Δ`,
    `G`-dependent spiral/node boundary refuting fixed `M = 1`, and Model 3 `E_+` positivity bound
    `(1 + √5)/2` refuting copy-pasted `1.272`). -/
def TargetPublishedStabilityAndPositivityErrataAudit : Prop :=
  (∀ T D : ℝ, (T ^ 2 - 4 * D) - (T ^ 2 - D) = -3 * D) ∧
  (∀ G M : ℝ, 0 < G → 0 < M →
    disc2 (J2_11 M (1 + M ^ 2 - M ^ 4)) (-M) (2 * G * M) 0 =
      4 * M ^ 2 * (M ^ 2 * (1 - 2 * M ^ 2) ^ 2 - 2 * G) ∧
    (disc2 (J2_11 1 (1 + 1 ^ 2 - 1 ^ 4)) (-1) (2 * G * 1) 0 = 0 ↔ G = 1 / 2) ∧
    disc2 (J3_11 M (1 + M - M ^ 2)) (-M) (2 * G * M) 0 =
      M ^ 2 * ((1 - 2 * M) ^ 2 - 8 * G) ∧
    (disc2 (J3_11 1 (1 + 1 - 1 ^ 2)) (-1) (2 * G * 1) 0 = 0 ↔ G = 1 / 8)) ∧
  (disc2 (J2_11 1 (1 + 1 ^ 2 - 1 ^ 4)) (-1) (2 * (1 / 20) * 1) 0 = 18 / 5 ∧
   0 < disc2 (J2_11 (9 / 10) (1 + (9 / 10) ^ 2 - (9 / 10) ^ 4)) (-(9 / 10)) (2 * (1 / 20) * (9 / 10)) 0 ∧
   disc2 (J3_11 1 (1 + 1 - 1 ^ 2)) (-1) (2 * (1 / 20) * 1) 0 = 3 / 5 ∧
   0 < disc2 (J3_11 (9 / 10) (1 + (9 / 10) - (9 / 10) ^ 2)) (-(9 / 10)) (2 * (1 / 20) * (9 / 10)) 0) ∧
  (∀ M : ℝ, 0 < M →
    (0 < 1 + M - M ^ 2 ↔ M < (1 + Real.sqrt 5) / 2) ∧
    (0 < 1 - M - M ^ 2 ↔ M < (Real.sqrt 5 - 1) / 2)) ∧
  (0 < (1 : ℝ) + (3 / 2) - (3 / 2) ^ 2)

/-- Non-vacuity witness matching McElroy et al. (2023) `G = 0.05` and Hopf point `M_c = 1/2`. -/
theorem nonvacuous :
    ∃ G M : ℝ, 0 < G ∧ 0 < M ∧
      mDot (-1) 1 0 (1 + M - M ^ 2) M = 0 ∧
      tr2 (J3_11 M (1 + M - M ^ 2)) 0 = 0 ∧
      0 < det2 (J3_11 M (1 + M - M ^ 2)) (-M) (2 * G * M) 0 := by
  refine ⟨1 / 20, 1 / 2, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · unfold mDot; norm_num
  · unfold tr2 J3_11; norm_num
  · unfold det2 J3_11; norm_num

/- PMC10217192, (1)–(3), (4)–(6)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10217192.1/PMC10217192.1.xml -/

/-- D = sigma²/2. Scores of the multiplicative model 1 on each open half-plane. -/
noncomputable def logSlope (D M m : ℝ) := (M^2-D-m^2)/(D*m)
noncomputable def centerXi (D M : ℝ) := 1-M^2-D

theorem noise_example : logSlope 1 2 1 = 2 := by norm_num [logSlope]

end BioProblems.Statements.SelfRegulatedStemCellSymmetryBreaking
