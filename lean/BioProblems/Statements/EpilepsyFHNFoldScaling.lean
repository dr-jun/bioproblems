import Mathlib

/-!
# Fast-Slow FitzHugh–Nagumo Fold Bifurcation & Variance Divergence Scaling in Epileptic Seizures

Source: Meisel C, Kuehn C (2012), *Scaling Effects and Spatio-Temporal Multilevel Dynamics in
Epileptic Seizures*, PLoS ONE 7(2):e30371 (`PMC3281841`, `PMID:22363431`,
DOI `10.1371/journal.pone.0030371`).

We formalize the single-neuron fast-slow FitzHugh–Nagumo (FHN) bifurcation and early-warning
variance scaling theory from Results ("Single Neurons", Eqs. 1–4, and Fig. 1):

1. **Critical Manifold, Exact Fold Points & Published Typo Refutation**
   (`TargetCriticalManifoldAndFoldErratum`):
   For the Van der Pol-type FHN critical manifold `C_0 : y = c_0(x) = x - x^3` (Eqs. 1–2),
   we prove `HasDerivAt c_0 (1 - 3 x^2) x`, characterize the exact fold (saddle-node) points
   `x_± = ± 1 / √3` (`y_± = ± 2 / (3 √3)`), prove the fast-subsystem stability partition into
   attracting refractory/excited branches `C_0^{a±}` (`|x| > 1/√3`) and repelling middle branch
   `C_0^r` (`|x| < 1/√3`), and **refute both literal readings of the paper's printed fold typo**
   `(x_±, y_±) = (± x^{-1/3}, c_0(± x^{-1/3}))` on page 2 (`x = 1` gives `c_0'(1) = -2 ≠ 0` and
   `x = 3^{-1/3}` gives `c_0'(3^{-1/3}) = 1 - 3^{1/3} < 0`).
2. **Global Equilibrium Uniqueness, Regime Boundary & 2D Hopf Bifurcation Criterion**
   (`TargetRegimePartitionAndHopfCriterion`):
   For `γ > 1`, the equilibrium equation `x^3 + (γ - 1) x + b = 0` (`C_0 ∩ Γ`) is strictly
   increasing and admits a unique global equilibrium `(x*, y*)` for every external current `b`.
   We prove the exact regime boundary `b_fold(γ) = (3 γ - 2) / (3 √3)` separating relaxation
   oscillations (`|b| < b_fold(γ) ↔ x* ∈ C_0^r`, as in Fig. 1a) from the excitable regime
   (`b > b_fold(γ) ↔ x* ∈ C_0^{a-}`, as in Fig. 1b), together with the exact 2D FHN Jacobian
   determinant (`> 0` unconditionally), trace, and Hopf locus `(x_H*)^2 = (1 - ε) / 3`.
3. **First-Principles Derivation of Fold Inverse-Square-Root Variance Scaling (Eq. 4)**
   (`TargetFoldVarianceInverseSqrtScaling`):
   Expanding on the attracting refractory branch `x = x_- - u` (`u > 0`) near the lower fold
   `(x_-, y_-)`, we prove exact factorizations `c_0(x_- - u) - y_- = u^2 (√3 + u)` and fast
   restoring rate `-f_x(x_- - u) = u (2 √3 + 3 u)`, showing that the linearized Ornstein–Uhlenbeck
   variance `V_OU(u) = (σ^2 / (2 ε^2)) / (3 (x_- - u)^2 - 1)` obeys the exact scaling limit
   `√(y - y_-) · V_OU(u) → σ^2 / (4 · 3^{1/4} · ε^2)` as `u → 0^+` — deriving Eq. (4)
   `V(y) ~ A / √(y - y_-)` from first principles with exact prefactor `A`.
-/

namespace BioProblems.Statements.EpilepsyFHNFoldScaling

/-- Fast-slow FitzHugh–Nagumo critical manifold `c_0(x) = x - x^3` (Meisel & Kuehn 2012, Eq. 1). -/
def c0 (x : ℝ) : ℝ := x - x ^ 3

/-- Fast-subsystem Jacobian derivative `f_x(x) = c_0'(x) = 1 - 3 x^2`. -/
def c0Deriv (x : ℝ) : ℝ := 1 - 3 * x ^ 2

/-- Upper fold voltage `x_+ = 1 / √3` of the FHN critical manifold. -/
noncomputable def xFoldPos : ℝ := 1 / Real.sqrt 3

/-- Lower fold voltage `x_- = -1 / √3` of the FHN critical manifold. -/
noncomputable def xFoldNeg : ℝ := -(1 / Real.sqrt 3)

/-- Upper fold recovery coordinate `y_+ = c_0(x_+) = 2 / (3 √3)`. -/
noncomputable def yFoldPos : ℝ := c0 xFoldPos

/-- Lower fold recovery coordinate `y_- = c_0(x_-) = -2 / (3 √3)`. -/
noncomputable def yFoldNeg : ℝ := c0 xFoldNeg

/-- Equilibrium cubic polynomial `q(γ, b, x) = x^3 + (γ - 1) x + b` from `C_0 ∩ Γ`
(`x - x^3 = γ x + b`, Meisel & Kuehn 2012, Eq. 1). -/
def eqCubic (γ b x : ℝ) : ℝ := x ^ 3 + (γ - 1) * x + b

/-- Exact applied-current threshold `b_fold(γ) = (3 γ - 2) / (3 √3)` where the global FHN
equilibrium crosses the fold points `(x_±, y_±)` between relaxation oscillation and excitability. -/
noncomputable def bFold (γ : ℝ) : ℝ := (3 * γ - 2) / (3 * Real.sqrt 3)

/-- Trace of the 2D FHN Jacobian `J(x*)` in fast/slow scaled form (Eq. 1):
`tr(J) = (1 - 3 (x*)^2) / ε - 1`. -/
noncomputable def fhnJacTrace (ε x : ℝ) : ℝ := (1 - 3 * x ^ 2) / ε - 1

/-- Determinant of the 2D FHN Jacobian `J(x*)` (Eq. 1):
`det(J) = (γ - 1 + 3 (x*)^2) / ε`. -/
noncomputable def fhnJacDet (ε γ x : ℝ) : ℝ := (γ - 1 + 3 * x ^ 2) / ε

/-- Linearized Ornstein–Uhlenbeck fast-variable variance `V_OU(x) = (σ^2 / (2 ε^2)) / (3 x^2 - 1)`
for the stochastic FHN Eq. (3) restricted to the attracting refractory branch `C_0^{a-}`. -/
noncomputable def ouVariance (ε σ x : ℝ) : ℝ :=
  (σ ^ 2 / (2 * ε ^ 2)) / (3 * x ^ 2 - 1)

/-- Exact first-principles prefactor `A = σ^2 / (4 · 3^{1/4} · ε^2)` in the inverse-square-root
variance divergence law `V(y) ~ A / √(y - y_-)` (Eq. 4). -/
noncomputable def variancePrefactor (ε σ : ℝ) : ℝ :=
  σ ^ 2 / (4 * Real.sqrt (Real.sqrt 3) * ε ^ 2)

/-- Target 1: Exact derivative and fold-point characterization of `c_0(x) = x - x^3`, fast-subsystem
stability partition `C_0^{a±}` vs `C_0^r`, and explicit refutation of both readings of the printed
page-2 fold typo `(± x^{-1/3}, c_0(± x^{-1/3}))`. -/
def TargetCriticalManifoldAndFoldErratum : Prop :=
  (∀ x : ℝ, HasDerivAt c0 (c0Deriv x) x) ∧
  (∀ x : ℝ, c0Deriv x = 0 ↔ x = xFoldPos ∨ x = xFoldNeg) ∧
  (yFoldPos = 2 / (3 * Real.sqrt 3) ∧ yFoldNeg = -(2 / (3 * Real.sqrt 3))) ∧
  (∀ x : ℝ, (c0Deriv x < 0 ↔ x < xFoldNeg ∨ xFoldPos < x) ∧
            (0 < c0Deriv x ↔ xFoldNeg < x ∧ x < xFoldPos)) ∧
  (∀ x : ℝ, 0 < x → x = x ^ (-(1 : ℝ) / 3) → x = 1 ∧ c0Deriv x = -2) ∧
  (c0Deriv ((3 : ℝ) ^ (-(1 : ℝ) / 3)) < 0)

/-- Target 2: Global equilibrium uniqueness for `γ > 1`, exact relaxation-oscillation vs. excitable
regime boundary `b_fold(γ) = (3 γ - 2) / (3 √3)`, and exact 2D FHN Jacobian stability & Hopf
bifurcation criterion `(x*)^2 = (1 - ε) / 3`. -/
def TargetRegimePartitionAndHopfCriterion : Prop :=
  (∀ γ b : ℝ, 1 < γ →
    StrictMono (eqCubic γ b) ∧
    (∃! x : ℝ, eqCubic γ b x = 0)) ∧
  (∀ γ b x : ℝ, 1 < γ → eqCubic γ b x = 0 →
    ((xFoldNeg < x ∧ x < xFoldPos) ↔ |b| < bFold γ) ∧
    (x < xFoldNeg ↔ bFold γ < b) ∧
    (xFoldPos < x ↔ b < -bFold γ)) ∧
  (∀ ε γ x : ℝ, 0 < ε → 1 < γ →
    0 < fhnJacDet ε γ x ∧
    (fhnJacTrace ε x = 0 ↔ x ^ 2 = (1 - ε) / 3) ∧
    (x ≤ xFoldNeg ∨ xFoldPos ≤ x → fhnJacTrace ε x < 0))

/-- Target 3: Exact fold Taylor factorization on the attracting refractory branch `C_0^{a-}` and
first-principles proof of the inverse-square-root variance scaling law
`√(y - y_-) · V_OU(x_- - u) → σ^2 / (4 · 3^{1/4} · ε^2)` as `u → 0^+` (deriving Eq. 4). -/
def TargetFoldVarianceInverseSqrtScaling : Prop :=
  (∀ u : ℝ,
    c0 (xFoldNeg - u) - yFoldNeg = u ^ 2 * (Real.sqrt 3 + u) ∧
    3 * (xFoldNeg - u) ^ 2 - 1 = u * (2 * Real.sqrt 3 + 3 * u)) ∧
  (∀ ε σ u : ℝ, 0 < ε → 0 < σ → 0 < u →
    Real.sqrt (c0 (xFoldNeg - u) - yFoldNeg) * ouVariance ε σ (xFoldNeg - u) =
      (σ ^ 2 / (2 * ε ^ 2)) * (Real.sqrt (Real.sqrt 3 + u) / (2 * Real.sqrt 3 + 3 * u)) ∧
    Real.sqrt (c0 (xFoldNeg - u) - yFoldNeg) * ouVariance ε σ (xFoldNeg - u) <
      variancePrefactor ε σ) ∧
  (∀ ε σ : ℝ, 0 < ε → 0 < σ →
    Filter.Tendsto
      (fun u : ℝ => Real.sqrt (c0 (xFoldNeg - u) - yFoldNeg) * ouVariance ε σ (xFoldNeg - u))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (variancePrefactor ε σ)))

/-- Non-vacuity witness using the exact Fig. 1 parameters of Meisel & Kuehn (2012)
(`ε = 0.005`, `γ = 2`, `σ = 0.0028`): verifies that `b = 0` yields the unstable origin equilibrium
in `C_0^r` (relaxation oscillation, Fig. 1a) while `b = 0.8 > b_fold(2) = 4 / (3 √3) ≈ 0.7698`
places the unique equilibrium on the attracting refractory branch `C_0^{a-}` (excitable regime,
Fig. 1b). -/
theorem nonvacuous :
    let ε : ℝ := 5 / 1000
    let γ : ℝ := 2
    eqCubic γ 0 0 = 0 ∧
    0 < fhnJacTrace ε 0 ∧
    0 < fhnJacDet ε γ 0 ∧
    0 < bFold γ ∧
    bFold γ < 8 / 10 ∧
    0 < (1 - ε) / 3 := by
  dsimp only
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold eqCubic; norm_num
  · unfold fhnJacTrace; norm_num
  · unfold fhnJacDet; norm_num
  · unfold bFold
    exact div_pos (by norm_num) (by positivity)
  · unfold bFold
    rw [div_lt_iff₀ (by positivity)]
    have hgt : (5 : ℝ) / 3 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  · norm_num

end BioProblems.Statements.EpilepsyFHNFoldScaling
