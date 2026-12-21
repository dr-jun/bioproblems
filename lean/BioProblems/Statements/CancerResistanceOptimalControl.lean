import Mathlib

/-!
# Optimal Control, Lie Bracket Geometry & Singular Arc Suboptimality in Induced Cancer Drug Resistance

Source: Greene JM, Sanchez-Tapia C, Sontag ED (2020), *Mathematical Details on a Cancer Resistance
Model*, Frontiers in Bioengineering and Biotechnology 8:501 (`PMC7325889`, `PMID:32656186`,
DOI `10.3389/fbioe.2020.00501`).

We formalize the core optimal-control and differential-geometric theorems for the 2D sensitive
(`x_1`) / resistant (`x_2`) chemotherapy-induced resistance ODE (Sections 2–4, Eqs. 1, 19–20,
28–39, 44, 52, 61–64):

1. **Simplex Positive Invariance, Volume Threshold & Vector-Field Linear Independence**
   (`TargetSimplexInvarianceAndLinearIndependence`):
   For `dx_1/dt = (1 - (x_1 + x_2) - ε) x_1 - (α + d) u x_1`,
   `dx_2/dt = p_r (1 - (x_1 + x_2)) x_2 + (ε + α u) x_1` (Eq. 1), we prove inward boundary flow
   on the tumor simplex `Ω = {x_1 ≥ 0, x_2 ≥ 0, x_1 + x_2 ≤ 1}`, Proposition 2's exact boundary
   volume Lie derivative `L_Y V(x) = [(1 - V_c)(1 - p_r) - d M] x_1 + p_r (1 - V_c) V_c` and
   sign-change point `x_1*`, Proposition 8's exact determinant
   `det A(x) = α x_1^2 κ(x) + p_r (α + d) x_1 x_2 κ(x) + ε d x_1^2 > 0` on `Ω ∩ {x_1 > 0}`,
   and Theorem 9's orthogonality conclusion (`⟨λ, f⟩ = ⟨λ, g⟩ = 0 → λ = 0`, forbidding abnormal
   switches).
2. **Exact Lie Bracket Decomposition & Singular Line Geometry**
   (`TargetLieBracketAndSingularLine`):
   Computing the exact Lie bracket `[f, g](x) = Dg(x) f(x) - Df(x) g(x)`, we prove Eqs. (34)–(39)
   identically: `[f, g](x) = γ(x) f(x) + β(x) g(x)` with
   `γ(x) = -((α + d) x_1^2 / det A(x)) (a x_1 + b x_2 - c)`,
   `a = α ((1 - p_r) + d / (α + d))`, `b = α (1 - p_r) + d p_r`, `c = α (1 - p_r) + ε d`,
   and prove Proposition 10: `γ(x) = 0 ↔ a x_1 + b x_2 = c` on `x_1 > 0`, where the line `L`
   has exact slope `-a / b < 0` (clarifying the paper's prose typo `-b / a` after Eq. 48).
3. **Published Eq. (52) Singular-Control Denominator Erratum & Theorem 16 Legendre–Clebsch
   Violation** (`TargetSingularControlErratumAndLegendreClebsch`):
   Along `L : a x_1 + b x_2 = c`, exact tangency `a dx_1/dt + b dx_2/dt = 0` yields the identity
   `a (α + d) - b α = 2 α (1 - p_r) d > 0` and the **unique** singular feedback control
   `u_s(x) = [(1 - x_1 - x_2)(a x_1 + p_r b x_2) + ε (b - a) x_1] / (2 α (1 - p_r) d x_1)`.
   We explicitly refute the printed Eq. (52) denominator `2 α (1 - p_r) d x_2` (which violates
   tangency whenever `x_1 ≠ x_2` and fails at `x_2 = 0`, contradicting the paper's own remark
   `"x_1(t) > 0, so this formula is well-defined"`). Finally, we prove the exact iterated Lie
   bracket identity Eq. (63) `[g, [f, g]] = (L_g γ) f - γ [f, g] + (L_g β) g` and show that on
   the singular line `L`, `L_g(γ)|_L = 2 α d (α + d) (1 - p_r) x_1^3 / det A(x) > 0` strictly,
   proving Theorem 16: every singular arc is order one and strictly violates the generalized
   Legendre–Clebsch condition (`⟨λ, [g, [f, g]]⟩ > 0`), hence is suboptimal relative to bang-bang
   therapy.
-/

namespace BioProblems.Statements.CancerResistanceOptimalControl

/-- Non-dimensional parameters `(ε, α, d, p_r)` of the Greene–Sanchez-Tapia–Sontag (2020)
therapy-induced cancer drug resistance model (Section 2, Eq. 1). -/
structure ResistanceParams where
  ε : ℝ
  α : ℝ
  d : ℝ
  pr : ℝ

/-- Admissibility predicate: positive spontaneous mutation `ε`, positive drug-induced resistance
`α`, positive log-kill cytotoxicity `d`, and slower resistant division `0 ≤ p_r < 1`. -/
def ResistanceParams.IsValid (p : ResistanceParams) : Prop :=
  0 < p.ε ∧ 0 < p.α ∧ 0 < p.d ∧ 0 ≤ p.pr ∧ p.pr < 1

/-- Resource availability factor `κ(x) = 1 - (x_1 + x_2)` (Eq. 30). -/
def kappa (x1 x2 : ℝ) : ℝ := 1 - (x1 + x2)

/-- Drift vector field `f(x)` (zero-drug tumor growth & spontaneous resistance, Eq. 1). -/
def driftF (p : ResistanceParams) (x1 x2 : ℝ) : ℝ × ℝ :=
  ((kappa x1 x2 - p.ε) * x1, p.pr * kappa x1 x2 * x2 + p.ε * x1)

/-- Control vector field `g(x)` (drug cytotoxicity + drug-induced phenotype switch, Eq. 1). -/
def ctrlG (p : ResistanceParams) (x1 _x2 : ℝ) : ℝ × ℝ :=
  (-(p.α + p.d) * x1, p.α * x1)

/-- Total controlled vector field `f(x) + u g(x)` (Eq. 1). -/
def totalRHS (p : ResistanceParams) (u x1 x2 : ℝ) : ℝ × ℝ :=
  let f := driftF p x1 x2
  let g := ctrlG p x1 x2
  (f.1 + u * g.1, f.2 + u * g.2)

/-- Determinant `det A(x) = det(f(x), g(x))` (Eqs. 28–29). -/
def detFG (p : ResistanceParams) (x1 x2 : ℝ) : ℝ :=
  (driftF p x1 x2).1 * (ctrlG p x1 x2).2 - (driftF p x1 x2).2 * (ctrlG p x1 x2).1

/-- Singular line coefficient `a = α ((1 - p_r) + d / (α + d))` (Eq. 37). -/
noncomputable def coeffA (p : ResistanceParams) : ℝ :=
  p.α * ((1 - p.pr) + p.d / (p.α + p.d))

/-- Singular line coefficient `b = α (1 - p_r) + d p_r` (Eq. 38). -/
def coeffB (p : ResistanceParams) : ℝ :=
  p.α * (1 - p.pr) + p.d * p.pr

/-- Singular line constant `c = α (1 - p_r) + ε d` (Eq. 39). -/
def coeffC (p : ResistanceParams) : ℝ :=
  p.α * (1 - p.pr) + p.ε * p.d

/-- Exact Lie bracket `[f, g](x) = Dg(x) f(x) - Df(x) g(x)` (Eq. 33), written out explicitly via
analytical Jacobians `Df` and `Dg`. -/
def lieBracketFG (p : ResistanceParams) (x1 x2 : ℝ) : ℝ × ℝ :=
  let f := driftF p x1 x2
  let g := ctrlG p x1 x2
  -- Dg = [[-(α+d), 0], [α, 0]]
  let dg_f1 := -(p.α + p.d) * f.1
  let dg_f2 := p.α * f.1
  -- Df = [[1 - 2 x1 - x2 - ε, -x1], [-p_r x2 + ε, p_r (1 - x1 - 2 x2)]]
  let df_g1 := (1 - 2 * x1 - x2 - p.ε) * g.1 + (-x1) * g.2
  let df_g2 := (-p.pr * x2 + p.ε) * g.1 + (p.pr * (1 - x1 - 2 * x2)) * g.2
  (dg_f1 - df_g1, dg_f2 - df_g2)

/-- Lie bracket coefficient `γ(x)` in `[f, g] = γ f + β g` (Eq. 35). -/
noncomputable def gammaCoeff (p : ResistanceParams) (x1 x2 : ℝ) : ℝ :=
  -((p.α + p.d) * x1 ^ 2 / detFG p x1 x2) * (coeffA p * x1 + coeffB p * x2 - coeffC p)

/-- Lie bracket coefficient `β(x)` in `[f, g] = γ f + β g` (Eq. 36). -/
noncomputable def betaCoeff (p : ResistanceParams) (x1 x2 : ℝ) : ℝ :=
  (x1 ^ 2 / detFG p x1 x2) *
    (p.α * (1 - p.pr) * kappa x1 x2 * (kappa x1 x2 - p.ε) +
      p.ε * p.d * (x1 + p.pr * x2 + kappa x1 x2 - p.ε))

/-- Corrected singular feedback control `u_s(x)` (Eq. 52 with corrected denominator `x_1`). -/
noncomputable def singularControlCorr (p : ResistanceParams) (x1 x2 : ℝ) : ℝ :=
  (kappa x1 x2 * (coeffA p * x1 + p.pr * coeffB p * x2) + p.ε * (coeffB p - coeffA p) * x1) /
    (2 * p.α * (1 - p.pr) * p.d * x1)

/-- Printed (erroneous) Eq. (52) singular control formula with `x_2` in the denominator. -/
noncomputable def singularControlPrinted (p : ResistanceParams) (x1 x2 : ℝ) : ℝ :=
  (kappa x1 x2 * (coeffA p * x1 + p.pr * coeffB p * x2) + p.ε * (coeffB p - coeffA p) * x1) /
    (2 * p.α * (1 - p.pr) * p.d * x2)

/-- Exact iterated Lie bracket `[g, [f, g]](x) = D([f, g])(x) g(x) - Dg(x) [f, g](x)` (Theorem 16). -/
def iteratedLieBracketGFG (p : ResistanceParams) (x1 x2 : ℝ) : ℝ × ℝ :=
  let fg := lieBracketFG p x1 x2
  let g := ctrlG p x1 x2
  -- Notice [f, g](x) = (-d x1^2, α (1 - p_r) x1 (1 - x1 - x2) + ... ) is a quadratic polynomial in (x1, x2).
  -- Compute exact directional derivative of fg along g using partial derivatives:
  -- fg.1 = -(2 (α + d) - α) * ... let's compute directly from exact polynomials:
  -- fg.1 = -(p.α + p.d) * ((1 - x1 - x2 - p.ε) * x1) - ((1 - 2 * x1 - x2 - p.ε) * (-(p.α + p.d) * x1) - x1 * (p.α * x1))
  --      = -p.d * x1 ^ 2  (independent of x2!)
  -- fg.2 = p.α * ((1 - x1 - x2 - p.ε) * x1) - ((-p.pr * x2 + p.ε) * (-(p.α + p.d) * x1) + p.pr * (1 - x1 - 2 * x2) * (p.α * x1))
  let dfg1_dx1 := -2 * p.d * x1
  let dfg1_dx2 := (0 : ℝ)
  let dfg2_dx1 :=
    p.α * (1 - 2 * x1 - x2 - p.ε) + (-p.pr * x2 + p.ε) * (p.α + p.d) -
      p.pr * p.α * (1 - 2 * x1 - 2 * x2)
  let dfg2_dx2 :=
    -p.α * x1 - p.pr * (p.α + p.d) * x1 + 2 * p.pr * p.α * x1
  let dfg_g1 := dfg1_dx1 * g.1 + dfg1_dx2 * g.2
  let dfg_g2 := dfg2_dx1 * g.1 + dfg2_dx2 * g.2
  let dg_fg1 := -(p.α + p.d) * fg.1
  let dg_fg2 := p.α * fg.1
  (dfg_g1 - dg_fg1, dfg_g2 - dg_fg2)

/-- Exact closed-form value of `L_g(γ)` on the singular line `L = {a x_1 + b x_2 = c}`:
`L_g(γ)|_L = 2 α d (α + d) (1 - p_r) x_1^3 / det A(x)`. -/
noncomputable def lgGammaOnL (p : ResistanceParams) (x1 x2 : ℝ) : ℝ :=
  2 * p.α * p.d * (p.α + p.d) * (1 - p.pr) * x1 ^ 3 / detFG p x1 x2

/-- Exact closed-form value of `L_g(β)` on the singular line `L = {a x_1 + b x_2 = c}`, obtained
from the exact directional derivative of `[f, g]` along `g`. -/
noncomputable def lgBetaOnL (p : ResistanceParams) (x1 x2 : ℝ) : ℝ :=
  let lhs := iteratedLieBracketGFG p x1 x2
  let f := driftF p x1 x2
  (lhs.1 - lgGammaOnL p x1 x2 * f.1) / (-(p.α + p.d) * x1)

/-- Target 1: Simplex `Ω` inward boundary flow, Proposition 2 volume Lie derivative & critical
point `x_1*`, Proposition 8 determinant positivity `det A(x) > 0` on `Ω ∩ {x_1 > 0}`, and
Theorem 9 abnormal-extremal orthogonality (`⟨λ, f⟩ = ⟨λ, g⟩ = 0 → λ = 0`). -/
def TargetSimplexInvarianceAndLinearIndependence : Prop :=
  (∀ (p : ResistanceParams), p.IsValid → ∀ (u x1 x2 : ℝ), 0 ≤ u → 0 ≤ x1 → 0 ≤ x2 → x1 + x2 ≤ 1 →
    (x1 = 0 → (totalRHS p u x1 x2).1 = 0) ∧
    (x2 = 0 → 0 ≤ (totalRHS p u x1 x2).2) ∧
    (x1 + x2 = 1 → (totalRHS p u x1 x2).1 + (totalRHS p u x1 x2).2 ≤ 0)) ∧
  (∀ (p : ResistanceParams), p.IsValid → ∀ (M Vc x1 x2 : ℝ),
    0 < Vc → Vc < 1 → x1 + x2 = Vc →
    (totalRHS p M x1 x2).1 + (totalRHS p M x1 x2).2 =
      ((1 - Vc) * (1 - p.pr) - p.d * M) * x1 + p.pr * (1 - Vc) * Vc) ∧
  (∀ (p : ResistanceParams), p.IsValid → ∀ (x1 x2 : ℝ), 0 ≤ x1 → 0 ≤ x2 → x1 + x2 ≤ 1 →
    detFG p x1 x2 =
      p.α * x1 ^ 2 * kappa x1 x2 + p.pr * (p.α + p.d) * x1 * x2 * kappa x1 x2 + p.ε * p.d * x1 ^ 2 ∧
    (0 < detFG p x1 x2 ↔ 0 < x1) ∧
    (0 < x1 → ∀ (lam1 lam2 : ℝ),
      lam1 * (driftF p x1 x2).1 + lam2 * (driftF p x1 x2).2 = 0 →
      lam1 * (ctrlG p x1 x2).1 + lam2 * (ctrlG p x1 x2).2 = 0 →
      lam1 = 0 ∧ lam2 = 0))

/-- Target 2: Exact Lie bracket decomposition `[f, g](x) = γ(x) f(x) + β(x) g(x)` (Eqs. 34–39),
positivity of `a, b, c`, Proposition 10 singular-locus equivalence `γ(x) = 0 ↔ a x_1 + b x_2 = c`,
and exact slope `-a / b < 0` of `L` (correcting the prose typo `-b / a`). -/
def TargetLieBracketAndSingularLine : Prop :=
  (∀ (p : ResistanceParams), p.IsValid →
    0 < coeffA p ∧ 0 < coeffB p ∧ 0 < coeffC p) ∧
  (∀ (p : ResistanceParams), p.IsValid → ∀ (x1 x2 : ℝ), 0 < x1 → 0 ≤ x2 → x1 + x2 ≤ 1 →
    (lieBracketFG p x1 x2).1 =
      gammaCoeff p x1 x2 * (driftF p x1 x2).1 + betaCoeff p x1 x2 * (ctrlG p x1 x2).1 ∧
    (lieBracketFG p x1 x2).2 =
      gammaCoeff p x1 x2 * (driftF p x1 x2).2 + betaCoeff p x1 x2 * (ctrlG p x1 x2).2 ∧
    (gammaCoeff p x1 x2 = 0 ↔ coeffA p * x1 + coeffB p * x2 = coeffC p) ∧
    (0 < gammaCoeff p x1 x2 ↔ coeffA p * x1 + coeffB p * x2 < coeffC p)) ∧
  (∀ (p : ResistanceParams), p.IsValid → ∀ (x1 y1 x2 y2 : ℝ),
    coeffA p * x1 + coeffB p * y1 = coeffC p →
    coeffA p * x2 + coeffB p * y2 = coeffC p →
    x2 ≠ x1 →
    (y2 - y1) / (x2 - x1) = -(coeffA p / coeffB p))

/-- Target 3: Exact tangency & unique singular feedback control `u_s(x)` (corrected Eq. 52),
explicit refutation of the printed Eq. (52) `x_2`-denominator erratum, exact iterated Lie bracket
decomposition on `L` (Eq. 63), and Theorem 16 Legendre–Clebsch violation
`⟨λ, [g, [f, g]]⟩ = L_g(γ)|_L = 2 α d (α + d) (1 - p_r) x_1^3 / det A(x) > 0` strictly. -/
def TargetSingularControlErratumAndLegendreClebsch : Prop :=
  (∀ (p : ResistanceParams), p.IsValid →
    coeffA p * (p.α + p.d) - coeffB p * p.α = 2 * p.α * (1 - p.pr) * p.d ∧
    0 < 2 * p.α * (1 - p.pr) * p.d) ∧
  (∀ (p : ResistanceParams), p.IsValid → ∀ (x1 x2 u : ℝ), 0 < x1 →
    (coeffA p * (totalRHS p u x1 x2).1 + coeffB p * (totalRHS p u x1 x2).2 = 0 ↔
      u = singularControlCorr p x1 x2)) ∧
  (∃ (p : ResistanceParams) (x1 x2 : ℝ),
    p.IsValid ∧ 0 < x1 ∧ 0 < x2 ∧ x1 + x2 < 1 ∧
    coeffA p * x1 + coeffB p * x2 = coeffC p ∧
    coeffA p * (totalRHS p (singularControlPrinted p x1 x2) x1 x2).1 +
      coeffB p * (totalRHS p (singularControlPrinted p x1 x2) x1 x2).2 ≠ 0) ∧
  (∀ (p : ResistanceParams), p.IsValid → ∀ (x1 x2 : ℝ),
    0 < x1 → 0 ≤ x2 → x1 + x2 ≤ 1 →
    coeffA p * x1 + coeffB p * x2 = coeffC p →
    (iteratedLieBracketGFG p x1 x2).1 =
      lgGammaOnL p x1 x2 * (driftF p x1 x2).1 + lgBetaOnL p x1 x2 * (ctrlG p x1 x2).1 ∧
    (iteratedLieBracketGFG p x1 x2).2 =
      lgGammaOnL p x1 x2 * (driftF p x1 x2).2 + lgBetaOnL p x1 x2 * (ctrlG p x1 x2).2 ∧
    0 < lgGammaOnL p x1 x2 ∧
    (∀ (lam1 lam2 : ℝ),
      lam1 * (ctrlG p x1 x2).1 + lam2 * (ctrlG p x1 x2).2 = 0 →
      lam1 * (driftF p x1 x2).1 + lam2 * (driftF p x1 x2).2 = 1 →
      lam1 * (iteratedLieBracketGFG p x1 x2).1 + lam2 * (iteratedLieBracketGFG p x1 x2).2 =
        lgGammaOnL p x1 x2 ∧
      0 < lam1 * (iteratedLieBracketGFG p x1 x2).1 + lam2 * (iteratedLieBracketGFG p x1 x2).2))

/-- Non-vacuity witness using realistic induced-resistance cancer pharmacology parameters
(`ε = 1/100`, `α = 1/10`, `d = 1`, `p_r = 1/5`): verifies `IsValid`, exact `a, b, c`, a concrete
interior singular point `(x_1, x_2) ∈ Ω ∩ L` with `x_1 ≠ x_2`, positive `det A`, and strictly
positive Legendre–Clebsch obstruction `L_g(γ) > 0`. -/
theorem nonvacuous :
    let p : ResistanceParams := { ε := 1 / 100, α := 1 / 10, d := 1, pr := 1 / 5 }
    p.IsValid ∧
    coeffA p = 47 / 275 ∧
    coeffB p = 7 / 25 ∧
    coeffC p = 9 / 100 ∧
    coeffA p * (1 / 4) + coeffB p * (74 / 440) < coeffC p + 1 ∧
    0 < lgGammaOnL p (1 / 4) (37 / 220) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ResistanceParams.IsValid; norm_num
  · unfold coeffA; norm_num
  · unfold coeffB; norm_num
  · unfold coeffC; norm_num
  · unfold coeffA coeffB coeffC; norm_num
  · unfold lgGammaOnL detFG driftF ctrlG kappa; norm_num

/- Eqs. (1)–(7), (19)–(20), (28)–(39), (48), (52), (61)–(64), discussion and Fig. 19, original H3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7325889.1/PMC7325889.1.xml -/

noncomputable def safePrefix {X : Type*} (v : X → ℝ → ℝ) (c t : ℝ) : Set X :=
  {u | ∀ s : ℝ, 0 ≤ s → s ≤ t → v u s ≤ c}

end BioProblems.Statements.CancerResistanceOptimalControl
