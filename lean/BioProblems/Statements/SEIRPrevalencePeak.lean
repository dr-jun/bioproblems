import Mathlib

/-!
# Local Curvature, Asymmetry, and Implicit Peak Equation of an SEIR Prevalence Peak

Source: https://mathoverflow.net/questions/368021
Seed attribution: Adapted from Left-to-Solve (`mo-368021`, statement authored by @dr-jun, Apache-2.0)
with added non-vacuity witness.
-/

namespace BioProblems.Statements.SEIRPrevalencePeak

open Set Filter
open scoped Topology Asymptotics

/-- Constant-rate SEIR epidemic differential equation flow on `U ⊆ ℝ`. -/
def Flow (U : Set ℝ) (b k g : ℝ) (S E I R : ℝ → ℝ) : Prop :=
  ∀ t ∈ U, HasDerivAt S (-b * S t * I t) t ∧
    HasDerivAt E (b * S t * I t - k * E t) t ∧
    HasDerivAt I (k * E t - g * I t) t ∧ HasDerivAt R (g * I t) t

/-- Second derivative (curvature) of infectious prevalence `I` at a stationary point `I'(t) = 0`. -/
def curvature (b k g s i : ℝ) : ℝ := k * (b * s - g) * i

/-- Third derivative (leading skewness) of infectious prevalence `I` at a stationary point `I'(t) = 0`. -/
def cubic (b k g s i : ℝ) : ℝ :=
  -k * b ^ 2 * s * i ^ 2 - (k + g) * curvature b k g s i

/-- Exact implicit 1D second-order ODE for cumulative recovered `R(t)`, exact local quadratic
curvature and cubic skewness at an interior prevalence peak, strict negativity of the fifth
derivative whenever the third derivative vanishes, and second-order Taylor approximation. -/
def Target : Prop :=
  ∀ (U : Set ℝ) (_hU : IsOpen U) (_hconn : IsPreconnected U)
    (b k g M : ℝ) (_hb : 0 < b) (_hk : 0 < k) (_hg : 0 < g)
    (S E I R : ℝ → ℝ), Flow U b k g S E I R →
    0 ∈ U → S 0 = M - 1 → E 0 = 0 → I 0 = 1 → R 0 = 0 →
    (deriv R 0 = g ∧ ∀ t ∈ U,
      S t = (M - 1) * Real.exp (-(b / g) * R t) ∧
      deriv (deriv R) t = k * g * (M - R t - (M - 1) * Real.exp (-(b / g) * R t)) - (k + g) * deriv R t ∧
      I t = deriv R t / g ∧ (deriv I t = 0 ↔ deriv (deriv R) t = 0)) ∧
    ∀ t ∈ U, 0 < S t → 0 < I t → deriv I t = 0 → b * S t < g →
      deriv (deriv I) t = curvature b k g (S t) (I t) ∧
      deriv (deriv (deriv I)) t = cubic b k g (S t) (I t) ∧
      (deriv (deriv (deriv I)) t = 0 →
        deriv (deriv (deriv (deriv (deriv I)))) t < 0) ∧
      (fun z => I z - (I t + curvature b k g (S t) (I t) / 2 * (z - t) ^ 2))
        =o[𝓝 t] (fun z => (z - t) ^ 2)

/-- Non-vacuity witness: `M = 1`, `b = k = g = 1`, `S = E = 0`, `I(t) = exp(-t)`, `R(t) = 1 - exp(-t)` on `ℝ`. -/
theorem nonvacuous :
    ∃ (U : Set ℝ) (b k g M : ℝ) (S E I R : ℝ → ℝ),
      IsOpen U ∧ IsPreconnected U ∧ 0 < b ∧ 0 < k ∧ 0 < g ∧
      Flow U b k g S E I R ∧ 0 ∈ U ∧ S 0 = M - 1 ∧ E 0 = 0 ∧ I 0 = 1 ∧ R 0 = 0 := by
  refine ⟨Set.univ, 1, 1, 1, 1, fun _ => 0, fun _ => 0, fun t => Real.exp (-t),
    fun t => 1 - Real.exp (-t), isOpen_univ, isPreconnected_univ,
    zero_lt_one, zero_lt_one, zero_lt_one, ?_, trivial, by norm_num, rfl, by simp, by simp⟩
  intro t _
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
    have h : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact h.congr_deriv (by ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
  · exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
  · exact hexp.congr_deriv (by ring)
  · have hsub : HasDerivAt (fun x : ℝ => (1 : ℝ) - Real.exp (-x)) (0 - -Real.exp (-t)) t :=
      (hasDerivAt_const t (1 : ℝ)).sub hexp
    exact hsub.congr_deriv (by ring)

end BioProblems.Statements.SEIRPrevalencePeak
