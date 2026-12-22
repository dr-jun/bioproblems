import BioProblems.Statements.GammaRaceTransition
open BioProblems.Statements.GammaRaceTransition

namespace BioProblems.Proofs.GammaRaceTransition

/- arXiv:2402.19045v1 · Constant environment, pext, Fig. 2b, periodic branching equation · https://arxiv.org/abs/2402.19045v1 -/
theorem solution_roots (p h : ℝ) : pg p h = h ↔ h = 1 ∨ (1-p)*h = p := by
  have e : pg p h - h = (h-1)*((1-p)*h-p) := by unfold pg; ring
  rw [← sub_eq_zero, e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

theorem solution_extinction (p h : ℝ) (hp : 1/2 ≤ p) (hp' : p ≤ 1)
    (hh : h ≤ 1) (eq : pg p h = h) : h = 1 := by
  rcases (solution_roots p h).mp eq with r|r
  · exact r
  have a : p = 1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hh)]
  rw [a] at r
  linarith

theorem solution_minimum (p : ℝ) (h0 : 0 ≤ p) (hp : p < 1/2) :
    0 ≤ p/(1-p) ∧ p/(1-p) < 1 ∧ pg p (p/(1-p)) = p/(1-p) ∧
    ∀ h : ℝ, pg p h = h → p/(1-p) ≤ h := by
  have h : 0 < 1-p := by linarith
  have r : p/(1-p) < 1 := (div_lt_iff₀ h).mpr (by linarith)
  refine ⟨by positivity, r, (solution_roots _ _).mpr (.inr (by field_simp)), ?_⟩
  intro x e
  rcases (solution_roots _ _).mp e with hx|hx
  · exact r.le.trans_eq hx.symm
  · exact (div_le_iff₀ h).mpr (by linarith)

theorem solution_density (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (ht : 1 < t) :
    a*b*(1-t)/(b+a*t)+a*b*(t-1)/(b*t+a) < 0 ↔ a < b := by
  have t0 : 0 < t := by linarith
  have e : a*b*(1-t)/(b+a*t)+a*b*(t-1)/(b*t+a) =
      a*b*(t-1)^2/((b+a*t)*(b*t+a))*(a-b) := by field_simp; ring
  have h : 0 < a*b*(t-1)^2/((b+a*t)*(b*t+a)) := by have := sub_pos.mpr ht; positivity
  rw [e, ← mul_zero (a*b*(t-1)^2/((b+a*t)*(b*t+a))), mul_lt_mul_iff_right₀ h, sub_neg]

theorem solution_chapman : ((1/2 : ℝ)⁻¹ > 1) ∧ (1/2 : ℝ)^1 = 1/2 := by norm_num

theorem solution_period (A B C : ℝ) (h : A*B < 1) :
    ∀ w : ℝ, period A B C w = w ↔ w = (A*(1-B)+C)/(1-A*B) := by
  intro w
  rw [eq_div_iff (by linarith : 1-A*B ≠ 0)]
  unfold period
  constructor <;> intro he <;> linarith

theorem solution_equal_rates (t : ℝ) (ht : 0 < t) :
    (1 : ℝ) - (4-4)/(2-4-(2+4)) = 1 ∧ period 1 (1/2) t (1+2*t) = 1+2*t ∧
    1/(1+2*t) < 1 := by
  exact ⟨by norm_num, by unfold period; ring, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

end BioProblems.Proofs.GammaRaceTransition
