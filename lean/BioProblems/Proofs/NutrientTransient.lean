import BioProblems.Statements.NutrientTransient
open BioProblems.Statements.NutrientTransient

/- phi–initial, ass 1, weak form phi1–initial1, e10b, main/e49, w–z, e40.
   https://arxiv.org/src/2010.11108 -/
namespace BioProblems.Proofs.NutrientTransient
noncomputable section

theorem solution_reaction (w : ℝ) : reaction w (1+(2*w-1)/3) = 0 := by
  unfold reaction; ring
theorem solution_stationary (w : ℝ) (hw : w < 1) :
    w+2*w*(1-w)*reaction w (1+(2*w-1-1/(2*(1-w)))/3) = 0 := by
  unfold reaction
  have h : 0 < 1-w := by linarith
  field_simp
  ring
theorem solution_nutrient_mode (t x : ℝ) :
    Real.exp (-t)*(4-4*Real.exp (-4*t)*Real.cos (2*x)) -
    4*Real.exp (-t)*(1-Real.exp (-4*t))*Real.cos (2*x) =
      (8-supply (Real.sin x))*mode t x := by
  rw [Real.cos_two_mul']
  unfold mode supply
  nlinarith [congrArg (fun y : ℝ => y * Real.exp (-t)) (Real.sin_sq_add_cos_sq x)]
theorem solution_strict_failure (b C N : ℝ) (hb : 0 ≤ b) (hc : 0 < C)
    (hn : 4*Real.exp (-1)*C ≤ N) : C*Real.exp (-b) < N := by
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have h : 1 < 4*Real.exp (-1) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (one_lt_div (Real.exp_pos 1)).mpr he
  have h2 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith [mul_lt_mul_of_pos_right h hc, mul_le_mul_of_nonneg_left h2 hc.le]
theorem solution_weak_forcing (a v : ℝ) (ha : 0 < a) :
    a + v*0 ≠ 0 ∧ a*0+v*0 = 0 := by simp [ha.ne']
theorem solution_dissipation (w y z L B g p K J a : ℝ)
    (hw : 0 ≤ w) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hL : K+J ≤ a*(L-B)) (hg : B ≤ g) (hp : B ≤ p) :
    a*(-L*w) + (K*w-g*y) + (J*w-p*z) ≤ -B*(a*w+y+z) := by
  linarith [mul_le_mul_of_nonneg_right hL hw, mul_le_mul_of_nonneg_right hg hy,
    mul_le_mul_of_nonneg_right hp hz]
theorem solution_threshold (g p : ℝ) (hg : 0 < g) (hp : 0 < p) :
    min (0:ℝ) (min (g/2) (p/2)) = 0 := by
  exact min_eq_left (le_min (by linarith) (by linarith))

end
end BioProblems.Proofs.NutrientTransient
