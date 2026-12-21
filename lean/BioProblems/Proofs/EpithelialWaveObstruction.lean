import BioProblems.Statements.EpithelialWaveObstruction
open BioProblems.Statements.EpithelialWaveObstruction

namespace BioProblems.Proofs.EpithelialWaveObstruction

/- PMC4403800, Eqs. 18–28, Steady States & Traveling Fronts, Fig. 7 · https://doi.org/10.1016/j.jtbi.2010.05.029 -/
theorem solution_frame (a c x y : ℝ) (ha : 0 < a) (hc : 0 < c) (h : x^2 ≠ y^2) :
    source a c x ≠ source a c y := by
  intro he
  have ee := Real.exp_injective (mul_left_cancel₀ hc.ne' he)
  exact h (mul_left_cancel₀ (neg_ne_zero.mpr ha.ne') ee)

theorem solution_no_travelling_source (a c x v : ℝ) (ha : 0 < a) (hc : 0 < c) (hv : v ≠ 0) :
    ¬ (source a c x = source a c (x+v) ∧ source a c x = source a c (x+2*v)) := by
  rintro ⟨h1,h2⟩
  have u : x^2 = (x+v)^2 := by
    by_contra h
    exact solution_frame a c x _ ha hc h h1
  have w : x^2 = (x+2*v)^2 := by
    by_contra h
    exact solution_frame a c x _ ha hc h h2
  nlinarith [sq_pos_of_ne_zero hv]

theorem solution_true_threshold (k : ℝ) (hk : 0 < k) (n : ℕ) :
    hill k k n = 1/2 := by
  unfold hill
  rw [div_eq_iff (by positivity)]
  ring

theorem solution_spatial_rescaling (k X D p : ℝ) (hd : 0 < D) (hp : 0 < p) :
    k*(D/p)*(X*Real.sqrt (p/D))^2 = k*X^2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem solution_weighted_cut (l s g C : ℝ) :
    l+g*s < C ↔ l < C-g*s := by constructor <;> intro h <;> linarith

theorem solution_negative_radicand : (1:ℝ)/2 < 3/4 ∧ (3/4:ℝ)^2 - 1*(3/4) < 0 := by
  norm_num

theorem solution_gaussian_order {Φ : ℝ → ℝ} (hf : StrictMono Φ) {v w a : ℝ}
    (h : v < w) (ha : 0 < a) : Φ (-w*a) < Φ (-v*a) :=
  hf (mul_lt_mul_of_pos_right (neg_lt_neg h) ha)

theorem solution_scaled_counterexamples :
    (1:ℝ)+2*(1/2) ≠ 1+1/2 ∧ (2:ℝ) * 2 ≠ 2 := by norm_num

theorem solution_false_middle_root : (1 : ℝ)/3 ≠ 1 ∧ (1 : ℝ)/3 ≠ 1/2 := by norm_num

end BioProblems.Proofs.EpithelialWaveObstruction
