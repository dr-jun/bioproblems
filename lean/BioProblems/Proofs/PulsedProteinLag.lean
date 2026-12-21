import BioProblems.Statements.PulsedProteinLag
open BioProblems.Statements.PulsedProteinLag

namespace BioProblems.Proofs.PulsedProteinLag

/- PMC12312522 · Eqs. 1–18, 21–36 and MDM2 example · https://pmc.ncbi.nlm.nih.gov/articles/PMC12312522/ -/
theorem solution_average {a b t h m p A : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t)
    (hm : a*(t+h*A-m)=0) (hp : b*(m-p)=0) :
    m/t = 1+(h/t)*A ∧ p/t = m/t := by
  have hu := (mul_eq_zero.mp hm).resolve_left ha.ne'
  have hv := (mul_eq_zero.mp hp).resolve_left hb.ne'
  constructor
  · field_simp
    linarith
  · rw [sub_eq_zero.mp hv]

theorem solution_counterexample :
    up (1/2) = down 1 ∧ down (1/2) = up 1 ∧
    up (5/6) < up 1 ∧ down (5/6) > up (1/2) := by
  norm_num [down, up]

theorem solution_exact_extrema (y : ℝ) :
    4/9 ≤ up y ∧ down y ≤ 5/9 ∧ (up y = 4/9 ↔ y = 5/6) := by
  unfold down up
  have h := sq_nonneg (y-5/6)
  refine ⟨by nlinarith,by nlinarith,?_⟩
  constructor
  · intro hv
    have : (y-5/6)^2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
  · rintro rfl
    norm_num

theorem solution_wave_equations (y : ℝ) :
    (-y)*(-4/3+8/5*y) = 2*((1-2/3*y)-up y) ∧
    (-y)*(4/3-8/5*y) = 2*(2/3*y-down y) := by
  unfold down up
  constructor <;> ring

theorem solution_off_stationary {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : 0 < u) (h : b*(u-v)=0) :
    u=v ∧ b*(-a*u-b*(u-v)) < 0 := by
  have he := (mul_eq_zero.mp h).resolve_left hb.ne'
  rw [h, sub_zero]
  exact ⟨sub_eq_zero.mp he, mul_neg_of_pos_of_neg hb (mul_neg_of_neg_of_pos (by linarith) hu)⟩

theorem solution_first_counterexample :
    (1-(1/2:ℝ))^2 < (2/3:ℝ) - 3/4*(2/3:ℝ)^2 ∧
    (2/3:ℝ) - 3/4*(2/3:ℝ)^2 = 1/3 := by norm_num

theorem solution_first_max (y : ℝ) : y - 3/4*y^2 ≤ 1/3 := by
  nlinarith [sq_nonneg (y-2/3)]

theorem solution_strict_lag {m p a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b*(m-p)=0) (hm : m < 1) :
    0 < b*(a*(1-m)-b*(m-p)) := by
  rw [h,sub_zero]
  exact mul_pos hb (mul_pos ha (sub_pos.mpr hm))

end BioProblems.Proofs.PulsedProteinLag
