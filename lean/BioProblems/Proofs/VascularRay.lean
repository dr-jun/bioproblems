import BioProblems.Statements.VascularRay

open BioProblems.Statements.VascularRay

/- TrackBNine · Eq. 8, Thms 3.1–3.2, Algorithm 1 and Thms 4.1–4.3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13087137.1/PMC13087137.1.xml -/
namespace BioProblems.Proofs.VascularRay
noncomputable section

theorem solution_ray (t : ℝ) :
    HasDerivAt volume (growth (volume t) (capacity t)) t ∧
    HasDerivAt capacity (4 * volume t - capacity t) t := by
  have hp : volume t ≠ 0 := (Real.exp_pos t).ne'
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : HasDerivAt volume (volume t) t := Real.hasDerivAt_exp t
  have eq : growth (volume t) (capacity t) = volume t := by
    unfold growth capacity
    rw [mul_div_cancel_right₀ _ hp]
    field_simp
    ring
  rw [eq, show 4 * volume t - capacity t = 2 * volume t by unfold capacity; ring]
  exact ⟨h, h.const_mul 2⟩

theorem solution_unbounded (B : ℝ) : ∃ t : ℝ, 0 < t ∧ B < volume t ∧ B < capacity t := by
  refine ⟨|B| + 1, by positivity, ?_⟩
  have he : |B| + 1 + 1 ≤ volume (|B|+1) := Real.add_one_le_exp _
  unfold capacity
  constructor <;> linarith [le_abs_self B, abs_nonneg B]

theorem solution_rectangle (b d v K : ℝ) (hb : 0 ≤ b) (hd : b ≤ d)
    (hv : v ≤ K) (hp : 0 ≤ K) : b*v-d*K ≤ 0 := by
  nlinarith

theorem solution_weighted_faces (b d l r V K B : ℝ) (hB : 0 < B)
    (hl : 0 < l) (hk : 0 < K) (hb : 0 ≤ b)
    (hV : V ≤ B) (hK : K ≤ r*B) (hs : b ≤ d*r) (hrate : l*Real.log r ≤ d) :
    l*B*Real.log (K/B)-d*B ≤ 0 ∧ b*V-d*(r*B) ≤ 0 := by
  have hj := Real.log_le_log (div_pos hk hB) ((div_le_iff₀ hB).mpr hK)
  have hx := (mul_le_mul_of_nonneg_left hj hl.le).trans hrate
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx hB.le]
  · nlinarith [mul_le_mul_of_nonneg_right hs hB.le, mul_le_mul_of_nonneg_left hV hb]

theorem solution_literal_first_step (h : ℝ) :
    1 + h/2 * (2 * 1 + 2 * 1) - (1+h) = h := by ring

theorem solution_corrected_gain :
    (-1/100:ℝ) < 0 ∧ (-1/100:ℝ)^2+(9/10:ℝ)^2 < 1 ∧
    1 < squareGain (-1/100) (9/10) := by norm_num [squareGain]

theorem solution_real_axis (z : ℝ) :
    (1+z+z^2/2)^2 < 1 ↔ -2 < z ∧ z < 0 := by
  have h : 0 < 1+z+z^2/2 := by nlinarith [sq_nonneg (z+1)]
  constructor
  · intro hh
    have : 1+z+z^2/2 < 1 := by nlinarith
    constructor <;> nlinarith [sq_nonneg z, sq_nonneg (z+2)]
  · rintro ⟨a,b⟩
    have : 1+z+z^2/2 < 1 := by nlinarith
    nlinarith

end
end BioProblems.Proofs.VascularRay
