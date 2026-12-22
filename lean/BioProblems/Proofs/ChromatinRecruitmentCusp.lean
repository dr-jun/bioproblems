import BioProblems.Statements.ChromatinRecruitmentCusp

namespace BioProblems.Proofs.ChromatinRecruitmentCusp

/- 1401.2749 · Model, Eqs. e1–e2 and ma1–ma2, Asymmetry and cusp catastrophe, Figs. 1–2 · https://arxiv.org/abs/1401.2749 -/
open BioProblems.Statements.ChromatinRecruitmentCusp

theorem solution_reduction (a b t : ℝ) (ht : 0 < t) :
    let D := t^2+t+1
    fx a b (t^2/D) (1/D) = -t*poly a b t/D^2 ∧
    fx b a (1/D) (t^2/D) = poly a b t/D^2 := by
  have hp : 0 < t^2+t+1 := by positivity
  dsimp [fx, poly]
  constructor <;> field_simp <;> ring

theorem solution_positive (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : poly a b t = 0) :
    0 < t := by
  by_contra! hn
  unfold poly at hp
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg t),
    mul_nonneg ha (sq_nonneg t), mul_nonpos_of_nonneg_of_nonpos hb hn]

theorem solution_fold (a b t : ℝ) (ht : 0 < t) :
    (poly a b t = 0 ∧ cubicSlope a b t = 0) ↔ (a*t^2 = 2*t^3+1 ∧ b*t=t^3+2) := by
  unfold poly cubicSlope
  constructor
  · rintro ⟨h,k⟩
    constructor
    · linear_combination h - t*k
    · linear_combination 2*h - t*k
  · rintro ⟨h,k⟩
    constructor
    · linear_combination k-h
    · apply mul_left_cancel₀ ht.ne'
      linear_combination k - 2*h

theorem solution_factor (t z : ℝ) (ht : 0 < t) :
    poly (2*t+1/t^2) (t^2+2/t) z = (z-t)^2*(z-1/t^2) := by
  unfold poly
  field_simp
  ring

theorem solution_threshold (b t : ℝ) (ht : 0 < t) (hb : b*t=t^3+2) :
    3 ≤ b ∧ (b = 3 ↔ t = 1) := by
  have h : (b-3)*t=(t-1)^2*(t+2) := by linear_combination hb
  constructor
  · have hn : 0 ≤ (b-3)*t := h.symm ▸ (show 0 ≤ (t-1)^2*(t+2) by positivity)
    nlinarith
  · constructor
    · intro he
      have h0 : (t-1)^2*(t+2)=0 := by rw [← h, he]; ring
      have hx := (mul_eq_zero.mp h0).resolve_right (by linarith)
      nlinarith
    · intro he
      rw [he] at hb
      linarith

theorem solution_fold_order (t : ℝ) (ht : 0 < t) :
    (2*t+1/t^2)-(t^2+2/t) = -(t-1)^3*(t+1)/t^2 := by field_simp; ring

theorem solution_cusp (h m : ℝ) (hh : -(2/3) ≤ h) :
    Vdot h m ≤ -6*h^2 := by
  unfold Vdot
  nlinarith [mul_nonneg (show 0 ≤ 6+9*h by linarith) (sq_nonneg h)]

theorem solution_zero_set (m : ℝ) (hm : m ≠ 0) : 0 < 3*m^2/2 := by positivity

theorem solution_event : (1/10:ℝ) - 0 ≠ 1 := by norm_num

theorem solution_step_size (n i j : ℝ) :
    ((i+1)-j)/n - (i-j)/n = 1/n := by rw [← sub_div]; ring

theorem solution_three_at_equal (c z : ℝ) :
    poly c c z=(z-1)*(z^2+(1-c)*z+1) := by unfold poly; ring

theorem solution_dulac (A B : ℝ) (ha : 0 < A) (hb : 0 < B) :
    -(1/B)-1/A^2-1/A-1/B^2 < 0 := by
  have h : 0 < 1/B+1/A^2+1/A+1/B^2 := by positivity
  linarith

theorem solution_branch_derivative (b t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun z : ℝ => (z^3+b*z-1)/z^2) ((t^3-b*t+2)/t^3) t := by
  have h := ((((hasDerivAt_id' t).pow 3).add ((hasDerivAt_id' t).const_mul b)).sub_const 1).div
    ((hasDerivAt_id' t).pow 2) (pow_ne_zero 2 ht.ne')
  have he : (t^3-b*t+2)/t^3 =
      ((3*t^2*1+b*1)*t^2-(t^3+b*t-1)*(2*t^1*1))/(t^2)^2 := by
    field_simp
    ring
  rw [he]
  simpa using! h

end BioProblems.Proofs.ChromatinRecruitmentCusp
