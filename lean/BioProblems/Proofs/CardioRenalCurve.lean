import BioProblems.Statements.CardioRenalCurve

namespace BioProblems.Proofs.CardioRenalCurve
open BioProblems.Statements.CardioRenalCurve

theorem solution_pressure_reverse : StrictAnti contractionValue := by
  intro x y h
  unfold contractionValue
  exact add_lt_add_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (by norm_num)) _

theorem solution_jump (x y : ℝ) (hx : 1.97 < x) (hy : y < 1.2) :
    5 < 6.67*(x-y) := by linarith

theorem solution_continuation (b p m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    let f := fun v : ℝ => p + (m/b)*(1-Real.exp (-b*(v-15)))
    f 15=p ∧ StrictMono f := by
  dsimp
  constructor
  · simp
  · intro x y h
    have g : -b*(y-15) < -b*(x-15) := by nlinarith
    exact add_lt_add_right (mul_lt_mul_of_pos_left
      (sub_lt_sub_left (Real.exp_lt_exp.mpr g) 1) (div_pos hm hb)) _

theorem solution_filter (c i o u v k : ℝ) (hk : 0 < k) :
    k*((c-u)-(i-v)-o)<k*(c-i-o) ↔ v<u := by
  rw [mul_lt_mul_iff_right₀ hk]
  constructor <;> intro h <;> linarith

theorem solution_cap (d b r : ℝ) (hb : b ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    b ≤ d-(d-b)*r ∧ d-(d-b)*r ≤ d := by constructor <;> nlinarith

theorem solution_absence (s x : ℝ) (h : s < 1) :
    (if s ≥ 1 then x*(s-1) else 0)=0 := if_neg (not_le.mpr h)

end BioProblems.Proofs.CardioRenalCurve
