import BioProblems.Statements.DualResistanceClock

open BioProblems.Statements.DualResistanceClock

/- TrackBNine · Eqs. 1–2, 23–30
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12913912.1/PMC12913912.1.xml -/
namespace BioProblems.Proofs.DualResistanceClock
noncomputable section

theorem solution_contact (g r A B : ℝ) (h : 0 ≤ g*r) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    (∃ a b : ℝ, 0 ≤ a ∧ a ≤ A ∧ 0 ≤ b ∧ b ≤ B ∧ demand g r a b = 0) ↔
    g*r ≤ A+B := by
  unfold demand
  constructor
  · rintro ⟨a,b,_,hu,_,hv,he⟩
    linarith
  · intro h1
    by_cases hc : g*r ≤ A
    · exact ⟨g*r,0,h,hc,le_rfl,hb,by ring⟩
    · exact ⟨A,g*r-A,ha,le_rfl,by linarith,by linarith,by ring⟩

theorem solution_cap (k cap S : ℝ) (hk : 0 < k) (hs : S ≤ cap) :
    margin k cap ≤ 1 - S/k := by
  unfold margin
  exact sub_le_sub_left (div_le_div_of_nonneg_right hs hk.le) 1

theorem solution_upper (x cap g r t q : ℝ) (hx : 0 < x) (hg : 0 < g) (hr : 0 < r)
    (hc : g*t ≤ q) (h : x*Real.exp (r*q) ≤ cap) :
    t ≤ Real.log (cap/x)/(r*g) := by
  have hp : Real.exp (r*q) ≤ cap/x := (le_div_iff₀ hx).mpr (by rwa [mul_comm])
  apply (le_div_iff₀ (mul_pos hr hg)).mpr
  have e := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hp)).mpr hp
  nlinarith [mul_le_mul_of_nonneg_left hc hr.le]

theorem solution_zero_duration (t x g r : ℝ) (ht : 0 < t) (hx : 0 < x)
    (hg : 0 < g) (hr : 0 < r) (h : x*Real.exp (r*(g*t)) ≤ x) : False := by
  have h1 := solution_upper x x g r t (g*t) hx hg hr le_rfl h
  rw [div_self hx.ne',Real.log_one,zero_div] at h1
  linarith

theorem solution_infinite_barrier (x y z w a b c d : ℝ)
    (h1 : x = 0 ∨ a ≤ 0) (h2 : y = 0 ∨ b ≤ 0) (h3 : z = 0 ∨ c ≤ 0)
    (h4 : w = 0 ∨ d ≤ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    x*a+y*b+z*c+w*d ≤ 0 := by
  have aux : ∀ (t r : ℝ), 0 ≤ t → t = 0 ∨ r ≤ 0 → t*r ≤ 0 := by
    rintro t r ht (he|hr)
    · simp [he]
    · exact mul_nonpos_of_nonneg_of_nonpos ht hr
  linarith [aux x a hx h1, aux y b hy h2, aux z c hz h3, aux w d hw h4]

theorem solution_finite_barrier (x cap g r D t q U : ℝ) (hx : 0 < x)
    (hr : 0 ≤ r) (hm : 0 < r*g-D) (hc : g*t ≤ q) (hu : U ≤ D*t)
    (h : x*Real.exp (r*q-U) ≤ cap) : t ≤ Real.log (cap/x)/(r*g-D) := by
  have hp : Real.exp (r*q-U) ≤ cap/x := (le_div_iff₀ hx).mpr (by rwa [mul_comm])
  apply (le_div_iff₀ hm).mpr
  have e := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hp)).mpr hp
  nlinarith [mul_le_mul_of_nonneg_left hc hr]

theorem solution_strict_failure (q a b : ℝ) (hg : 1/2 ≤ q)
    (ha : a ≤ 51/100) (hb : b ≤ 51/100) :
    1 < (Real.exp (q-a-b)+Real.exp (q-a)+Real.exp (q-b)+Real.exp q)/4 := by
  have h1 : 5/4 ≤ Real.exp (q/2) := by linarith [Real.add_one_le_exp (q/2)]
  have h2 : (25:ℝ)/16 ≤ Real.exp q := by
    rw [show q = q/2+q/2 by ring, Real.exp_add]
    nlinarith
  linarith [Real.add_one_le_exp (q-a-b),Real.add_one_le_exp (q-a),
    Real.add_one_le_exp (q-b)]

theorem solution_counter : (0:ℝ) < 1/2 ∧
    demand (margin 2 1) 1 (1/8) (1/8) > 0 ∧
    0 < Real.log 3 := by
  exact ⟨by norm_num, by norm_num [demand,margin],Real.log_pos (by norm_num)⟩

end
end BioProblems.Proofs.DualResistanceClock
