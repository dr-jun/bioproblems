import BioProblems.Statements.TumourTransportThreshold
open BioProblems.Statements.TumourTransportThreshold

namespace BioProblems.Proofs.TumourTransportThreshold

/- arXiv 1508.00437, Linear Stability Analysis, shapeperturbation:ODE, K1computed, criticalA:specificchoice and signXY
   https://arxiv.org/src/1508.00437 -/

theorem solution_residual (w c b y χ : ℝ) :
    shapeRate (printedShift w c b y χ) w c b y χ = w*c*y/5 ∧
    shapeRate (trueShift w c b y χ) w c b y χ = 0 := by
  unfold shapeRate trueShift printedShift
  constructor <;> ring

theorem solution_sign_reversal (w c b y : ℝ) (hw : 0 < w) (hc : 0 < c)
    (hb : y < b) (hr : b < 3*y) :
    trueShift w c b y (3/10) < 0 ∧ 0 < printedShift w c b y (3/10) := by
  unfold trueShift printedShift
  constructor
  · exact mul_neg_of_pos_of_neg (by have := sub_pos.mpr hb; positivity) (by norm_num)
  · exact mul_pos (by positivity) (by linarith)

theorem solution_turan_reduction (u v j w q n : ℝ)
    (hv : 0 < v) (hj : 0 < j) (hq : 0 < q)
    (hr : v-w = 2*n*j/q) (ht : u*j < v^2) :
    u/v/(2*n+q*w/j) < 1/q := by
  have he : 2*n+q*w/j = q*v/j := by
    have ha := (eq_div_iff hq.ne').mp hr
    field_simp
    linarith
  rw [he]
  field_simp
  exact ht

theorem solution_transport_switch (w v c b y χ p : ℝ) (hw : w < v)
    (hc : 0 < c) (hb : y < b) :
    (w*c*(b-y)*(p-χ) < v*c*(b-y)*(p-χ) ↔ χ < p) ∧
    (w*c*(b-y)*(p-χ) = v*c*(b-y)*(p-χ) ↔ χ = p) := by
  have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hw hc) (sub_pos.mpr hb)
  constructor
  · constructor
    · intro hl
      by_contra! hn
      exact hl.not_ge (mul_le_mul_of_nonpos_right h.le (sub_nonpos.mpr hn))
    · intro hl
      exact mul_lt_mul_of_pos_right h (sub_pos.mpr hl)
  · constructor
    · intro he
      have hz : (w*c*(b-y)-v*c*(b-y))*(p-χ)=0 := by linear_combination he
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h.ne))).symm
    · intro he
      simp [he]

end BioProblems.Proofs.TumourTransportThreshold
