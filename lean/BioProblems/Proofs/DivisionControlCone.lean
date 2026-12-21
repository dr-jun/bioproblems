import BioProblems.Statements.DivisionControlCone
open BioProblems.Statements.DivisionControlCone

namespace BioProblems.Proofs.DivisionControlCone

/- Fig. 3, Methods Eqs. (13)–(36), mixed and asymmetric steady states
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4689538.1/PMC4689538.1.xml -/

theorem solution_threshold (L x y v t : ℝ) (hL : 0 < L) :
    0 < traceGap L x y v t ↔
    (y < x ∧ v/(2*L*(x-y)) < t) ∨ (x < y ∧ t < v/(2*L*(x-y))) ∨ (x=y ∧ v<0) := by
  unfold traceGap
  rcases lt_trichotomy x y with h|h|h
  · have hn := mul_neg_of_pos_of_neg (show 0 < 2*L by positivity) (sub_neg.mpr h)
    rw [lt_div_iff_of_neg hn]
    simp only [not_lt.mpr h.le, h.ne, false_and, h, true_and, false_or, or_false]
    constructor <;> intro a <;> linarith
  · subst y
    simp
  · have hp := mul_pos (show 0 < 2*L by positivity) (sub_pos.mpr h)
    rw [div_lt_iff₀ hp]
    simp only [not_lt.mpr h.le, h.ne', false_and, h, true_and, or_false]
    constructor <;> intro a <;> linarith

theorem solution_printed_direction :
    0 < traceGap 1 0 1 (-1) (1/4) ∧ ¬ ((-1:ℝ)/(2*1*(0-1)) < 1/4) := by
  norm_num [traceGap]

theorem solution_variance_order (L x y u v s t : ℝ) :
    numI L x y u v t * traceGap L x y v s - numI L x y u v s * traceGap L x y v t =
      2*L*(t-s)*y*v*(v-u-4*L*y) ∧
    numJ L x y u v t * traceGap L x y v s - numJ L x y u v s * traceGap L x y v t =
      2*L*(t-s)*(x*u-delta x y u v)*(v-u-4*L*y) := by
  unfold numI numJ traceGap delta
  constructor <;> ring

theorem solution_jacobian (L x y u v s : ℝ) :
    (-2*L*s*x)*(2*L*s*y+v) - (-2*L*s*y)*(2*L*s*x+u) = 2*L*s*delta x y u v := by
  unfold delta
  ring

end BioProblems.Proofs.DivisionControlCone
