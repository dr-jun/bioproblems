import BioProblems.Statements.CystatinClearanceScore

noncomputable section
namespace BioProblems.Proofs.CystatinClearanceScore
open BioProblems.Statements.CystatinClearanceScore

theorem solution_decision (x y t : ℝ) (h : x < y) :
    improvement x y t ↔ 2*t < x+y := by
  unfold improvement
  have e : (y-t)^2-(x-t)^2 = (y-x)*(x+y-2*t) := by ring
  rw [← sub_pos,e,mul_pos_iff_of_pos_left (sub_pos.mpr h),sub_pos]

theorem solution_tied_scores (a b : ℝ) (h : a < b) :
    improvement a b a ∧ improvement b a b := by
  unfold improvement
  constructor <;> nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne),
    sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne')]

theorem solution_renal_scores :
    (-612:ℝ)/10 - (-221/10) = -391/10 ∧
    (-823:ℝ)/10 - (-612/10) = -211/10 ∧
    (285:ℝ)/10 - 17 = 115/10 ∧ (285/10-17)/(285/10:ℝ) = 23/57 ∧
    (67:ℝ)/100+1/100 < 75/100 := by norm_num

theorem solution_log_elasticities (g a h b : ℝ) :
    (80*g+69*a=80*h+69*b) ↔ 80*(g-h)=69*(b-a) := by
  constructor <;> intro e <;> linarith

end BioProblems.Proofs.CystatinClearanceScore
