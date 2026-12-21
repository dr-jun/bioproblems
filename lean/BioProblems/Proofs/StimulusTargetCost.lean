import BioProblems.Statements.StimulusTargetCost
open BioProblems.Statements.StimulusTargetCost

namespace BioProblems.Proofs.StimulusTargetCost

/- Methods, SQUAD model (1)–(3), D2D (4), External Stimuli Framework, Results
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11068525.1/PMC11068525.1.xml -/

theorem solution_stationary (A d α m : ℝ) (hA : 0 < A)
    (hm : α=2*d*A*Real.exp (-2*d*m)) (v : ℝ) :
    envelope A d α m ≤ envelope A d α v := by
  have hx := Real.add_one_le_exp (-2*d*(v-m))
  have hh := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ A*Real.exp (-2*d*m) by positivity)
  have he : Real.exp (-2*d*v) = Real.exp (-2*d*m)*Real.exp (-2*d*(v-m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold envelope
  rw [he,hm]
  linarith

theorem solution_inactive (A d α v : ℝ) (ha : 0 < A) (hv : 0 ≤ v)
    (hk : 2*d*A ≤ α) : envelope A d α 0 ≤ envelope A d α v := by
  unfold envelope
  simp only [mul_zero,Real.exp_zero,mul_one,add_zero]
  linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-2*d*v)) ha.le,
    mul_le_mul_of_nonneg_right hk hv]

theorem solution_strict_gap (A d u v : ℝ) (ha : 0 < A) (hd : 0 < d) (hu : u<v) :
    A*Real.exp (-2*d*v) < A*Real.exp (-2*d*u) := by
  apply mul_lt_mul_of_pos_left _ ha
  apply Real.exp_strictMono
  nlinarith

end BioProblems.Proofs.StimulusTargetCost
