import BioProblems.Statements.EsophagealCurveChoice
open BioProblems.Statements.EsophagealCurveChoice

namespace BioProblems.Proofs.EsophagealCurveChoice

/- PMC12450808 · Methods ICER, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12450808/ -/
theorem solution_interval (c q w : ℝ) (hc : 64577 ≤ c) (hq : q ≤ 0.59)
    (hl : 50000 ≤ w) (hu : w ≤ 100000) : 5577 ≤ loss c q w := by
  unfold loss
  linarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ w by linarith)]

theorem solution_subgroup (w : ℝ) (hl : 50000 ≤ w) (hu : w ≤ 100000) :
    0 < loss 73184 0.58 w ∧ loss 73184 0.58 w < loss 67109 0.38 w := by
  unfold loss
  constructor <;> linarith

theorem solution_threshold (w c q rebate : ℝ) :
    (loss (c-rebate) q w ≤ 0 ↔ loss c q w ≤ rebate) ∧
    (loss (c-rebate) q w = 0 ↔ loss c q w = rebate) := by
  unfold loss
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_envelope (w : ℝ) (hl : 50000 ≤ w) :
    loss 68196.10 0.40 w < loss 64578.48 0.27 w ∧
    loss 68196.10 0.40 w < loss 66503.19 0.33 w ∧
    loss 68196.10 0.40 w < loss 64980.37 0.27 w ∧
    loss 68196.10 0.40 w < loss 67221.83 0.34 w := by
  unfold loss
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem solution_curve_change (w : ℝ) :
    loss 68196.10 0.40 w - loss 67109.32 0.38 w = (54339-w)/50 := by
  unfold loss
  ring

theorem solution_exponential_counter (c q : ℝ) (hc : c ≤ 66503.185)
    (hq : 0.325 ≤ q) : c < 205779.5*q ∧ c < 205780*q := by
  constructor <;> linarith

theorem solution_weibull_counter (c q : ℝ) (hc : c ≤ 64578.485)
    (hq : 0.265 ≤ q) : c < 243910.5*q ∧ c < 243911*q := by
  constructor <;> linarith

theorem solution_ratio_repair :
    (0.315 : ℝ) < 66503.18/205780 ∧ (66503.18 : ℝ)/205780 < 0.325 ∧
    (0.255 : ℝ) < 64578.48/243911 ∧ (64578.48 : ℝ)/243911 < 0.265 ∧
    (66503.18 : ℝ)/(66503.18/205780) = 205780 ∧
    (64578.48 : ℝ)/(64578.48/243911) = 243911 := by norm_num

end BioProblems.Proofs.EsophagealCurveChoice
