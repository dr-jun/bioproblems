import BioProblems.Statements.HepaticTenderFrontier
open BioProblems.Statements.HepaticTenderFrontier

namespace BioProblems.Proofs.HepaticTenderFrontier

/- PMC12250602 · Willingness-to-pay threshold, Tables 2–3, Fig. 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12250602/ -/
theorem solution_tender (w : ℝ) (hw : 0 ≤ w) :
    net w 15.76 41802.23 < net w 17.77 40051.29 ∧
    net w 17.77 40051.29 < net w 18.37 39898.68 ∧
    net w 18.37 39898.68 < net w 18.44 39803.98 := by
  unfold net
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem solution_regular (w : ℝ) (hw : 0 ≤ w) :
    net w 17.77 60629.38 < net w 18.37 60425.61 ∧
    net w 18.37 60425.61 - net w 15.76 41802.23 = 2.61*(w-1862338/261) ∧
    net w 18.44 62848.86 - net w 18.37 60425.61 = 0.07*(w-242325/7) ∧
    (1862338/261 : ℝ) < 12500 ∧ (12500 : ℝ) < 242325/7 ∧ (242325/7 : ℝ) < 37500 := by
  unfold net
  refine ⟨by linarith,by ring,by ring,by norm_num,by norm_num,by norm_num⟩

theorem solution_upper_sensitivity :
    net 37500 18.4351 62848.86 < net 37500 18.3749 60425.61 ∧
    net 37500 18.44 62848.86 > net 37500 18.37 60425.61 := by norm_num [net]

theorem solution_not_all_incremental :
    (18623.38 : ℝ) < 12720.2 * 2.61 ∧ (21046.63 : ℝ) < 12720.2 * 2.68 ∧
    (2423.25 : ℝ) > 12720.2 * 0.07 := by norm_num

theorem solution_no_other_frontier :
    (39803.98 : ℝ) < 39898.68 ∧ (39803.98 : ℝ) < 40051.29 ∧
    (18.44 : ℝ) > 18.37 ∧ (18.44 : ℝ) > 17.77 := by norm_num

end BioProblems.Proofs.HepaticTenderFrontier
