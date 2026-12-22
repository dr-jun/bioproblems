import BioProblems.Statements.IntravitrealMass

noncomputable section
namespace BioProblems.Proofs.IntravitrealMass
open BioProblems.Statements.IntravitrealMass

open MeasureTheory Metric
theorem solution_printed (x : Eye) (r : ℝ) : volume (sphere x r) = 0 :=
  Measure.addHaar_sphere volume x r
theorem solution_ball (x : Eye) (r : ℝ) (hr : 0 < r) : 0 < volume (closedBall x r) :=
  lt_of_lt_of_le (measure_ball_pos volume x hr) (measure_mono ball_subset_closedBall)
theorem solution_pressure {k μ g : ℝ} (hk : 0 < k) (hm : 0 < μ) (hg : g ≠ 0) :
    0 < (k/μ*g)*g ∧ (-k/μ*g)*g < 0 := by
  have h := mul_pos (div_pos hk hm) (sq_pos_of_ne_zero hg)
  rw [neg_div]
  constructor <;> linarith
theorem solution_exchange (left right exchange : ℝ) :
    (-left-exchange)+(exchange-right) = -(left+right) := by ring
theorem solution_split {a b δ : ℝ} (hp : 0 < δ) (hb : δ < b) :
    a+δ+(b-δ)=a+b ∧ 0 < b-δ ∧ a+δ ≠ a := by
  exact ⟨by ring, by linarith, by linarith⟩

end BioProblems.Proofs.IntravitrealMass
