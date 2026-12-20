import BioProblems.Statements.StrictPeakPenalty
open BioProblems.Statements.StrictPeakPenalty

/- Eqs. (1)–(16), optimal control section after Fig. 4, integral with fourth power and 28-day horizon.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10101497.1/PMC10101497.1.xml -/
namespace BioProblems.Proofs.StrictPeakPenalty
noncomputable section

-- p r is the peak of the trajectory after scaling both inputs by r.
theorem solution_strict (p : ℝ → ℝ) (m : ℝ)
    (hp : ContinuousAt p 1) (h : p 1 < 5) (hm : 0 < m) :
    ∃ r, better p m r := by
  obtain ⟨δ,hd,cl⟩ := Metric.continuousAt_iff.mp hp (5-p 1) (by linarith)
  obtain ⟨r,hr,hu⟩ := exists_between (show max (0:ℝ) (1-δ) < 1 by
    exact max_lt (by norm_num) (by linarith))
  obtain ⟨hl,hb⟩ := max_lt_iff.mp hr
  have near : dist r 1 < δ := by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  have hv := cl near
  rw [Real.dist_eq,abs_lt] at hv
  exact ⟨r,hl,hu,by linarith [hv.2],by nlinarith⟩

theorem solution_tracking (a b c : ℝ) :
    (a-c)^2-(b-c)^2=(a-b)*(a+b-2*c) := by ring

theorem solution_penalty (x : ℝ) (hx : 0 < x) :
    2*x+0=x+x ∧ (2*x)^4 + 0^4 > x^4+x^4 := by
  constructor
  · ring
  · nlinarith [show 0 < x^4 by positivity]

end
end BioProblems.Proofs.StrictPeakPenalty
