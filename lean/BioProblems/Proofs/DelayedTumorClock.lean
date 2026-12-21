import BioProblems.Statements.DelayedTumorClock
open BioProblems.Statements.DelayedTumorClock

namespace BioProblems.Proofs.DelayedTumorClock

/- eq:KPcells, eq:KPil, jump matrix ν, propensities 1–6, fig:C0.035-pdf · https://arxiv.org/abs/1208.3855 -/
theorem solution_drift (r b n e : ℝ) :
    drift n r b e = r*(1+b)*n-r*b*n^2-e := by unfold drift; ring
theorem solution_singleton (r b e : ℝ) (he : 0<e) :
    drift 1 r b e < drift 1 r b 0 ∧ r*b*1*(1-1)=0 := by
  unfold drift
  constructor <;> linarith
theorem solution_clock (s p : ℝ) (hs : 0<s) (hp : 0<p) : s*(1-p)<s := by
  nlinarith

end BioProblems.Proofs.DelayedTumorClock
