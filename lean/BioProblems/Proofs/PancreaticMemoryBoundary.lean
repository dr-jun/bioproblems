import BioProblems.Statements.PancreaticMemoryBoundary
open BioProblems.Statements.PancreaticMemoryBoundary

namespace BioProblems.Proofs.PancreaticMemoryBoundary

/- Eqs. (1)–(12), reduced system (13)–(18), treatment effects and sensitivity analysis
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8594222.1/PMC8594222.1.xml -/

theorem solution_viability_failure (h k z : ℝ) (hh : 0<h) (hk : 0<k) (hz : 0<z) :
    lossAtZero h k z<0 := by
  unfold lossAtZero
  exact mul_neg_of_neg_of_pos (by linarith) (Real.log_pos (by nlinarith))

theorem solution_absorb (c h k z : ℝ) (hc : c=0) :
    (if 0<c then lossAtZero h k z else 0) = 0 := by simp [hc]

theorem solution_finite_hit (x y t d : ℝ) (hd : 0<d)
    (ht : x/d<t) (h : y ≤ x-d*t) : y<0 := by
  rw [div_lt_iff₀ hd] at ht
  nlinarith

end BioProblems.Proofs.PancreaticMemoryBoundary
