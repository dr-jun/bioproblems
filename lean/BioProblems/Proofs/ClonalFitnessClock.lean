import BioProblems.Statements.ClonalFitnessClock
open BioProblems.Statements.ClonalFitnessClock

namespace BioProblems.Proofs.ClonalFitnessClock

/- Development of PACER, Estimation of passenger mutation rate, clone fitness and age, Extended Data
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10360040.1/PMC10360040.1.xml -/

theorem solution_single (m T s t a y : ℝ) (h : T < t) :
    meanCount m T s t a = y ↔ s=(y-a-m*T)/(t-T) := by
  rw [eq_div_iff (sub_pos.mpr h).ne']
  unfold meanCount
  constructor <;> intro he <;> linarith

theorem solution_pair :
    meanCount 1 20 2 60 0 = meanCount 1 40 3 60 0 ∧
    meanCount 1 20 2 61 0 ≠ meanCount 1 40 3 61 0 := by
  norm_num [meanCount]

theorem solution_two_times (m T s t r a : ℝ) (h : r < t) :
    (meanCount m T s t a-meanCount m T s r a)/(t-r)=s := by
  rw [div_eq_iff (sub_pos.mpr h).ne']
  unfold meanCount
  ring

theorem solution_prior_error (p : ℝ) (h : p^10=1/8192) : p < 1/2 := by
  by_contra! hp
  have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hp 10
  norm_num at this
  linarith

theorem solution_prior_correction (p : ℝ) : p = 2*(1-p) ↔ p=2/3 := by
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.ClonalFitnessClock
