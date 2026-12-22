import BioProblems.Statements.DriverPathwayContexts
open BioProblems.Statements.DriverPathwayContexts

namespace BioProblems.Proofs.DriverPathwayContexts

/- PMC12349879, Methods, EntCDP and ModSDP, Eqs. (1)–(2) · https://pmc.ncbi.nlm.nih.gov/articles/PMC12349879/ -/
theorem solution_range (k j : ℝ) (hk : 1<k) (h : 1 ≤ j) (hu : j ≤ k) :
    0 ≤ antiPenalty k j ∧ antiPenalty k j ≤ 1 := by
  unfold antiPenalty
  exact ⟨div_nonneg (sub_nonneg.mpr hu) (by linarith),
    (div_le_one (by linarith : 0<k-1)).mpr (by linarith)⟩

theorem solution_extremes (k : ℝ) (hk : 1<k) :
    antiPenalty k 1=1 ∧ antiPenalty k k=0 := by
  unfold antiPenalty
  rw [div_self (sub_pos.mpr hk).ne',sub_self,zero_div]
  trivial

theorem solution_decline (k j : ℝ) :
    antiPenalty k j-antiPenalty k (j+1)=1/(k-1) := by unfold antiPenalty;ring

theorem solution_counter :
    15*Real.log 3-10*Real.log 2<15*Real.log 5-6*Real.log 2-9*Real.log 3 ∧
    (2:ℝ)/100-1/100<3/5-2/5 := by
  have h := Real.log_lt_log (by positivity : (0:ℝ)<3^24)
    (by norm_num : (3:ℝ)^24<5^15*2^4)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow,Real.log_pow,Real.log_pow] at h
  norm_num at h
  constructor <;> linarith

theorem solution_fixed_scale (x y s : ℝ) (hx : x<y) (hs : 0<s) :
    s*(1-y)-s*y<s*(1-x)-s*x := by nlinarith [mul_lt_mul_of_pos_left hx hs]

theorem solution_zero_hit (k : ℝ) (hk : 1<k) :
    antiPenalty k k=(0:ℝ) := (solution_extremes k hk).2

end BioProblems.Proofs.DriverPathwayContexts
