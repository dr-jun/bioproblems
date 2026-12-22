import BioProblems.Statements.OmegaWashoutBaseline
open BioProblems.Statements.OmegaWashoutBaseline

namespace BioProblems.Proofs.OmegaWashoutBaseline

/- PMC6785383 · Appendix (A1)–(A3), Fig. 2 and Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6785383/ -/
theorem solution_decay (k t : ℝ) :
    HasDerivAt (excess k) (-k*excess k t) t := by
  unfold excess
  convert! ((hasDerivAt_id' t).const_mul (-k)).exp using 1
  ring

theorem solution_excess_half {k : ℝ} (h : 0 < k) (t : ℝ) :
    excess k t = 1/2 ↔ t = Real.log 2/k := by
  have e : (1:ℝ)/2 = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),one_div]
  unfold excess
  rw [e,Real.exp_eq_exp,eq_div_iff h.ne']
  constructor <;> intro he <;> linarith

theorem solution_printed_iff {k : ℝ} (h : 0 < k) :
    excess k (k*Real.log 2) = 1/2 ↔ k=1 := by
  have he : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [solution_excess_half h,eq_div_iff h.ne']
  constructor
  · intro h1
    have hs : k^2 = 1 := by
      apply mul_right_cancel₀ he.ne'
      linarith
    nlinarith
  · rintro rfl
    ring

theorem solution_A3_counterexample : excess 2 (2*Real.log 2) ≠ 1/2 := by
  rw [ne_eq,solution_printed_iff (by norm_num : (0:ℝ)<2)]
  norm_num

theorem solution_identify {x y z b r : ℝ} (h : x ≠ y)
    (u : y-b=r*(x-b)) (v : z-b=r*(y-b)) :
    r = (y-z)/(x-y) ∧ b*(x-2*y+z) = x*z-y^2 := by
  constructor
  · rw [eq_div_iff (sub_ne_zero.mpr h)]
    linarith
  · linear_combination (y-b)*u - (x-b)*v

theorem solution_flat (b r : ℝ) : b-b = r*(b-b) := by ring

end BioProblems.Proofs.OmegaWashoutBaseline
