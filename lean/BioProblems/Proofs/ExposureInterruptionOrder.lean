import BioProblems.Statements.ExposureInterruptionOrder
open BioProblems.Statements.ExposureInterruptionOrder

namespace BioProblems.Proofs.ExposureInterruptionOrder

/- PMC8450605 · Eqs. (1)–(2), Table 1, Figs. 1–4 and Methods on resumption · https://pmc.ncbi.nlm.nih.gov/articles/PMC8450605/ -/
theorem solution_reentry (a u x : ℝ) (ha : 0 < a) :
    a*(1-(1-x/a)*u)=onStep a u x := by unfold onStep; field_simp; ring
theorem solution_adjacent (a u v x : ℝ) :
    onStep a u (offStep v x)-offStep v (onStep a u x)=a*(1-u)*(1-v) := by
  unfold onStep offStep
  ring
theorem solution_order (a u v x : ℝ) (ha : 0 < a) (hu : u < 1) (hv : v < 1) :
    offStep v (onStep a u x) < onStep a u (offStep v x) := by
  rw [← sub_pos,solution_adjacent]
  exact mul_pos (mul_pos ha (sub_pos.mpr hu)) (sub_pos.mpr hv)
theorem solution_suffix (a u v x y : ℝ) (hu : 0 < u) (hv : 0 < v) (h : x < y) :
    onStep a u x < onStep a u y ∧ offStep v x < offStep v y := by
  unfold onStep offStep
  constructor <;> nlinarith
theorem solution_range (a u v x : ℝ) (ha : 0 ≤ x) (h : x ≤ a)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 ≤ onStep a u x ∧ onStep a u x ≤ a ∧ 0 ≤ offStep v x ∧ offStep v x ≤ a := by
  unfold onStep offStep
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
theorem solution_decay_threshold (c z d : ℝ) (hc : 0 < c) (hz : 0 < z) (hd : 0 < d) :
    c*Real.exp (-d*(Real.log (c/z)/d))=z := by
  rw [neg_mul,mul_div_cancel₀ _ hd.ne',Real.exp_neg,Real.exp_log (div_pos hc hz)]
  field_simp
theorem solution_low_counter : ((9/10:ℚ)*(909/10)/74)^47 < 2^12 := by norm_num
set_option exponentiation.threshold 1500 in
theorem solution_low_bracket : 2^136 < ((9/10:ℚ)*(909/10)/74)^940 ∧
    ((9/10:ℚ)*(909/10)/74)^940 < 2^137 := by norm_num

end BioProblems.Proofs.ExposureInterruptionOrder
