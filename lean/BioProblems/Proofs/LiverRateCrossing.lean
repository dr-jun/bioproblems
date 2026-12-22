import BioProblems.Statements.LiverRateCrossing

noncomputable section
namespace BioProblems.Proofs.LiverRateCrossing
open BioProblems.Statements.LiverRateCrossing

theorem solution_unique (r c l t : ℝ) (hr : 0<r) (hc : 0<c) (hl : 0<l) :
    rate r l t = c ↔ t = hit r c l := by
  have h : r*Real.exp (-l*t)=c ↔ Real.exp (l*t)=r/c := by
    rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_eq_iff (Real.exp_pos _).ne',
      eq_div_iff hc.ne']
    constructor <;> intro he <;> linarith
  unfold rate hit
  rw [h,eq_div_iff hl.ne',mul_comm t]
  constructor
  · intro hx; rw [← hx, Real.log_exp]
  · intro hx; rw [hx, Real.exp_log (div_pos hr hc)]

theorem solution_future (r c l : ℝ) (hr : 0<r) (hc : 0<c) (hl : 0<l) :
    0 ≤ hit r c l ↔ c ≤ r := by
  unfold hit
  rw [le_div_iff₀ hl,zero_mul,Real.log_nonneg_iff (div_pos hr hc),one_le_div hc]

theorem solution_printed (r c l : ℝ) (hr : 0<r) (hc : 0<c) (hl : 0<l) :
    rate r l (hit c r l) = r^2/c := by
  unfold hit rate
  rw [neg_mul,mul_div_cancel₀ _ hl.ne',Real.exp_neg,Real.exp_log (div_pos hc hr)]
  field_simp

theorem solution_counterexample : rate 4 1 (hit 1 4 1) = 16 ∧ rate 4 1 (hit 4 1 1) = 1 := by
  constructor
  · rw [solution_printed 4 1 1 (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · exact (solution_unique 4 1 1 _ (by norm_num) (by norm_num) (by norm_num)).mpr rfl

theorem solution_eq4 (t h k p b : ℝ) (hp : 0<p) (hb : 0<b) :
    b/p*(h/b*t-k) = (h*t-b*k)/p := by field_simp

theorem solution_substitution_error :
    (-(1:ℝ)/1*(1/4)-1*0/1) ≠ 1/1*(1/1*Real.log (1/4)-0) := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/4 by norm_num)
  norm_num at *
  linarith

theorem solution_tcp : (1/4:ℝ)*(1/4) ≠ Real.sqrt ((1/4)*(1/4)) := by
  rw [Real.sqrt_mul_self (by norm_num : (0:ℝ) ≤ 1/4)]
  norm_num

end BioProblems.Proofs.LiverRateCrossing
