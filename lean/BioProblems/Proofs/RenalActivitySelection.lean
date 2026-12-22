import BioProblems.Statements.RenalActivitySelection

noncomputable section
namespace BioProblems.Proofs.RenalActivitySelection
open BioProblems.Statements.RenalActivitySelection

theorem solution_common_denominator (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    1 < x/(x+y)+y/y ∧ x/(x+y)+y/(x+y)=1 := by
  constructor
  · rw [div_self hy.ne']
    linarith [show 0 < x/(x+y) by positivity]
  · rw [← add_div,div_self (by positivity)]
theorem solution_weight_order (x y d : ℝ) (hd : 0 < d) :
    Real.exp (-y/2)/d < Real.exp (-x/2)/d ↔ x<y := by
  rw [div_lt_div_iff_of_pos_right hd,Real.exp_lt_exp]
  constructor <;> intro h <;> linarith
theorem solution_likelihood (x y : ℝ) (hx : 0 < x) (h : x < y) :
    -2*Real.log y < -2*Real.log x := by
  linarith [Real.log_lt_log hx h]
theorem solution_tabulated (a b c d e : ℝ)
    (h₁ : |a-3.11| ≤ 0.005) (h₂ : |b-51.72| ≤ 0.005) (h₃ : |c-3.84| ≤ 0.005)
    (h₄ : |d-22.37| ≤ 0.005) (h₅ : |e-18.96| ≤ 0.005) :
    a<c ∧ c<e ∧ e<d ∧ d<b := by
  simp only [abs_le] at *
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
theorem solution_percentage_error : 2.2/(10:ℝ)^24 < 100*fraction26 := by
  have hb : Real.exp 55 < (10:ℝ)^24 := by
    have t : Real.exp 1 ≤ (2.72:ℝ) := by linarith [Real.exp_one_lt_d9]
    have z := pow_le_pow_left₀ (Real.exp_pos 1).le t 55
    rw [← Real.exp_nat_mul] at z
    norm_num at z
    linarith
  have h : -(55:ℝ)< -(penalty 26-penalty 7)/2 := by norm_num [penalty]
  have hu : Real.exp (-(penalty 26-penalty 7)/2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num [penalty]
  have hv : Real.exp (-(penalty 27-penalty 7)/2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num [penalty]
  have ht := Real.exp_lt_exp.mpr h
  rw [Real.exp_neg] at ht
  have g := (one_div_lt_one_div_of_lt (Real.exp_pos 55) hb)
  rw [← one_div] at ht
  have hlow := g.trans ht
  unfold fraction26
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith
theorem solution_relative (x a : ℝ) (ha : 0 < a) : (x-a)/a=x/a-1 := by
  rw [sub_div,div_self ha.ne']
theorem solution_logical_tie (x y : ℝ) (h : x=y) :
    Real.exp (-x/2) = Real.exp (-y/2) := by rw [h]

end BioProblems.Proofs.RenalActivitySelection
