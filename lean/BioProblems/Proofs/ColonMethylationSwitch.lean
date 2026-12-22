import BioProblems.Statements.ColonMethylationSwitch

noncomputable section
namespace BioProblems.Proofs.ColonMethylationSwitch
open BioProblems.Statements.ColonMethylationSwitch

theorem solution_no_hard_stop {g y c h : ℝ} (hg : 0<g) (hy : 0<y)
    (hh : 0<h) (hc : c<h) (η : ℝ) : input η c c = 0 ∧ 0 < rate g y c h := by
  constructor
  · simp [input]
  · exact mul_pos (mul_pos hg hy) (sub_pos.mpr ((div_lt_one hh).mpr hc))

theorem solution_lag {l k x y : ℝ} (hl : 0<l) (hk : 0<k) (hx : x<k) :
    rate l y x k = 0 ↔ y=0 := by
  have h : 0 < 1-x/k := sub_pos.mpr ((div_lt_one hk).mpr hx)
  simp [rate,mul_eq_zero,hl.ne',h.ne']

theorem solution_chain_budget (u q b r s y : ℝ) :
    (u-q*r)+(q*r-q*s)+(q*s-b*y)=u-b*y := by ring

theorem solution_fig_counter : input 2 10 10 = 0 ∧ rate 80 (1/4000) 10 100 ≠ 0 := by
  norm_num [rate,input]

theorem solution_nonidentification {d : ℝ} (hd : 0<d) (l g y x w k h : ℝ) :
    rate (l/d) (d*y) x k = rate l y x k ∧ rate (g/d) (d*y) w h = rate g y w h := by
  unfold rate
  constructor <;> field_simp

end BioProblems.Proofs.ColonMethylationSwitch
