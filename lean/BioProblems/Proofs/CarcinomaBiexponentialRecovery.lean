import BioProblems.Statements.CarcinomaBiexponentialRecovery
open BioProblems.Statements.CarcinomaBiexponentialRecovery

namespace BioProblems.Proofs.CarcinomaBiexponentialRecovery

/- PMC6533572, Eq. (3), Eqs. (4)–(6), Tables 4–5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6533572/ -/
theorem solution_hankel (a b x y : ℝ) :
    sample a b x y 0*sample a b x y 2-(sample a b x y 1)^2=a*b*(x-y)^2 := by
  unfold sample
  ring

theorem solution_ratios (a b x y : ℝ) :
    sample a b x y 0*sample a b x y 3-sample a b x y 1*sample a b x y 2=a*b*(x-y)^2*(x+y) ∧
    sample a b x y 1*sample a b x y 3-(sample a b x y 2)^2=a*b*(x-y)^2*(x*y) := by
  unfold sample
  constructor <;> ring

theorem solution_recovery (a b x y : ℝ) (ha : 0<a) (hb : 0<b) (hne : x≠y) :
    let d := sample a b x y 0*sample a b x y 2-(sample a b x y 1)^2
    0<d ∧ (sample a b x y 0*sample a b x y 3-sample a b x y 1*sample a b x y 2)/d=x+y ∧
    (sample a b x y 1*sample a b x y 3-(sample a b x y 2)^2)/d=x*y := by
  dsimp only
  have h : 0<a*b*(x-y)^2 := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  rw [solution_hankel,(solution_ratios a b x y).1,(solution_ratios a b x y).2]
  exact ⟨h,mul_div_cancel_left₀ _ h.ne',mul_div_cancel_left₀ _ h.ne'⟩

theorem solution_pair (x y p q : ℝ) (h : x+y=p+q) (k : x*y=p*q) (hx : x<y) (hp : p<q) :
    x=p ∧ y=q := by
  have hz : (x-p)*(x-q)=0 := by linear_combination x*h-k
  rcases mul_eq_zero.mp hz with h'|h' <;> constructor <;> linarith

theorem solution_weight (a b x y : ℝ) (h : x≠y) :
    (sample a b x y 1-y*sample a b x y 0)/(x-y)=a := by
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  unfold sample
  ring

theorem solution_merge (a b x : ℝ) (n : ℕ) :
    sample a b x x n=sample (a+b) 0 x x n := by unfold sample; ring

theorem solution_transfer (x y k : ℝ) (hk : 0<k) :
    x+y-k-x*y/k=(x-k)*(k-y)/k := by field_simp;ring

theorem solution_net :
    (424*338:ℝ)/(194*359)>2 ∧ (345*234:ℝ)/(321*248)<2 := by norm_num

theorem solution_table_five :
    (3590:ℝ)/3382 < 11/10 ∧ (424:ℝ)/194> 2 ∧ (424:ℝ)/194<9/4 ∧
    (424:ℝ)/194 / (359/338) > 41/20 ∧ (424:ℝ)/194 / (359/338)<43/20 := by
  norm_num

theorem solution_flux_repair (u v x y : ℝ) (hu : 0<u) (hx : 0<x) (hy : 0<y) :
    2 ≤ (v/u)/(y/x) ↔ 2*u*y ≤ v*x := by
  rw [le_div_iff₀ (by positivity : 0<y/x)]
  field_simp

end BioProblems.Proofs.CarcinomaBiexponentialRecovery
