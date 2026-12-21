import BioProblems.Statements.MelanomaSwitchActions
open BioProblems.Statements.MelanomaSwitchActions

namespace BioProblems.Proofs.MelanomaSwitchActions

/- PMC9678737 · Fig. 1C–F, STAR Methods Eqs. 1–3, transition action and probability · https://pmc.ncbi.nlm.nih.gov/articles/PMC9678737/ -/
open Finset
theorem solution_row {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    ∑ j, weight (a j) / (∑ k, weight (a k)) = 1 := by
  have h : 0 < ∑ k, weight (a k) :=
    sum_pos (fun k _ => Real.exp_pos _) ⟨i,mem_univ i⟩
  rw [← sum_div,div_self h.ne']

theorem solution_odds {z : ℝ} (hz : 0 < z) (a b : ℝ) :
    weight a/z / (weight b/z) = Real.exp (b-a) := by
  unfold weight
  rw [div_div_div_cancel_right₀ hz.ne', ← Real.exp_sub]
  congr 1
  ring

theorem solution_comparison {z : ℝ} (hz : 0 < z) (a b : ℝ) :
    weight a/z < weight b/z ↔ b < a := by
  rw [div_lt_div_iff_of_pos_right hz]
  simp [weight]

theorem solution_invariance (a b c : ℝ) :
    weight (a+c) / weight (b+c) = weight a / weight b := by
  unfold weight
  rw [← Real.exp_sub, ← Real.exp_sub]
  congr 1
  ring

theorem solution_first_hit (p x y : ℝ) (h : x = (1-p)*x+p*y) (hp : 0 < p) :
    x = y := by
  apply (mul_left_cancel₀ hp.ne')
  linarith

theorem solution_covariance (a b c d s t : ℝ) :
    a*0+b*t+s*c+0*d = 0 ↔ b*t = -(s*c) := by
  constructor <;> intro h <;> linarith

theorem solution_before_return {a b c d e f x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hx : (a+b+c)*x = c+b*y) (hy : (d+e+f)*y = f+e*x) :
    let z := (a+b+c)*(d+e+f)-b*e
    0 < z ∧ x = (c*(d+e+f)+b*f)/z ∧ y = (f*(a+b+c)+e*c)/z := by
  have hz : 0 < (a+b+c)*(d+e+f)-b*e := by
    rw [show (a+b+c)*(d+e+f)-b*e = (a+c)*(d+e+f)+b*(d+f) by ring]
    positivity
  refine ⟨hz, (eq_div_iff hz.ne').mpr ?_, (eq_div_iff hz.ne').mpr ?_⟩
  · linear_combination (d+e+f)*hx + b*hy
  · linear_combination (a+b+c)*hy + e*hx

theorem solution_route {m t n x y z : ℝ} (hm : 0 < m) (ht : 0 < t) (hn : 0 < n) :
    x/m * (y/t) * (z/n) ≤ x/m ↔ x*y*z ≤ x*t*n := by
  field_simp

theorem solution_published_paths :
    let direct : ℝ := 2021/10000
    let viaT : ℝ := 5425/10000*(1988/10000)
    let viaN : ℝ := 2554/10000*(4482/10000)
    let viaTN : ℝ := 5425/10000*(2570/10000)*(4482/10000)
    let viaNT : ℝ := 2554/10000*(2762/10000)*(1988/10000)
    viaNT < viaTN ∧ viaTN < viaT ∧ viaT < viaN ∧ viaN < direct ∧
    5425/10000*(5442/10000)*direct < viaTN ∧
    2554/10000*(2756/10000)*direct < viaTN := by norm_num

end BioProblems.Proofs.MelanomaSwitchActions
