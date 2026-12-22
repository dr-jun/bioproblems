import BioProblems.Statements.HippoFeedbackFolds
open BioProblems.Statements.HippoFeedbackFolds

namespace BioProblems.Proofs.HippoFeedbackFolds

/- PMC8641876, equations (1)–(10), Figs. 2–3 and S1 Text Table C · https://pmc.ncbi.nlm.nih.gov/articles/PMC8641876/ -/
theorem solution_reduce (b p : ℝ) (hp : 0 ≤ p) :
    b-p/(1+p)-p=0 ↔ phospho b p := by
  have h : 0 < 1+p := by linarith
  unfold phospho
  rw [and_iff_right hp]
  field_simp
  constructor <;> intro he <;> linarith

theorem solution_unique (b p q : ℝ) (hp : phospho b p) (hq : phospho b q) : p=q := by
  rcases hp with ⟨hp,ep⟩
  rcases hq with ⟨hq,eq⟩
  have he : (p-q)*(1+(1+p)*(1+q))=0 := by
    linear_combination (1+q)*ep-(1+p)*eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))

theorem solution_total (g a b c d : ℝ) :
    (g-a+b-c)+(a-b-d)=g-c-d := by ring

theorem solution_characteristic (z l m y j v r h : ℂ) :
    (z+l)*(z+m)*((z+y+h)*(z+r+v)-v*h) + (z+m)*(z+r)*j =
    (z+l)*(z+m)*((z+y)*(z+r+v)+(z+r)*h)+(z+m)*(z+r)*j := by ring

theorem solution_slope_cap (x j : ℝ) : 4*x^2*j^2 ≤ (x^2+j^2)^2 := by
  nlinarith [sq_nonneg (x^2-j^2)]

theorem solution_no_complex (v a b c d e : ℝ) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) (h : a*d < v) :
    0 < v-a*d+b*c+e := by nlinarith

theorem solution_fold_sensitivity (d e p q : ℝ) (hd : 0 < d) (h : d < e)
    (hp : 0 < p) (hq : p < q) : d*p < e*q := by nlinarith

theorem solution_cross (a b c d : ℝ) (h : a < b) (k : c < d) :
    ∀ x, b<x → x<c → a<x ∧ x<d := by intro x hx hy; constructor <;> linarith

theorem solution_loop_bound (x : ℝ) (hx : 0 ≤ x) (k : ℝ)
    (hk : k ≤ 0.05175) :
    k*x/(1+x)*(0.4*0.05^2*x/(x^2+0.05^2)^2) < (0.2166:ℝ)^2 := by
  have h : 4*x^2*(0.05:ℝ)^2 ≤ (x^2+0.05^2)^2 := solution_slope_cap x 0.05
  have g : 0 < (x^2+(0.05:ℝ)^2)^2 := by positivity
  rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]
  have hs := mul_le_mul_of_nonneg_right hk (sq_nonneg x)
  nlinarith [mul_nonneg hx g.le]

theorem solution_imaginary (v J t A B C D E : ℝ) (hv : 0 < v)
    (hj : 0 ≤ J) (ht : J < t) (ha : 0 < A) (ha' : A ≤ 1) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hd : D = -J*v/t) :
    0 < v + (A*D + B*C) + E := by
  have ht' := hj.trans_lt ht
  have h₁ : -v < D := by
    rw [hd,lt_div_iff₀ ht']
    nlinarith
  have h₂ : D ≤ 0 := by
    rw [hd,div_le_iff₀ ht']
    nlinarith
  nlinarith

end BioProblems.Proofs.HippoFeedbackFolds
