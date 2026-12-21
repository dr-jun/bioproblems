import BioProblems.Statements.CaspaseRecurrentGate
open BioProblems.Statements.CaspaseRecurrentGate

namespace BioProblems.Proofs.CaspaseRecurrentGate

/- PMC4771203 · Fig. 3C, S1 Text Table C p. 7, S1 Code complete and modular apoptotic models · https://pmc.ncbi.nlm.nih.gov/articles/PMC4771203/ -/
theorem solution_total (s g p c v : ℝ) :
    (s-g*p-v)+(v-g*c)=s-g*(p+c) := by ring
theorem solution_code :
    30-(3/10^4:ℝ)*10^5=0 ∧ 30-(3/10^13:ℝ)*10^5 ≠ 0 ∧
    (30:ℝ)/(3/10^13)=10^14 := by norm_num
theorem solution_curve (a b x : ℝ) (hx : x<1) :
    switch a b x=0 ↔ a=x/(1-x)-b*x^2 := by
  unfold switch
  rw [eq_sub_iff_add_eq,eq_div_iff (by linarith : 1-x≠0), sub_eq_zero]
theorem solution_gain (x : ℝ) (hx : x≤1) :
    27*x*(1-x)^2≤4 ∧ (27*x*(1-x)^2=4 ↔ x=1/3) := by
  have h : 4-27*x*(1-x)^2=(1-3*x)^2*(4-3*x) := by ring
  have h1 : 0<4-3*x := by linarith
  constructor
  · linarith [mul_nonneg (sq_nonneg (1-3*x)) h1.le]
  · constructor
    · intro g
      have p : (1-3*x)^2=0 := (mul_eq_zero.mp (by rw [← h,g]; ring :
          (1-3*x)^2*(4-3*x)=0)).resolve_right h1.ne'
      linarith [sq_eq_zero_iff.mp p]
    · rintro rfl
      norm_num

end BioProblems.Proofs.CaspaseRecurrentGate
