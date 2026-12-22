import BioProblems.Statements.HeadNeckFlowWeighting
open BioProblems.Statements.HeadNeckFlowWeighting

namespace BioProblems.Proofs.HeadNeckFlowWeighting

/- PMC3377928 · Eqs. (1)–(3), Figs. 4–7, Results · https://pmc.ncbi.nlm.nih.gov/articles/PMC3377928/ -/
theorem solution_bias (q r f g : ℝ) (h : 0 < q+r) :
    mixed q r f g - (f+g)/2 = (q-r)*(f-g)/(2*(q+r)) := by
  unfold mixed
  field_simp
  ring
theorem solution_equal (q r f g : ℝ) (h : 0 < q+r) :
    mixed q r f g = (f+g)/2 ↔ q=r ∨ f=g := by
  rw [← sub_eq_zero, solution_bias q r f g h,div_eq_zero_iff]
  have z : 2*(q+r) ≠ 0 := by positivity
  simp [z,mul_eq_zero,sub_eq_zero]
theorem solution_reversal : (3:ℝ)/10 < 1/2 ∧ 2*(3:ℝ)/10 > 1/2 := by norm_num
theorem solution_peak (A : ℝ) (h : 0 < A) :
    ∃ t : ℝ, 0 < t ∧ 40*t < A ∧ (37.9:ℝ)<80 := by
  exact ⟨A/80,by positivity,by linarith,by norm_num⟩
theorem solution_shear (n x m D E : ℝ) (hn : 0 ≤ n) (hm : 0 < m)
    (hD : 0 < D) (hE : 0 < E) :
    m + D*E*(1+x^2) + D*E*(n-1)*x^2 = m+D*E*(1+n*x^2) ∧
    0 < m+D*E*(1+n*x^2) := ⟨by ring,by positivity⟩

end BioProblems.Proofs.HeadNeckFlowWeighting
