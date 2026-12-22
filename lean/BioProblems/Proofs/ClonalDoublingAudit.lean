import BioProblems.Statements.ClonalDoublingAudit
open BioProblems.Statements.ClonalDoublingAudit

namespace BioProblems.Proofs.ClonalDoublingAudit

/- PMC6874607 · Methods Eqs. (1) and (2), Supplemental Fig. 2 reference · https://pmc.ncbi.nlm.nih.gov/articles/PMC6874607/ -/
theorem solution_sign_loss (n b t : ℝ) :
    published n (-b) t = published n b t ∧ published n 0 t = 0 := by
  unfold published
  constructor <;> ring

theorem solution_calibrated (n b : ℝ) :
    population n b 0 = n ∧ population n (1/144) 144 = 2*n := by
  unfold population
  have h : Real.log 2*(1/144)*144 = Real.log 2 := by ring
  rw [h, Real.exp_log (by norm_num)]
  simp [mul_comm]

theorem solution_semigroup (n b t u : ℝ) :
    population n b (t+u) = population (population n b t) b u := by
  unfold population
  rw [mul_add, Real.exp_add, ← mul_assoc]

theorem solution_mixture (x y a b : ℝ) :
    (x+y)*(x*a^2+y*b^2)-(x*a+y*b)^2 = x*y*(a-b)^2 := by ring

end BioProblems.Proofs.ClonalDoublingAudit
