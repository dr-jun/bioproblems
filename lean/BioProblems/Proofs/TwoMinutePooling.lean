import BioProblems.Statements.TwoMinutePooling
open BioProblems.Statements.TwoMinutePooling

namespace BioProblems.Proofs.TwoMinutePooling

/- PMC10002929 · §2, §3, Fig. 1, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10002929/ -/
theorem solution_decompose (a b : ℝ) :
    loss a b - loss (4/5) (4/5) = 7*(a-4/5)^2+3*(b-4/5)^2+4/5*(b-a) := by
  unfold loss
  ring

theorem solution_optimal (a b : ℝ) (h : a ≤ b) :
    loss (4/5) (4/5) ≤ loss a b ∧
    (loss a b = loss (4/5) (4/5) ↔ a = 4/5 ∧ b = 4/5) := by
  have e := solution_decompose a b
  have p := sq_nonneg (a-4/5)
  have q := sq_nonneg (b-4/5)
  constructor
  · linarith
  constructor
  · intro eq
    have h1 : (a-4/5)^2 = 0 := by linarith
    have h2 : (b-4/5)^2 = 0 := by linarith
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1),sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem solution_center : (7*(8/100:ℚ)+3*(10/100))/10 = 43/500 := by norm_num

theorem solution_inverse (x : ℝ) :
    ((x-3/50)*(4/5-2/7)=(1/2-2/7)*(43/500-3/50) ↔ x=17/240) ∧
    ((x-43/500)*(1-4/5)=(9/10-4/5)*(3/25-43/500) ↔ x=103/1000) := by
  constructor <;> constructor <;> intro h <;> linarith

end BioProblems.Proofs.TwoMinutePooling
