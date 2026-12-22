import BioProblems.Statements.OncogenicOrderAmbiguity

noncomputable section
namespace BioProblems.Proofs.OncogenicOrderAmbiguity
open BioProblems.Statements.OncogenicOrderAmbiguity

theorem solution_order {p q j : ℝ} (hp : 0<p) (hq : 0<q) (hj : 0<j) :
    edge p q j > edge q p j ↔ p < q := by
  change j/(q*(q+p)) < j/(p*(p+q)) ↔ p<q
  rw [add_comm q p, div_lt_div_iff₀ (by positivity) (by positivity),
    mul_lt_mul_iff_right₀ hj, mul_lt_mul_iff_left₀ (by positivity)]

theorem solution_hidden_order (a b j u v : ℝ) :
    a+u+(j-u)=a+v+(j-v) ∧ b+u+(j-u)=b+v+(j-v) := by constructor <;> ring

theorem solution_conditional {p j : ℝ} (hp : 0<p) :
    (j/p)*p=j ∧ ((j/p=j) ↔ (j=0 ∨ p=1)) := by
  rw [div_mul_cancel₀ _ hp.ne',div_eq_iff hp.ne']
  constructor
  · rfl
  · constructor
    · intro h
      apply or_iff_not_imp_left.mpr
      intro hj
      apply mul_left_cancel₀ hj
      rw [mul_one]
      exact h.symm
    · rintro (rfl|rfl) <;> ring

theorem solution_counter : ((1/4:ℝ)/(1/2))=1/2 ∧ ((1/4:ℝ)/(1/2))≠1/4 := by norm_num

theorem solution_score (p y z n : ℝ) :
    (y-p)^2-z^2*p*(1-p)/n = (1+z^2/n)*p^2-(2*y+z^2/n)*p+y^2 := by ring

end BioProblems.Proofs.OncogenicOrderAmbiguity
