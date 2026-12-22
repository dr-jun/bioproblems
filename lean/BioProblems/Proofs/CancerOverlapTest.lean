import BioProblems.Statements.CancerOverlapTest

noncomputable section
namespace BioProblems.Proofs.CancerOverlapTest
open BioProblems.Statements.CancerOverlapTest

theorem solution_conserve (a b u : ℝ) (h : 0<a+b-u) :
    2/5<score a b u ↔ 2*(a+b)<7*u := by
  rw [score,lt_div_iff₀ h]
  constructor <;> intro g <;> linarith

theorem solution_spec (a b u : ℝ) (h : 0<a+b-u) :
    score a b u<1/20 ↔ 21*u<a+b := by
  rw [score,div_lt_iff₀ h]
  constructor <;> intro g <;> linarith

theorem solution_possible (a b : ℕ) (hab : a≤b) :
    (∃ u : ℕ, u≤a ∧ u≤b ∧ 2*(a+b)<7*u) ↔ 2*b<5*a := by
  constructor
  · rintro ⟨u,h,_,e⟩; omega
  · intro h; exact ⟨a,le_rfl,hab,by omega⟩

theorem solution_exclusive (x p : ℝ) :
    ¬ ((x>2/5 ∧ p<1/20) ∧ (x<1/20 ∨ p>1/20)) := by
  rintro ⟨⟨a,b⟩,c|c⟩ <;> linarith

theorem solution_boundaries :
    score 14 14 8=2/5 ∧ score 10 11 1=1/20 ∧
    score 10 10 6>2/5 ∧ score 10 10 2<2/5 := by norm_num [score]

end BioProblems.Proofs.CancerOverlapTest
