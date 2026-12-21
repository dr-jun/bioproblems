import BioProblems.Statements.TumorInteractionRank
open BioProblems.Statements.TumorInteractionRank

namespace BioProblems.Proofs.TumorInteractionRank

/- dSdt, dRdt, substitution and structural and practical identifiability sections · https://arxiv.org/abs/2209.08402 -/
theorem solution_diagonal (x : ℝ) : rate 1 (1/2) (1/2) x x = rate 1 2 (-1) x x := by
  unfold rate
  ring

theorem solution_rank (a b x y u v : ℝ) (h : x*v-y*u ≠ 0)
    (p : a*x+b*y=0) (q : a*u+b*v=0) : a=0 ∧ b=0 := by
  constructor
  · exact (mul_eq_zero.mp (show a*(x*v-y*u)=0 by linear_combination v*p-y*q)).resolve_right h
  · exact (mul_eq_zero.mp (show b*(x*v-y*u)=0 by linear_combination x*q-u*p)).resolve_right h

theorem solution_noise (x y : ℝ) (h : x ≤ y) :
    (∃ w, 19*x ≤ 20*w ∧ 20*w ≤ 21*x ∧ 19*y ≤ 20*w ∧ 20*w ≤ 21*y) ↔ 19*y ≤ 21*x := by
  constructor
  · rintro ⟨w,_,hx,hy,_⟩
    linarith
  · intro a
    refine ⟨19*y/20,?_⟩
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith

end BioProblems.Proofs.TumorInteractionRank
