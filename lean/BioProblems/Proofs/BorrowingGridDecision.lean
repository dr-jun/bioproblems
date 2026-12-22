import BioProblems.Statements.BorrowingGridDecision

namespace BioProblems.Proofs.BorrowingGridDecision

/- 2406.19346 · §§2–3, Selection criterion, Algorithm 1, Binomial appendix · https://arxiv.org/abs/2406.19346 -/
open BioProblems.Statements.BorrowingGridDecision

open Finset

theorem solution_positive (s l : ℝ) (m : Bool) :
    0 < score s l m ↔ 1/2 < s ∧ m=true ∧ 0 < l := by
  unfold score
  split
  · next h =>
      have hp : 0 < s := by linarith [h.1]
      constructor
      · intro he
        exact ⟨h.1,h.2,(mul_pos_iff_of_pos_left hp).mp he⟩
      · rintro ⟨_,_,hl⟩
        exact mul_pos hp hl
  · next h => simp only [lt_self_iff_false, false_iff]; tauto

theorem solution_counter :
    let j : ℕ := 1
    0 < j ∧ score (1/2) 0 true=0 ∧ score (1/3) (-2) false=0 := by
  norm_num [score]

theorem solution_fallback (n : ℕ) (f : ℕ → ℝ) (hz : f 0=0) :
    (∀ i ∈ range (n+1), f i ≤ f 0) ↔ ¬ ∃ i ∈ range (n+1), 0 < f i := by
  simp [hz]

theorem solution_maximum (n : ℕ) (f : ℕ → ℝ) (hz : f 0=0) :
    ∃ j ∈ range (n+1), (∀ i ∈ range (n+1), f i ≤ f j) ∧
    (j=0 ∨ 0 < f j) := by
  have h0 : 0 ∈ range (n+1) := by simp
  obtain ⟨j,hj,h⟩ := exists_max_image (range (n+1)) f ⟨0,h0⟩
  by_cases hp : 0 < f j
  · exact ⟨j,hj,h,Or.inr hp⟩
  · refine ⟨0,h0,?_,Or.inl rfl⟩
    intro i hi
    exact (h i hi).trans (by linarith)

theorem solution_balanced (p x : ℝ) (hp : 0 < p+x) :
    (p+x)/(2*p+2*x)=1/2 := by
  rw [div_eq_div_iff (by linarith) (by norm_num)]
  ring

theorem solution_mixture (a b x y : ℝ) (h : 0 < a*x+b*y) :
    a*x/(a*x+b*y)+b*y/(a*x+b*y)=1 := by
  rw [← add_div, div_self h.ne']

end BioProblems.Proofs.BorrowingGridDecision
